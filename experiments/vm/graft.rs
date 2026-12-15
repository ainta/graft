//! Matched benchmark: trusted program selected by profile at process start.
//! The profiled portion includes all hint construction. The public claim and
//! signature container stay the same size for both benchmark guests.
use super::cells::{count, pack_16_bytes};
use super::hints::SubHints;
use super::error::AggregateError;
use lean_sphincs::{LeanSphincsPublicKey as Key, LeanSphincsSignature as Transport, Message};
use primitives::field::F192;
use std::sync::OnceLock;

struct Encoding {
    groups: &'static [(u32,usize)],
    limit: &'static [u8],
    columns: &'static [[u16;16]],
}
pub(super) struct Config {
    id: usize, size: usize, a:usize, b:usize, u:usize, l:usize, r:usize,
    caps:&'static [u8], pos:&'static [usize], z:usize,
    words:&'static [u8],
    msg:Encoding, wots:Encoding,
}
include!("graft_config.rs");

fn profile() -> usize {
    static SELECT: OnceLock<usize> = OnceLock::new();
    *SELECT.get_or_init(|| std::env::var("GRAFT_ID").map_or(0,|x| x.parse().expect("profile number")))
}
pub(super) fn config()->Option<&'static Config> {
    let id=profile();
    (id!=0).then(|| CONFIGS.iter().find(|x|x.id==id).expect("unknown GP3 profile"))
}
pub(super) fn source()->Option<&'static str>{
    static GUEST: OnceLock<String> = OnceLock::new();
    config().map(|p| GUEST.get_or_init(|| {
        let file=std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("../../guests/gp3_{}.py",p.id));
        std::fs::read_to_string(file).expect("locally pinned guest")
    }).as_str())
}

/// Standard benchmark envelope only. A GP3 signature occupies its prefix.
/// No padding bytes go into the guest or into the size results.
pub fn fixture(path:&str, from:usize,to:usize)->Vec<(Key,Message,Transport)>{
    let bytes=std::fs::read(path).expect("fixture");
    let len=config().map_or(lean_sphincs::SIG_SIZE,|p|p.size);
    assert_eq!(bytes.len()%(72+len),0);
    assert!(bytes.len()/(72+len)>=to);
    bytes.chunks_exact(72+len).take(to).skip(from).map(|chunk|{
        let pk=Key::from_bytes(chunk[..36].try_into().unwrap());
        let msg=chunk[36..72].try_into().unwrap();
        let mut buf=[0u8;lean_sphincs::SIG_SIZE];
        buf[..len].copy_from_slice(&chunk[72..]);
        (pk,msg,Transport::from_bytes(&buf))
    }).collect()
}

struct Big([u32;8]);
impl Big {
    fn new(x:[u8;32])->Self {Self(std::array::from_fn(|i|u32::from_be_bytes(x[i*4..i*4+4].try_into().unwrap())))}
    fn digit(&mut self,base:u32)->usize{
        let mut c=0u64;
        for w in &mut self.0{
            let z=c<<32|u64::from(*w);
            *w=(z/u64::from(base)) as u32;
            c=z%u64::from(base);
        }
        c as usize
    }
}
impl Encoding {
    fn advice(&self,msg:[u8;32])->Option<(Vec<F192>,Vec<usize>)>{
        let mut q=Big::new(msg);
        let mut groups=Vec::new();
        let mut d=Vec::new();
        for &(base,parts) in self.groups {
            let v=q.digit(base);
            groups.push(v);
            if parts==0 { d.push(v); }
            else {for j in 0..parts { d.push((v>>(4*j))&15); }}
        }
        let mut slack=Vec::new();
        let mut borrow=0i32;
        for &top in self.limit {
            let v=q.digit(16);
            d.push(v);
            let diff=i32::from(top)-borrow-v as i32;
            borrow=i32::from(diff<0);
            slack.push(count((diff+16*borrow) as usize));
            slack.push(count(borrow as usize));
        }
        if q.0!=[0;8] || borrow!=0 { return None; }
        assert_eq!(d.len(),self.columns.len());
        let mut out:Vec<_>=d.iter().copied().map(count).collect();
        out.extend(slack);
        let mut carry=0usize;
        for j in 0..16{
            let total=carry+self.columns.iter().zip(&d).map(|(a,b)|usize::from(a[j])*b).sum::<usize>();
            assert_eq!(total & 65535,usize::from(msg[31-2*j])+256*usize::from(msg[30-2*j]));
            carry=total>>16;
            out.push(count(carry));
        }
        assert_eq!(carry,0);
        Some((out,groups))
    }
}
type Label=[u8;19];
type Address=[u8;32];
fn addr(prefix:&Address, role:u8, idx:usize, layer:usize, owner:usize, heap:usize, digit:usize)->Address {
    let mut a=*prefix;
    a[21]=role;
    a[22..26].copy_from_slice(&(idx as u32).to_be_bytes());
    a[26]=layer as u8;
    a[27]=owner as u8;
    a[28..30].copy_from_slice(&(heap as u16).to_be_bytes());
    a[30]=digit as u8;
    a
}
fn label(a:&Address, children:&[Label])->Label {
    let mut block=[0u8;128];
    block[..32].copy_from_slice(a);
    let end=32+19*children.len();
    block[32..end].copy_from_slice(children.as_flattened());
    let mut v:Label=keccak256::hash(&block[..end])[..19].try_into().unwrap();
    v[18]&=0xc0;
    v
}
fn walk(mut a:Address,mut pt:Label,start:u8,cap:u8)->Label {
    for i in start..cap {a[31]=i;pt=label(&a,&[pt]);}
    pt
}
fn path(a:&Address,idx:usize,child:Label,other:Label)->Label{
    if idx&1==0 { label(a,&[child,other]) } else {label(a,&[other,child])}
}
fn recover(p:&Config, head:&Address, g:&[usize], pts:&[Label])->Label{
    let m=p.caps.len();
    let mut child=[0u8;19];
    let index=g[0];
    for l in (0..p.r).rev(){
        let owner=if l==0 {g[1]} else {g[2*l]};
        let mut route=(1usize<<p.l)+g[2*l+2];
        let rank=g[2*l+3];
        let word=&p.words[m*rank..m*(rank+1)];
        let sig=&pts[l*m..(l+1)*m];
        let a=|role,t,d|addr(head,role,index,l,owner,t,d);
        for d in (0..=p.l).rev(){
            let mut input=[[0u8;19];5];
            let mut n=0;
            for (i,depth) in p.pos.iter().copied().enumerate(){
                if d==depth {
                    let j=i+p.l;
                    input[n]=walk(a(11,route,j),sig[j],p.caps[j]-word[j],p.caps[j]);n+=1;
                }
            }
            if d==p.l {
                if l+1!=p.r {input[n]=child;n+=1;}
            } else {
                let k=g[l*2+2]>>(p.l-d-1);
                input[n+(k&1)]=walk(a(12,2*route+(k&1),0),child,0,p.caps[d]);
                input[n+1-(k&1)]=walk(a(12,2*route+1-(k&1),0),sig[d],p.caps[d]-word[d],p.caps[d]);
                n+=2;
            }
            child=label(&a(13,route,0),&input[..n]);
            route>>=1;
        }
    }
    let mut off=p.r*m;
    let mut k=(1usize<<p.u)+g[1];
    while k>1 {child=path(&addr(head,14,index,0,0,k>>1,0),k,child,pts[off]);k>>=1;off+=1;}
    k=index;
    for level in 1..=p.b {child=path(&addr(head,24,k>>1,1,level,0,0),k,child,pts[off]);k>>=1;off+=1;}
    child
}
pub(super) fn hints(p:&Config,pk:&Key,signature:&Transport,msg:&Message)->Result<SubHints,AggregateError>{
    let key=pk.to_bytes();
    let transport=signature.to_bytes();
    let sig=&transport[..p.size];
    let fail=AggregateError::InvalidSignature;
    let n=p.a+p.b+p.u+p.caps.len()*p.r+p.z;
    let unused=(8-n*146%8)%8;
    if (key[35]&63)!=0 || (sig[sig.len()-1]&((1u8<<unused)-1))!=0{return Err(fail);}
    let mut prefix=[0u8;32];
    prefix[..4].copy_from_slice(&[0x47,0x50,3,p.id as u8]);
    prefix[4..21].copy_from_slice(&key[..17]);
    let mut st=[0u8;115];
    st[..32].copy_from_slice(&addr(&prefix,3,0,0,0,0,0));
    st[32..51].copy_from_slice(&key[17..]);
    st[51..87].copy_from_slice(msg);
    st[87..].copy_from_slice(&sig[..28]);
    let d=keccak256::hash(&st);
    let (md,groups)=p.msg.advice(d).ok_or(AggregateError::InvalidSignature)?;
    let claim=key.iter().chain(msg).chain(&sig[..32]).map(|&b|count(usize::from(b))).collect();
    let mut labels=Vec::with_capacity(n*4);
    let mut pts=Vec::with_capacity(n);
    for i in 0..n{
        let b=i*146;
        let pos=32+b/8;
        let shift=b%8;
        let mut x=[0u8;19];
        for j in 0..18{
            let z=u16::from_be_bytes([sig[pos+j],sig[pos+j+1]]);
            x[j]=(z>>(8-shift)) as u8;
        }
        x[18]=(sig[pos+18]<<shift)&0xc0;
        labels.extend([pack_16_bytes(&x),count(x[16] as usize),count(x[17] as usize),count((x[18]>>6) as usize)]);
        pts.push(x);
    }
    let root=recover(p,&prefix,&groups,&pts);
    let mut data=[0u8;55];
    data[..32].copy_from_slice(&addr(&prefix,23,groups[0]>>p.b,0,0,0,0));
    data[32..51].copy_from_slice(&root);
    data[51..].copy_from_slice(&sig[28..32]);
    let (wd,_)=p.wots.advice(keccak256::hash(&data)).ok_or(AggregateError::InvalidSignature)?;
    Ok(vec![("gp_claim",claim),("gp_points",labels),("gp_msg",md),("gp_wots",wd)])
}

