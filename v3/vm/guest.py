"""Generate a GP5 verification guest in the upstream aggregation program.
No changes to the machine, layout, Keccak circuit, transcript or proof verifier.
"""
from layout import *
import textwrap
def xx(terms):
 t=[str(x) for x in terms if x not in (0,'0',None)]
 return ' + '.join(t) if t else '0'
def mul(terms):
 t=[str(x) for x in terms if x not in (1,'1',None)]
 return ' * '.join(t) if t else '1'
def shift(term,b):
 if not b:return term
 return f'({term}) * {factor(b)}'
def factor(b):
 assert 0<=b<128
 return f'GEN ** {b}' if b<64 else ('Y_TOWER' if b==64 else f'(Y_TOWER * GEN ** {b-64})')
def pack(terms):
 assert len(terms)<=16
 return xx(shift(x,8*i) for i,x in enumerate(terms) if x)
def buf(x,i):return f'{x}[{i}]'
def code(s):return '\n'.join('    '+x for x in s)
def emitfunc(name,args,body,inline=True):
 return ('@inline\n' if inline else '')+'def '+name+'('+', '.join(args)+'):\n'+code(body)+'\n\n\n'
def address(prefix,role,index=None,layer=0,owner=None,heap=None,digit=0,step=0):
 # Address bytes 16..31, little-endian K limbs. The chosen graph index
 # already occupies address bytes 22..25 and cannot overlap other terms.
 return xx([prefix,role<<40,index,shift(layer,80) if layer else 0,
            shift(owner,88) if owner else 0,shift(heap,104) if heap else 0,
            shift(digit,112) if digit else 0,shift(step,120) if step else 0])
def bytes_at(s,off,n):
 return pack([buf(s,i) for i in range(off,off+n)])
def label_lo_hi(s):return (s+'a',s+'b')
class Program:
 def __init__(self,p):
    self.p=p
    self.procs={}
    self.count=0
    self.body=[]
    self.constants=[]
    assert p.n==21 and p.bits==162
 def add(self,line):self.body.append(line)
 def fresh(self,prefix='t'):
    self.count+=1
    return 'gg'+prefix+str(self.count)
 def bind(self,line):
    name=self.fresh()
    self.add(f'{name} = {line}')
    return name
 def bind_pair(self,line):
    names=label_lo_hi(self.fresh())
    self.add(', '.join(names)+' = '+line)
    return names
 def decl(self,name,args,body,inline=True):
    s=emitfunc(name,args,body,inline)
    if name in self.procs:assert self.procs[name]==s
    self.procs[name]=s
 def begin(self):
    # GP5 claims use the identical upstream 5-cell serialization.
    # Bytes 30..31 are key[30..32] for both schemes.
    a=self.add
    a('raw = StackBuf(104)')
    a('hint_witness(raw, "gp_claim")')
    a('octs = StackBuf(104)')
    a('for ii in unroll(0, 104):')
    a('    octs[ii] = byte_value(tabs, raw[ii])')
    # Explicitly check the six low unused bits of the public root.
    a('last = StackBuf(1)')
    a('hint_windows_exponent(last, octs[39], 6, 2, 1)')
    a('assert log(last[0]) < 4')
    a('assert octs[39] == tabs[last[0]] * GEN ** 6')
    for i,col in enumerate([[30,31]+list(range(14)),list(range(14,30)),list(range(36,52)),
                            list(range(52,68)),list(range(68,72))+list(range(32,36))]):
        a(f'signer[GEN ** {i}] = '+pack([buf('octs',x) for x in col]))
    lo=pack([0x85,self.p.id]+[buf('octs',i) for i in range(14)])
    a('head = '+lo)
    a('tail = '+bytes_at('octs',14,5))
    # Keccak-256(A3 || PK.root || M || R || counter). M is the frame hash then 8 zero bytes.
    a('md = StackBuf(2)')
    b=[buf('octs',i) for i in range(19,72)]+[0]*8+[buf('octs',i) for i in range(72,100)]+[1]
    cells=['head',address('tail',3)]+[pack(b[j:j+16]) for j in range(0,len(b),16)]
    assert len(cells)==8
    a('keccak_row(['+', '.join(cells+['CLOSE'])+'], md, out_two=1)')
 def digest(self,key,isw=False):
    p=self.p;w='ww' if isw else 'mm';pl=Plan(p,isw)
    a=self.add
    a(f'{w} = StackBuf({pl.length})')
    a(f'hint_witness({w}, "gp_{"wots" if isw else "msg"}")')
    # A product of g powers verifies each column's integer sum. Every
    # digit, complement and carry is range checked. All exponents in
    # these equations are below 2^33, far below the 64-bit group order.
    by=w+'xb'
    a(f'{by} = StackBuf(32)')
    for i in range(2):
        a(f'hint_windows_exponent({by}, {key}[{i}], 0, 8, 16, {16*i})')
        a(f'assert {key}[{i}] == '+pack([f'byte_value(tabs, {by}[{j}])' for j in range(16*i,16*(i+1))]))
    contrib=[[] for _ in range(16)]
    scalars={}; pieces={}
    for di,(name,ix,radix,weight) in enumerate(pl.digits):
        k=buf(w,di)
        a(f'assert log({k}) < {radix}')
        cols=pl.columns[di]
        terms={j:f'GEN ** ({c} * zv)' for j,c in enumerate(cols) if c and c!=1}
        for j,c in enumerate(cols):
            if c==1:contrib[j].append(k)
        tag=f'gp_{w}_{di}'
        values=list(terms.values())
        bits=[]
        if not isw and (name in ('first','index') or name.startswith('s')):
            bits=[f'const(zv // {1<<j} % 2)' for j in range((radix-1).bit_length())]
            values.extend(bits)
        if values:
            outs=[tag+'x'+str(l) for l in range(len(values))]
            self.decl(tag,['zv: Const'],['return '+', '.join(values)])
            a(', '.join(outs)+f' = match(log({k}), range(0, {radix}), lambda zv: {tag}(zv))')
            for j,q in zip(terms,outs):contrib[j].append(q)
            if bits:scalars.setdefault(name,[]).extend(outs[-len(bits):])
        pieces.setdefault(name,[]).append(k)
    n=len(pl.digits)
    nlim=len(pl.limit)
    # The quotient is at most floor(U / (g*D))-1 (or floor(U / DW)-1).
    prev='1'
    for j,hi in enumerate(pl.limit):
        v=pieces['q'][j];comp,carry=buf(w,n+2*j),buf(w,n+2*j+1)
        a(f'assert log({comp}) < 16')
        a(f'assert log({carry}) < 2')
        a(f'assert {v} * {comp} * {prev} == GEN ** {hi} * {carry} ** 16')
        prev=carry
    if nlim:a(f'assert {prev} == 1')
    prev='1'
    for j,items in enumerate(contrib):
        carry=buf(w,n+2*nlim+j)
        a(f'assert log({carry}) < 4096')
        chunk=31-2*j
        a('assert '+mul([prev]+items)+f' == {by}[{chunk}] * {by}[{chunk-1}] ** 256 * {carry} ** 65536')
        prev=carry
    a(f'assert {prev} == 1')
    if isw:
        ds=[pieces[f'd{i}'][0] for i in range(p.z)]
        a(f'assert {mul(ds)} == GEN ** {p.T}')
        return ds
    idx=scalars['index']
    assert len(idx)==p.h
    slots=[scalars['first']]+[scalars[f's{i}'] for i in range(p.r)]
    self.owners=[self.bind(xx(shift(x,i) for i,x in enumerate(b))) for b in slots]
    self.slots=slots
    self.indices=[]
    for drop in range(p.h+1):
        terms=[shift(b,8*(9-j//8)+j%8) for j,b in enumerate(idx[drop:])]
        self.indices.append(self.bind(xx(terms)) if terms else '0')
    self.index_bits=idx
    self.words=[]
    for i in range(p.r):
        rank=pieces[f'r{i}']
        v=self.bind(mul([t if j==0 else f'{t} ** {16**j}' for j,t in enumerate(rank)]))
        a(f'assert log({v}) < {p.N}')
        point=self.bind(f'gwords * ({v} ** {p.m})')
        self.words.append([self.bind(f'{point}[GEN ** {j}]') for j in range(p.m)])
 def points(self):
    p=self.p;a=self.add
    a(f'pts = StackBuf({6*p.labels})')
    a('hint_witness(pts, "gp_points")')
    self.pts=[]
    for i in range(p.labels):
        k=6*i
        a(f'assert log(pts[{k+5}]) < 4')
        hi=self.bind(xx([shift(f'byte_value(tabs, pts[{k+j+1}])',8*j) for j in range(4)]+[f'GEN ** 38 * tabs[pts[{k+5}]]']))
        self.pts.append((buf('pts',k),hi))

 def helpers(self):
    # In little-endian lane 2, retain bits 0..31 and 38..39 (MSB-first byte truncation).
    self.clip([11,11,10,6,2,8,8,8],{0,1,2,4})
    self.shift_helpers(5)
    self.gp_functions()
 def clip(self,windows,keep):
    assert sum(windows)==64 and max(windows)<=11
    t=[f'wn = StackBuf({len(windows)})']
    bits=0;yes=[];no=[]
    for j,w in enumerate(windows):
        t.extend([f'hint_windows_exponent(wn, second, {bits}, {w}, 1, {j})',f'assert log(wn[{j}]) < {1<<w}'])
        (yes if j in keep else no).append(shift(f'tabs[wn[{j}]]',bits))
        bits+=w
    t+=['tailout = '+xx(yes),'lane = tailout + '+xx(no),
        'upper = (second + lane) * Y_INV','assert_in_k(upper, upper)','return tailout']
    self.decl('gp_clip',['tabs','second'],t)
 def shift_helpers(self,extra):
    for align in range(1,8):
        # Each 128-bit head is repacked at a byte offset in its parent's block.
        # Reconstruct it from range-checked windows in the usual little-endian order.
        t=[];parts=[[],[],[]];back=[[],[]];windows=[]
        for j in range(2):
            for offset,length in [(0,64-8*align),(64-8*align,8*align)]:
                r=length
                while r:
                    d=min(11,r)
                    windows.append((j*64+offset,d))
                    r-=d;offset+=d
        t.append(f'win = StackBuf({len(windows)})')
        for j,(bit,n) in enumerate(windows):
            t.extend([f'hint_windows_exponent(win, word, {bit}, {n}, 1, {j})',f'assert log(win[{j}]) < {1<<n}',f'v{j} = tabs[win[{j}]]'])
            parts[(bit+8*align)//64].append(shift(f'v{j}',(bit+8*align)%64))
            back[bit//64].append(shift(f'v{j}',bit%64))
        t.append(f'assert word == {xx(back[0])} + Y_TOWER * ({xx(back[1])})')
        t.append('return '+', '.join(xx(x) for x in parts))
        self.decl('gp_shift'+str(align),['tabs','word'],t,False)
    t=[f'win = StackBuf({extra})',f'hint_windows_exponent(win, high, 0, 8, {extra})']
    vals=[]
    for j in range(extra):
        t.append(f'v{j} = byte_value(tabs, win[{j}])')
        vals.append(f'v{j}')
    t.append('assert high == '+pack(vals))
    for n in range(1,extra):
        sp='    ' if n!=1 else ''
        if sp:t.append(f'if const(n == {n}):')
        t.append(sp+'aa = '+pack([0]*(8-n)+vals[:n]))
        t.append(sp+'bb = '+pack(vals[n:]))
    self.decl('gp_tailparts',['tabs','high','n: Const'],t+['return aa, bb'])
 def gp_functions(self):
    self.decl('gp_step',['tabs','headin','addrin','x','hi'],[
        'out = StackBuf(2)',
        'keccak_row([headin, addrin, x, hi + GEN ** 40, 0, 0, 0, 0, CLOSE], out, out_two=1)',
        'return out[0], gp_clip(tabs, out[1])'],False)
    self.decl('gp_walk',['tabs','headin','addrin','x','hi','top: Const','digit: Const'],[
        'curx = x','curhi = hi',
        'for kk in unroll(top - digit, top):',
        '    curx, curhi = gp_step(tabs, headin, addrin + Y_TOWER * GEN ** 56 * kk, curx, curhi)',
        'return curx, curhi'],False)
    self.decl('gp_select',['bit','xa','xb','ya','yb'],[
        'da = bit * (xa + ya)','db = bit * (xb + yb)',
        'return xa + da, xb + db, ya + da, yb + db'])
 def lane_stream(self,labels,nbytes=21,prefix=0):
    n=len(labels);assert n>0
    out=[[] for x in range((prefix+nbytes*n+7)//8)]
    for i,(lo,hi) in enumerate(labels):
        k,off=divmod(prefix+nbytes*i,8)
        if off:
            var=self.fresh()
            self.add(f'{var}a, {var}b, {var}c = gp_shift{off}(tabs, {lo})')
            for j,suffix in enumerate('abc'):out[k+j].append(var+suffix)
        else:
            var=self.fresh()
            self.add(f'{var}a, {var}b = split_limbs({lo})')
            out[k].append(var+'a');out[k+1].append(var+'b')
        if off<=24-nbytes:
            out[k+2].append(shift(hi,off*8))
        else:
            a,b=self.bind_pair(f'gp_tailparts(tabs, {hi}, {8-off})')
            out[k+2].append(a);out[k+3].append(b)
    return [xx(v) for v in out]
 def compress(self,addr,labels):
    length=32+21*len(labels)
    assert length<=127
    out=self.fresh();self.add(f'{out} = StackBuf(2)')
    if len(labels)==1:
        return self.bind_pair(f'gp_step(tabs, head, {addr}, {labels[0][0]}, {labels[0][1]})')
    limbs=self.lane_stream(labels)
    if length%8==0:limbs.append('1')
    else:limbs[-1]+=f' + {1<<(8*(length%8))}'
    limbs+=['0']*(12-len(limbs))
    cells=['head',addr]
    for i in range(0,12,2):
        cells.append(xx([limbs[i],shift(limbs[i+1],64) if limbs[i+1]!='0' else 0]))
    self.add('keccak_row(['+', '.join(cells+['CLOSE'])+f'], {out}, out_two=1)')
    return buf(out,0),self.bind(f'gp_clip(tabs, {out}[1])')
 def walk(self,addr,pt,cap,x=None):
    if cap==0:return pt
    addr=self.bind(addr)
    args=', '.join(['tabs','head',addr,*pt,str(cap)])
    if x is None:
        return self.bind_pair(f'gp_walk({args}, {cap})')
    # The table and the WOTS decoder already bound their digits. The check
    # remains at the dispatch as a local invariant of every match site.
    self.add(f'assert log({x}) < {cap+1}')
    return self.bind_pair(f'match(log({x}), range(0, {cap+1}), lambda zz: gp_walk({args}, zz))')
 def order(self,bit,x,y):
    v=self.fresh()
    self.add(f'{v}a, {v}b, {v}c, {v}d = gp_select({bit}, {x[0]}, {x[1]}, {y[0]}, {y[1]})')
    return [(v+'a',v+'b'),(v+'c',v+'d')]
 def graph(self):
    p=self.p
    child=None
    index=self.indices[0]
    def heap(bits,drop):
        return self.bind(xx([1<<(len(bits)-drop)]+[shift(x,i) for i,x in enumerate(bits[drop:])]))
    for layer in reversed(range(p.r)):
        number=self.owners[layer]
        bits=self.slots[layer+1]
        word=self.words[layer]
        v=self.pts[layer*p.m:(layer+1)*p.m]
        heaps=[heap(bits,i) for i in range(p.L+1)]
        def ad(role,z,digit=0):
            return address('tail',role,index,layer,number,z,digit)
        for d in reversed(range(p.L+1)):
            z=heaps[p.L-d]
            guards=[self.walk(ad(11,z,i),v[i],p.c[i],word[i]) for i,depth in enumerate(p.pos,p.L) if depth==d]
            if d==p.L:
                payload=guards+([] if child is None else [child])
            else:
                link=heaps[p.L-d-1]
                own=self.walk(ad(12,link),child,p.c[d])
                sib=self.walk(ad(12,link+' + 1'),v[d],p.c[d],word[d])
                payload=guards+self.order(bits[p.L-d-1],own,sib)
            child=self.compress(ad(13,z),payload)
    self.off=p.r*p.m
    for depth,bit in enumerate(self.slots[0],1):
        z=heap(self.slots[0],depth)
        child=self.compress(address('tail',14,index,heap=z),self.order(bit,child,self.pts[self.off]))
        self.off+=1
    return self.path(child,1,0,p.b)
 def path(self,child,layer,start,height):
    for i in range(1,height+1):
        idx=start+i
        ad=address('tail',24,self.indices[idx],layer,i)
        child=self.compress(ad,self.order(self.index_bits[idx-1],child,self.pts[self.off]))
        self.off+=1
    return child
 def wots(self,child):
    p=self.p;idx=self.indices[p.b];a=self.add
    a('wd = StackBuf(2)')
    ad=address('tail',23,idx)
    ctr=bytes_at('octs',100,3)
    a(f'keccak_row([head, {ad}, {child[0]}, {child[1]} + ({ctr}) * GEN ** 40 + Y_TOWER * (octs[103] + GEN ** 8), 0, 0, 0, 0, CLOSE], wd, out_two=1)')
    digits=self.digest('wd',True)
    ends=[]
    for i,c in enumerate(p.W):
        ends.append(self.walk(address('tail',21,idx,0,i),self.pts[self.off],c,digits[i]))
        self.off+=1
    leaf=self.fresh()
    length=32+21*p.z
    cells=(length+15)//16
    a(f'stream = StackBuf({cells})')
    a('stream[0] = head')
    a('stream[1] = '+address('tail',22,idx))
    limbs=self.lane_stream(ends)
    if len(limbs)%2:limbs.append('0')
    for j in range(0,len(limbs),2):
        a(f'stream[{2+j//2}] = '+xx([limbs[j],shift(limbs[j+1],64) if limbs[j+1]!='0' else 0]))
    a(f'{leaf} = StackBuf(2)')
    a(f'keccak_cells(stream, {leaf}, len={length})')
    val=buf(leaf,0),self.bind(f'gp_clip(tabs, {leaf}[1])')
    return self.path(val,0,p.b,p.a)
 def build(self):
    p=self.p
    self.helpers()
    self.begin()
    self.digest('md')
    self.points()
    top=self.wots(self.graph())
    assert self.off==p.labels
    self.add(f'assert {top[0]} == '+bytes_at('octs',19,16))
    self.add(f'assert {top[1]} == '+bytes_at('octs',35,5))
    self.add('return')
    self.decl('verify_graft',['signer','tabs','gwords'],self.body)
    ww=[v for x in words(p.c,p.e) for v in x]
    assert len(ww)==p.N*p.m
    self.constants.append('GP_WORDS = '+str(ww))
    self.decl('gp_init_words',[],[f'ws = HeapBuf({len(ww)})',f'for iw in unroll(0, {len(ww)}):',
                '    ws[GEN ** iw] = GEN ** GP_WORDS[iw]','return ws'],False)
    raw=(up/'guests/lean_ethereum.py').read_text()
    start=raw.index('# ======================== leanSPHINCS signature verification')
    end=raw.index('# ========================== statements and the claim lists',start)
    raw=raw[:start]+'\n# GP5 fixed-message GRAFT signature verification.\n\n'+''.join(self.procs.values())+raw[end:]
    raw=raw.replace('    for xj in mul_range(1, n_raw_s_g):','    gwords = gp_init_words()\n    for xj in mul_range(1, n_raw_s_g):')
    raw=raw.replace('verify_lean_sphincs(lean_sphincs_table * (off_hint ** CLAIM_CELLS), tabs)','verify_graft(lean_sphincs_table * (off_hint ** CLAIM_CELLS), tabs, gwords)')
    i=raw.index('FIELD_BITS = 192')
    return raw[:i]+'\n'.join(self.constants)+'\n'+raw[i:]
if __name__=='__main__':
 for p in profiles:
    if len(sys.argv)==1 or str(p.id) in sys.argv[1:]:
        s=Program(p).build()
        print(p.name,len(s),s.count('\n'))
        (pilot/'guests'/f'gp5_{p.id}.py').write_text(s)

