"""20-byte leanSPHINCS from PR #90. Same generic layout helpers as GP5."""
from guest import *
def fixed(x):
    return [str(b) for b in x]
def full(s,b):
    return xx(shift(v,i+b) for i,v in enumerate(s))
def bei(s,n=4):
    assert len(s)<=n*8
    return [full(s[k*8:k*8+8],0) for k in reversed(range(n))]
def lanes(b):
    return [pack(b[i:i+16]) for i in range(0,len(b),16)]
def octets(name,start,end):return [buf(name,i) for i in range(start,end)]
def adrs(layer,tree,typ,leaf=[],a=0,b=[]):
    b=fixed(b.to_bytes(4,'big')) if isinstance(b,int) else bei(b)
    return [str(layer)]+[0]*4+bei(tree)+[str(typ)]+bei(leaf)+fixed(a.to_bytes(4,'big'))+b
def be_word(x):return int.from_bytes(x.to_bytes(4,'big'),'little')
class SP(Program):
 def __init__(self):
    self.procs={};self.count=0;self.body=[];self.constants=[]
 def begin(self):
    a=self.add
    a('raw = StackBuf(92)')
    a('hint_witness(raw, "ls_claim")')
    a('octs = StackBuf(92)')
    a('for ii in unroll(0, 92):')
    a('    octs[ii] = byte_value(tabs, raw[ii])')
    for i,col in enumerate([[30,31]+list(range(14)),list(range(14,30)),list(range(36,52)),
                            list(range(52,68)),list(range(68,72))+list(range(32,36))]):
        a(f'signer[GEN ** {i}] = '+pack([buf('octs',x) for x in col]))
    a('head = '+bytes_at('octs',0,16))
    a('md = StackBuf(2)')
    pre=octets('octs',72,92)+octets('octs',0,40)+fixed(b'\0\x12leanSPHINCS:160-v1')+octets('octs',40,72)+[0]*8+[1]
    cells=lanes(pre)
    assert len(cells)==8
    a('keccak_row(['+', '.join(cells+['CLOSE'])+'], md, out_two=1)')
    # H_msg. The missing six FORS bits and unused index bits are never tested.
    a('mb = StackBuf(256)')
    for i in range(2):
        a(f'hint_windows_exponent(mb, md[{i}], 0, 1, 128, {128*i})')
    a('mc = StackBuf(256)')
    a('for ib in unroll(0, 256):')
    a('    assert log(mb[ib]) < 2')
    a('    mc[ib] = tabs[mb[ib]]')
    for i in range(2):
        parts=[full(octets('mc',b,b+16),0) for b in range(128*i,128*(i+1),16)]
        a(f'assert md[{i}] == '+xx(shift(v,16*k) for k,v in enumerate(parts)))
    big=[f'mc[{i^7}]' for i in range(256)]
    self.forsbits=[big[b:b+10][::-1] for b in range(0,170,10)]
    self.index=big[211:216][::-1]+big[183:208][::-1]
    assert len(self.index)==30
    self.pts=[]
    a('pts = StackBuf(1685)')
    a('hint_witness(pts, "ls_points")')
    a('ctl = StackBuf(12)')
    a('hint_witness(ctl, "ls_counter")')
    for k in range(337):
        hi=self.bind(pack([f'byte_value(tabs, pts[{5*k+j+1}])' for j in range(4)]))
        self.pts.append((buf('pts',5*k),hi))
    self.off=0
 def pt(self):
    self.off+=1;return self.pts[self.off-1]
 def helpers(self):
    self.clip([11,11,10,11,11,10],{0,1,2})
    self.shift_helpers(4)
    self.decl('gp_select',['bit','xa','xb','ya','yb'],[
        'da = bit * (xa + ya)','db = bit * (xb + yb)',
        'return xa + da, xb + db, ya + da, yb + db'])
    self.decl('sp_step',['tabs','headin','a1','a2','a3','x','hi'],[
        's0, s1, s2 = gp_shift2(tabs, x)',
        'out = StackBuf(2)',
        'keccak_row([headin, a1, a2 + Y_TOWER * (a3 + s0), s1 + Y_TOWER * (s2 + GEN ** 16 * hi + GEN ** 48), 0, 0, 0, 0, CLOSE], out, out_two=1)',
        'return out[0], gp_clip(tabs, out[1])'],False)
    self.decl('sp_walk',['tabs','headin','a1','a2','x','hi','start: Const'],[
        'curx = x','curhi = hi',
        'for kk in unroll(start, 15):',
        '    curx, curhi = sp_step(tabs, headin, a1, a2, kk * GEN ** 8, curx, curhi)',
        'return curx, curhi'],False)
    self.decl('sp_node',['tabs','headin','a1','a2','a3','x0','x1','y0','y1'],[
        's0, s1, s2 = gp_shift2(tabs, x0)',
        't0, t1, t2 = gp_shift6(tabs, y0)',
        'lo, hi = gp_tailparts(tabs, y1, 2)',
        'out = StackBuf(2)',
        'keccak_row([headin, a1, a2 + Y_TOWER * (a3 + s0), s1 + Y_TOWER * (s2 + GEN ** 16 * x1 + t0), t1 + Y_TOWER * (t2 + lo), hi + GEN ** 16, 0, 0, CLOSE], out, out_two=1)',
        'return out[0], gp_clip(tabs, out[1])'],False)
 def addr(self,addr):
    return [pack(octets('octs',16,20)+addr[:12]),pack(addr[12:20]),pack(addr[20:22])]
 def node(self,addr,points):
    proc='sp_step' if len(points)==1 else 'sp_node'
    args=['tabs','head']+self.addr(addr)+[v for pt in points for v in pt]
    return self.bind_pair(proc+'('+', '.join(args)+')')
 def many(self,addr,pts,suffix=[],squeeze=False):
    a=self.add
    length=42+20*len(pts)+len(suffix)
    z=self.lane_stream(pts,20,2)
    ad=self.addr(addr)
    z[0]=xx([ad[2],z[0]])
    if suffix:
        off=(42+20*len(pts))%8
        assert off==6 and len(suffix)==4
        z[-1]+=' + '+pack([0]*off+suffix[:2])
        z.append(pack(suffix[2:]))
    limbs=[ad[1]]+z
    if len(limbs)%2:limbs.append('0')
    cells=['head',ad[0]]+[xx([limbs[i],shift(limbs[i+1],64) if limbs[i+1]!='0' else 0]) for i in range(0,len(limbs),2)]
    assert len(cells)==(length+15)//16
    stream=self.fresh('stream')
    a(f'{stream} = StackBuf({len(cells)})')
    for j,v in enumerate(cells):
        a(f'{stream}[{j}] = '+v)
    leaf=self.fresh()
    a(f'{leaf} = StackBuf(2)')
    a(f'keccak_cells({stream}, {leaf}, len={length})')
    if squeeze:return leaf
    return buf(leaf,0),self.bind(f'gp_clip(tabs, {leaf}[1])')
 def fors(self):
    nodes=[];tree=self.index[5:];leaf=self.index[:5]
    for j,bits in enumerate(self.forsbits):
        suffix=[(j>>i)&1 for i in range(5)]
        def nodead(d):return adrs(0,tree,3,leaf,d,bits[d:]+suffix)
        pt=self.node(nodead(0),[self.pt()])
        for d in range(10):
            pt=self.node(nodead(d+1),self.order(bits[d],pt,self.pt()))
        nodes.append(pt)
    return self.many(adrs(0,tree,4,leaf),nodes)
 def wots(self,layer,tree,leaf,current):
    a=self.add
    ctr=[f'byte_value(tabs, ctl[{4*layer+j}])' for j in range(4)]
    wd=self.many(adrs(layer,tree,7,leaf),[current],ctr,True)
    digits='dd'+str(layer)
    a(f'{digits} = StackBuf(64)')
    for j in range(2):
        a(f'hint_windows_exponent({digits}, {wd}[{j}], 0, 4, 32, {32*j})')
        parts=[]
        for i in range(32):
            digit=buf(digits,i+32*j)
            a(f'assert log({digit}) < 16')
            parts.append(shift(f'tabs[{digit}]',i*4))
        a(f'assert {wd}[{j}] == '+xx(parts))
    ds=[buf(digits,i^1) for i in range(40)]
    a('assert '+mul(ds)+' == GEN ** 375')
    ends=[]
    for i,d in enumerate(ds):
        upper,lower,_=self.addr(adrs(layer,tree,0,leaf,i))
        args=', '.join(['tabs','head',self.bind(upper),self.bind(lower),*self.pt()])
        ends.append(self.bind_pair(f'match(log({d}), range(0, 16), lambda zz: sp_walk({args}, zz))'))
    return self.many(adrs(layer,tree,1,leaf),ends)
 def build(self):
    self.helpers();self.begin()
    pt=self.fors()
    idx=self.index
    for layer,height in enumerate((5,5,20)):
        tree=idx[height:];leaf=idx[:height]
        pt=self.wots(layer,tree,leaf,pt)
        for d in range(height):
            pt=self.node(adrs(layer,tree,2,[],d+1,leaf[d+1:]),self.order(leaf[d],pt,self.pt()))
        idx=tree
    assert not idx and self.off==337
    self.add(f'assert {pt[0]} == '+bytes_at('octs',20,16))
    self.add(f'assert {pt[1]} == '+bytes_at('octs',36,4))
    self.add('return')
    self.decl('verify_lean_sphincs',['signer','tabs'],self.body)
    raw=(up/'guests/lean_ethereum.py').read_text()
    start=raw.index('# ======================== leanSPHINCS signature verification')
    end=raw.index('# ========================== statements and the claim lists',start)
    return raw[:start]+'\n# leanSPHINCS PR #90, experimental 40+32 byte claim.\n\n'+''.join(self.procs.values())+raw[end:]
if __name__=='__main__':
    out=SP().build()
    print('leanSPHINCS-160',len(out),out.count('\n'))
    (pilot/'guests/gp5_0.py').write_text(out)
