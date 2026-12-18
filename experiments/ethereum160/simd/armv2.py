#!/usr/bin/env python3
"""Generate Arm kernels for two architectures with different execution resources."""
import sys
from pathlib import Path
from generate import pi,rho

RC=(0x1,0x8082,0x800000000000808a,0x8000000080008000,0x808b,
    0x80000001,0x8000000080008081,0x8000000000008009,0x8a,0x88,0x80008009,0x8000000a,
    0x8000808b,0x800000000000008b,0x8000000000008089,0x8000000000008003,
    0x8000000000008002,0x8000000000000080,0x800a,0x800000008000000a,0x8000000080008081,
    0x8000000000008080,0x80000001,0x8000000080008008)

def regs(n):return list(range(n))
def v(i):return 'v%d.16b'%i
def d(i):return 'v%d.2d'%i

def vector(mix=0):
    """Each explicit EOR or BIC can use more issue ports on Neoverse V2."""
    a=regs(25)
    rounds=[]
    for r in range(24):
        z=[];emit=z.append
        f=sorted(set(range(32))-set(a))
        c=f[:5];diff=[f[5],c[0],c[1],c[2],c[3]]
        for j in (0,1):
            if mix&(1<<j):
                for i in range(5):
                    u=a[i] if not j else c[i]
                    emit(f'eor3 {v(c[i])}, {v(u)}, {v(a[10*j+5+i])}, {v(a[10*j+10+i])}')
            else:
                for t in range(2):
                    for i in range(5):
                        u=a[i] if not j and not t else c[i]
                        emit(f'eor {v(c[i])}, {v(u)}, {v(a[10*j+5+5*t+i])}')
        for i in [0,2,4,1,3]:
            if mix&4:
                emit(f'rax1 {d(diff[i])}, {d(c[(i+4)%5])}, {d(c[(i+1)%5])}')
            else:
                emit(f'ushr {d(f[6])}, {d(c[(i+1)%5])}, #63')
                emit(f'sli {d(f[6])}, {d(c[(i+1)%5])}, #1')
                emit(f'eor {v(diff[i])}, {v(c[(i+4)%5])}, {v(f[6])}')
        b=[None]*25
        for i in (5*y+x for y in range(5) for x in [0,2,4,1,3]):
            b[pi(i)]=a[i]
            if i==0:emit(f'eor {v(a[i])}, {v(a[i])}, {v(diff[i%5])}')
            elif mix&16 and i%4==0:
                emit(f'eor {v(f[6])}, {v(a[i])}, {v(diff[i%5])}')
                emit(f'ushr {d(a[i])}, {d(f[6])}, #{64-rho[i]}')
                emit(f'sli {d(a[i])}, {d(f[6])}, #{rho[i]}')
            else:
                emit(f'xar {d(a[i])}, {d(a[i])}, {d(diff[i%5])}, #{64-rho[i]}')
        # A constant is cheaper to load into a vector than to materialize
        # several disjoint immediates. x1 is the table base in the pair ABI.
        emit(f'ldr d{f[6]}, [x1, #{8*r}]')
        emit(f'dup {d(f[6])}, v{f[6]}.d[0]')
        a=b[:]
        for y in range(5):
            i=5*y
            if mix&8 and y%2==0:
                a[i:i+2]=f[:2]
                f[:2]=b[i:i+2]
                for x in range(5):
                    emit(f'bcax {v(a[i+x])}, {v(b[i+x])}, {v(b[i+(x+2)%5])}, {v(b[i+(x+1)%5])}')
            else:
                for x in range(5):
                    emit(f'bic {v(f[x])}, {v(b[i+(x+2)%5])}, {v(b[i+(x+1)%5])}')
                for x in range(5):
                    emit(f'eor {v(a[i+x])}, {v(f[x])}, {v(b[i+x])}')
        emit(f'eor {v(a[0])}, {v(a[0])}, {v(f[6])}')
        rounds.append(z)
    return rounds,a

def scalar():
    """Maintain a rotation offset for each word. Shifted-register XOR/BIC
    combine alignment with the Boolean operation. The pi step renames registers.
    x18 is untouched. One lane is saved while the five parities are live."""
    pool=list(range(18))+list(range(19,31))
    a=pool[:25];start=a[:]
    o=[0]*25;rounds=[]
    for r in range(24):
        z=[];emit=z.append
        def logical(op,out,x,y,amount):
            emit(f'{op} x{out}, x{x}, x{y}'+(f', ror #{amount%64}' if amount%64 else ''))
        c=sorted(set(pool)-set(a))
        co=o[:5]
        for j in range(5,25,5):
            for i in range(5):
                logical('eor',c[i],a[i] if j==5 else c[i],a[i+j],co[i]-o[i+j])
        emit(f'str x{a[0]}, [sp, #104]')
        diff=[a[0],c[0],c[1],c[2],c[3]]
        for i in [0,2,4,1,3]:
            logical('eor',diff[i],c[(i+4)%5],c[(i+1)%5],co[(i+4)%5]-co[(i+1)%5]-1)
        a[0]=c[4]
        emit(f'ldr x{a[0]}, [sp, #104]')
        b=[None]*25;bo=[0]*25
        for i in range(25):
            logical('eor',a[i],a[i],diff[i%5],o[i]-co[(i+4)%5])
            b[pi(i)]=a[i];bo[pi(i)]=(o[i]+rho[i])%64
        a,o=b,bo
        for row in range(0,25,5):
            for x in range(5):
                j=row+(x+1)%5;k=row+(x+2)%5
                logical('bic',diff[x],a[k],a[j],o[k]-o[j])
            for x in range(5):
                logical('eor',a[row+x],a[row+x],diff[x],o[row+x]-o[row+(x+2)%5])
        assert o[0]==0
        emit(f'movz x{diff[0]}, #{RC[r]&65535}')
        for shift in [16,32,48]:
            part=(RC[r]>>shift)&65535
            if part:emit(f'movk x{diff[0]}, #{part}, lsl #{shift}')
        emit(f'eor x{a[0]}, x{a[0]}, x{diff[0]}')
        rounds.append(z)
    return rounds,start,a,o

def routine(name,code):
    return ['#ifdef __APPLE__','.globl _'+name,'.p2align 6','_'+name+':',
            '#else','.globl '+name,'.type '+name+',%function','.p2align 6',name+':','#endif',
            '.cfi_startproc','hint #34']+code+['ret','.cfi_endproc','#ifndef __APPLE__',
            '.size '+name+',.-'+name,'#endif']

def frame(integer,simd):
    regs=[('x',n) for n in range(19,31,2) if integer]+[('d',n) for n in range(8,16,2) if simd]
    size=16*len(regs)+(16 if integer else 0)+(16 if integer and simd else 0)
    start=[f'sub sp, sp, #{size}',f'.cfi_def_cfa_offset {size}']
    end=[]
    for i,(t,n) in enumerate(regs):
        off=16*i+(16 if integer and t=='d' else 0)
        pair=f'{t}{n}, {t}{n+1}, [sp, #{off}]'
        start+=[f'stp {pair}']
        end+=[f'ldp {pair}']
        if t=='x':
            start+=[f'.cfi_offset {n}, {off-size}',f'.cfi_offset {n+1}, {off-size+8}']
    return start,end+[f'add sp, sp, #{size}', '.cfi_def_cfa_offset 0']

def simple_scalar():
    rounds,a,t,rot=scalar()
    start,end=frame(True,False)
    z=start+['str x0, [sp, #96]']
    for i in range(1,25,2):z.append(f'ldp x{a[i]}, x{a[i+1]}, [x0, #{i*8}]')
    z+=['ldr x0, [x0]']
    for rr in rounds:z+=rr
    dest=next(x for x in range(31) if x!=18 and x not in t)
    z.append(f'ldr x{dest}, [sp, #96]')
    for i in range(25):
        if rot[i]:z.append(f'ror x{t[i]}, x{t[i]}, #{(-rot[i])%64}')
    for i in range(0,24,2):z.append(f'stp x{t[i]}, x{t[i+1]}, [x{dest}, #{i*8}]')
    z.append(f'str x{t[24]}, [x{dest}, #192]')
    return routine('graft_scalar',z+end)
def simple_vector(mix):
    rounds,t=vector(mix)
    start,end=frame(False,True)
    z=start+[f'ldp q{i}, q{i+1}, [x0, #{16*i}]' for i in range(0,24,2)]+['ldr q24, [x0,#384]']
    for rr in rounds:z+=rr
    z+=[f'stp q{t[i]}, q{t[i+1]}, [x0, #{16*i}]' for i in range(0,24,2)]+[f'str q{t[24]}, [x0,#384]']
    return routine(f'graft_pair_{mix}',z+end)

def hybrid(mix):
    # A triple schedules two vector lanes and one integer lane. The scalar
    # and vector rounds share only their public round constant.
    integer,start_i,t,o=scalar()
    vec,y=vector(mix)
    start,end=frame(True,True)
    z=start+['stp x0, x1, [sp, #176]']
    for i in range(25):z.append(f'ldr q{i}, [x0, #{i*64}]')
    for i in reversed(range(25)):
        if i!=1:z.append(f'ldr x{start_i[i]}, [x1, #{i*64}]')
    z.append('ldr x1, [x1,#64]')
    for ir,vr in zip(integer,vec):
        finish=vr[-1]
        last=vr[-1].split(', ')[-1].split('.')[0]
        reg=ir[-1].split(', ')[-1]
        vr=[op for op in vr[:-1] if not op.startswith(('ldr d','dup '))]
        prev=0
        for i,op in enumerate(ir,1):
            z.append(op)
            upto=len(vr)*i//len(ir)
            z+=vr[prev:upto];prev=upto
        z.append(f'dup {last}.2d, {reg}')
        z.append(finish)
    free=[x for x in range(31) if x!=18 and x not in t]
    z.append(f'ldp x{free[0]}, x{free[1]}, [sp, #176]')
    for i in range(25):
        if o[i]:z.append(f'ror x{t[i]}, x{t[i]}, #{(-o[i])%64}')
        z.append(f'str x{t[i]}, [x{free[1]}, #{64*i}]')
        z.append(f'str q{y[i]}, [x{free[0]}, #{64*i}]')
    return routine(f'graft_mixed_{mix}',z+end)
def strided_pair(mix):
    rounds,t=vector(mix)
    start,end=frame(False,True)
    z=start+[f'ldr q{i}, [x0, #{64*i}]' for i in range(25)]
    for rr in rounds:z+=rr
    z+=[f'str q{t[i]}, [x0, #{64*i}]' for i in range(25)]
    return routine(f'graft_stride_{mix}',z+end)
def write(path,modes):
    lines=['.text','#ifdef __linux__','.arch armv8.4-a+sha3','#endif']+simple_scalar()
    for mode in modes:
        if mode>=100:
            lines+=hybrid(mode-100)+strided_pair(mode-100)
        elif mode>=0:lines+=simple_vector(mode)
    lines+=['#ifndef __APPLE__','.section .note.GNU-stack,"",%progbits','#endif']
    path.write_text('\n'.join(lines)+'\n')
if __name__=='__main__':
    write(Path(sys.argv[1]),list(map(int,sys.argv[2:])))
