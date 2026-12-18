#!/usr/bin/env python3
"""Emit Keccak-f with a fixed register allocation for all 24 rounds."""
from pathlib import Path
from sys import argv

rho=[0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14]
def pi(i):
    x,y=i%5,i//5
    return y+5*((2*x+3*y)%5)

def emit(arch):
    arm=arch=='arm'
    code=[]
    def put(s):
        code.append('    "' + s + r'\n\t"')
    def op(name,*rr,tail='',ty='16b'):
        if arm:
            put(name+' '+', '.join(f'v{r}.{ty}' for r in rr)+tail)
        else:
            put(name+' '+', '.join(f'%%zmm{r}' for r in reversed(rr)))
    def io(order,load):
        if arm:
            # The scalar and dual paths share a round body.
            put('cbz %w[dual], 1f')
            for t,k in [('q',16),('d',8)]:
                for i in range(0,24,2):
                    put(f'{"ldp" if load else "stp"} {t}{order[i]}, {t}{order[i+1]}, [%[p], #{i*k}]')
                put(f'{"ldr" if load else "str"} {t}{order[24]}, [%[p], #{24*k}]')
                if k==16:
                    put('b 2f')
                    put('1:')
            put('2:')
        else:
            for i,v in enumerate(order):
                args=[f'{i*64}(%[p])',f'%%zmm{v}']
                if not load: args.reverse()
                put('vmovdqu64 '+', '.join(args))
    a=list(range(25))
    io(a,True)
    for r in range(24):
        f=sorted(set(range(32))-set(a))
        c=f[:5]
        # Theta. Visit the differences in cyclic order, recycling parity
        # registers only at their last use.
        if not arm:
            for i in range(5): op('vmovdqa64',c[i],a[i])
        for i in range(5):
            if arm: op('eor3',c[i],a[i],a[i+5],a[i+10])
            else: op('vpternlogq $0x96,',c[i],a[i+5],a[i+10])
        for i in range(5):
            if arm: op('eor3',c[i],c[i],a[i+15],a[i+20])
            else: op('vpternlogq $0x96,',c[i],a[i+15],a[i+20])
        d=[f[5],c[0],c[1],c[2],c[3]]
        for i in [0,2,4,1,3]:
            if arm:
                op('rax1',d[i],c[(i+4)%5],c[(i+1)%5],ty='2d')
            else:
                op('vprolq $1,',f[6],c[(i+1)%5])
                op('vpxorq',d[i],c[(i+4)%5],f[6])
        b=[None]*25
        for i in (5*y+x for y in range(5) for x in [0,2,4,1,3]):
            b[pi(i)]=a[i]
            if arm: op('xar',a[i],a[i],d[i%5],tail=f', #{(-rho[i])%64}',ty='2d')
            else: op('vpxorq',a[i],a[i],d[i%5])
        if not arm:
            for i in range(1,25):
                op('vprolq $%d,'%rho[i],a[i],a[i])
        if arm:
            put('ld1r {v'+str(f[6])+'.2d}, [%[k]], #8')
        else:
            put(f'vpbroadcastq {r*8}(%[k]), %%zmm{f[6]}')
        # Chi. Preserve the first two inputs until the row is complete.
        # The Arm instructions allow renaming the output registers.
        a=b[:]
        for y in range(5):
            i=5*y
            if arm:
                a[i:i+2]=f[:2]
                f[:2]=b[i:i+2]
                for x in range(5):
                    op('bcax',a[i+x],b[i+x],b[i+(x+2)%5],b[i+(x+1)%5])
            else:
                op('vmovdqa64',f[0],b[i])
                op('vmovdqa64',f[1],b[i+1])
                row=b[i:i+5]+f[:2]
                for x in range(5): op('vpternlogq $0xd2,',a[i+x],row[x+1],row[x+2])
        assert len(set(a))==25 and f[6] not in a
        op('eor' if arm else 'vpxorq',a[0],a[0],f[6])
    io(a,False)
    return '\n'.join(code)+'\n'

if __name__=='__main__':
    directory=Path(argv[1] if len(argv)>1 else '.build')
    directory.mkdir(exist_ok=True,parents=True)
    for arch in ('arm','x86'):
        (directory/('rounds-'+arch+'.inc')).write_text(emit(arch))
