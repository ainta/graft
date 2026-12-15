"""Decode a device packet and the selected public nodes into a signature, without a seed.
This is a second implementation of the host side. Its only inputs are public data.
"""
from independent import Ref,here,choice
from gp5 import H,pack,unpack,parts
def complete(profile,pk,message,packet,public):
    signer=Ref(profile,pk)
    p=signer.p; s=signer.s
    d,b,a=signer.heights;cut=b-5
    q=s['signer_labels']+cut
    assert len(message)==40 and len(packet)==51+(162*q+7)//8
    index=signer.decode(H(signer.A(3)+packet[38:51]+message+packet[:30]))[0]
    i=index>>d; bucket=i>>b
    t=4+(p.z*162+7)//8
    assert len(public)==t+21*(32+a)
    nodes=unpack(packet[51:],q)
    ticket=unpack(public[4:t],p.z)
    row=parts(public[t:t+21*32],21)
    remaining=parts(public[t+21*32:],21)
    for height in range(cut,b):
        nodes.append(row[(i>>height)%(1<<(b-height)) ^ 1])
        first=bucket<<(b-height)
        row=[signer.label(signer.A(24,(first+j)//2,4,height+1)+row[j]+row[j+1])
             for j in range(0,len(row),2)]
    sig=packet[:38]+public[:4]+packet[38:51]+pack(nodes+ticket+remaining)
    assert signer.verify_full(message,sig)
    return sig
def replay(profile):
    directory=here/'runs'
    record=(directory/f'{profile}.raw').read_bytes()
    size=choice(profile)[-1]['bytes']
    packet=(directory/f'{profile}.part').read_bytes()
    public=(directory/f'{profile}.proof').read_bytes()
    sig=complete(profile,record[:40],record[40:80],packet,public)
    assert sig==record[80:80+size]
    print(profile,'device',len(packet),'public proof inputs',len(public),'signature',len(sig),'identical')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Please run without Python -O.')
    for profile in [204,205,206,208,209]:replay(profile)

