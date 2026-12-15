"""Offline consistency check of all four full benchmark runs and test logs."""
from pathlib import Path
import json,hashlib,csv,re
from fractions import Fraction
import sys
here=Path(__file__).resolve().parent
def read(name):return json.loads((here/name).read_text())
def sha(s):return hashlib.sha256(s).hexdigest()
def lines(log):return (here/'build'/log).read_text().splitlines()
sets=[('high',[204,205,206,208,209]),('dual',list(range(212,220))),('low',list(range(220,228))),('fixed',list(range(228,236)))]
def main():
    if not __debug__:raise SystemExit('Run without -O')
    valid=regenerated=stream=demo=0;proof_rows=[];ids=[]
    for label,group in sets:
        ids.extend(group)
        rates=read(('' if label=='high' else label+'-')+'rates.json')
        summary=read(label+'.json')
        assert [v['id'] for v in rates]==group
        checks=iter(lines(label+'-verified.log'))
        streamlines=lines(('' if label=='high' else label+'-')+'stream.log')
        assert len(streamlines)==len(group)
        count=0
        for row in lines(label+'-demo.log'):
            if 'negative_tests' in row:
                assert row.endswith('negative_tests 13')
                count+=1;demo+=13
        assert count==len(group)
        for rate,log in zip(rates,streamlines):
            i=rate['id'];n=rate['cost']['bytes']
            assert int(log.split()[0])==i and log.split()[1]=='equal'
            stream+=int(log.split()[2])
            r=summary[str(i)]
            assert r['n']==240 and r['size']==n and r['V']==rate['cost']['V']
            assert r['kg_perms']==rate['cost']['kg']
            total=sum(Fraction(*x) for x in rate['terms'].values())
            assert total==Fraction(*rate['total'])<Fraction(1,1<<159)
            assert total*(1<<408)==rate['numer408']<rate['threshold408']
            assert total-Fraction(*rate['terms']['coverage'])+Fraction(*rate['exact_second_coverage'])<Fraction(1,1<<159)
            for offset in (0,37,93):
                name=str(i)+('-'+str(offset) if offset else '')
                data=(here/'build'/(name+'.raw')).read_bytes()
                assert len(data)==(80+n)*80
                h=sha(data);line=next(checks)
                assert line==f'{i} 80 verified resigned {h}'
                if i in (204,212,225):
                    ext={204:'dual',212:'low',225:'fixed'}[i]
                    assert data==(here/'build'/(name+'-'+ext+'.raw')).read_bytes()
                proof_rows.append([i,offset,h])
                valid+=80;regenerated+=1
        assert next(checks,None) is None
    compact=lines('compact.log')
    assert len(compact)==25 and all(x.endswith('negative 7') for x in compact)
    history=[x for x in lines('history.log') if 'same or adjacent' in x]
    assert len(history)==6 and all('adjacent 4 negative 8' in x for x in history)
    assert lines('rank_test.log')[-1]=='cross_checked 2144'
    for i in (225,230):
        a=(here/'build'/f'scalar-{i}.raw').read_bytes()
        b=(here/'build'/f'smoke-{i}.raw').read_bytes()
        assert a==b and (here/'build'/f'{i}.raw').read_bytes().startswith(b)
    out=dict(profiles=ids,independent_verifications=valid,independent_regenerations=regenerated,
             stream_byte_matches=stream,helper_negative=demo,compact_negative=len(compact)*7,
             history_matches=len(history)*4,history_negative=len(history)*8,
             word_decoder_cases=2144,scalar_sanitized_byte_matches=8)
    (here/'evidence.json').write_text(json.dumps(dict(**out,vectors=proof_rows),indent=2)+'\n')
    print(json.dumps(out,indent=2))
if __name__=='__main__':main()
