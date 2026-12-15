"""Retained public bytes at each cut, and expected occupancy for uniform fresh routes."""
import json,math,csv,statistics
from choices import choice,here,up,profiles
def summarize():
    out={}
    ds=here/'runs'
    prep=ds/'provision.csv'
    records=list(csv.DictReader(prep.open())) if prep.exists() else []
    times=list(csv.DictReader((ds/'records.csv').open()))
    for profile,*_ in profiles:
        title,g,sections,s=choice(profile)
        d,b,a=[k for k,_ in sections]
        q=sections[1][1]
        h=b-5
        port=51+up(162*(s['signer_labels']+h),8)
        assert (ds/f'{profile}.part').stat().st_size==port
        shard=4+up(162*q['z'],8)+21*(1<<(b-h))
        total=s['upper']+(shard<<a)
        assert (ds/f'{profile}.proof').stat().st_size==shard+21*a
        rows=[t for t in times if int(t['id'])==profile and t['mode']=='slice']
        assert rows and all(int(t['cache'])==total for t in rows)
        extra=(q['leaf']+1)*(1<<h)-2+(1<<(b-h))-1
        result=dict(device_packet=port,public_entry=shard,top=s['upper'],total=total,
            full=s['cache'],saved=1-total/s['cache'],logical_increase=extra,mean_sign_calls_ceil=math.ceil(s['warm'])+extra,
            middle_levels_recomputed=h)
        p=[t for t in records if int(t['id'])==profile]
        if p:
            assert len({t['keccak256'] for t in p})==1 and all(int(t['stored_bytes'])==total for t in p)
            result.update(prep_samples=len(p),prep_s=statistics.median(float(t['seconds']) for t in p))
        result['optional_growth']={}
        for n in (1,10,100,500,1000,2000,5000):
            miss=(1-1/(1<<a))**n
            expected=(1<<a)*(1-miss)
            result['optional_growth'][n]=dict(entries=expected,expected_retained=s['upper']+shard*expected,
                                             next_miss=miss)
        out[profile]=result
        print(profile,'packet',port,'stored',total,'expected work',result['mean_sign_calls_ceil'],'calls')
    (ds/'retention.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Please run without Python -O.')
    summarize()

