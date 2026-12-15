"""Recompute integer certificates for all reported profiles, checking stored JSON."""
from proofcheck import *
def main():
    if not __debug__:raise SystemExit('No -O')
    for series,name in ((IDS,'rates'),(DUAL,'dual-rates'),(LOW,'low-rates'),(DIRECT,'fixed-rates')):
        recorded=json.loads((here/f'{name}.json').read_text())
        for row,idx in zip(recorded,series):
            fresh=json.loads(json.dumps(audit(idx),default=encode))
            for key in fresh:
                if key in ('rate_bits','rate_fraction'):
                    assert abs(row[key]-fresh[key])<1e-10
                    continue
                assert row[key]==fresh[key],(idx,key)
            print(idx,'all rational fields match',flush=True)
        assert len(recorded)==len(series)
if __name__=='__main__':main()
