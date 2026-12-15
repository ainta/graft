"""Self-contained Korean cost explorer. Uses only the local integer records."""
from cacheplans import *
def model(i):
    data=record(i);cost={k:float(value(v)) for k,v in data['cost'].items()}
    terms=metrics(i)
    return dict(terms,user_cost=cost,mean_touched=None)
def build():
    data={i:model(i) for i in (225,222,230)}
    template=(here/'screen.template').read_text()
    (here/'COMPARE.html').write_text(template.replace('DATA_TOKEN',json.dumps(data,separators=(',',':'))))
if __name__=='__main__':build()
