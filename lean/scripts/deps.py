from pathlib import Path
from sys import argv
import re
packs=Path('.lake/packages')
dirs=[Path('Upstream'),Path('.'),packs/'VCVio',packs/'PolyFun',packs/'QuantumFoundations',packs/'cslib']
modules={}
def visit(x):
 if x in modules: return
 ps=[d/(x.replace('.','/')+'.lean') for d in dirs]
 p=next((p for p in ps if p.exists()),None)
 modules[x]=p
 if p:
  for y in re.findall('^(?:(?:private|public|meta|all) )*import (?:all )?([A-Za-z0-9_.]+)',p.read_text(),re.M):
   visit(y)
for x in argv[1:]:visit(x)
print(' '.join(sorted(x for x in modules if x.startswith('Mathlib.'))))
