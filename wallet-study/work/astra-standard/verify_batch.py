from choices import here
from independent import test
import sys
for id_ in (range(228,236) if "--fixed" in sys.argv else range(220,228) if "--low" in sys.argv else range(212,220) if "--dual" in sys.argv else (204,205,206,208,209) if '--high' in sys.argv else (196,197,198,202)):
    for offset in (0,37,93):
        file=here/'build'/(str(id_)+(f'-{offset}' if offset else '')+'.raw')
        test(id_,file,offset=offset,rebuild=True)
