"""Build a portable, file://-compatible single-page shell with all data embedded."""
from pathlib import Path
from base64 import b64encode
import json,re,zipfile,mimetypes,hashlib
base=Path(__file__).resolve().parents[2]
web=base/'website'
def uri(path):
    f=web/path
    t=mimetypes.guess_type(str(f))[0] or 'application/octet-stream'
    return 'data:'+t+';base64,'+b64encode(f.read_bytes()).decode()
def read(path):return (web/path).read_text()
def body(part):
 text=read(part+'.html')
 segment=text[text.index('<main '):text.index('</main>')+7]
 return segment.replace('id="main"',f'id="{part}" hidden')
s=read('index.html')
css=read('assets/main.css')
css=re.sub(r'url\(([^)]+\.woff2)\)',lambda x:'url('+uri('assets/'+x.group(1))+')',css)
s=s.replace('<link rel="stylesheet" href="assets/main.css">','<style>'+css+'</style>')
s=s.replace('<footer>',body('specification')+body('benchmarks')+'<footer>')
for path in ['assets/citrus.png','assets/sprig.svg']:s=s.replace('"'+path+'"','"'+uri(path)+'"')
s=re.sub(r'href="(specification|benchmarks).html(?:#([a-z0-9-]+))?"',lambda x:'href="#'+(x.group(2) or x.group(1))+'"',s)
s=re.sub(r'<script defer src="assets/.*?"></script>','',s)
files={f.name:uri('downloads/'+f.name) for f in sorted((web/'downloads').iterdir()) if f.is_file() and f.suffix.lower() != '.zip' and not f.name.startswith('.')}
script=read("assets/data.js")+"\n"+read('assets/main.js').replace('specification.html#','#')+"\nconst embedded="+json.dumps(files)+'\n'+'''
function activatePage(){
 const id=location.hash.slice(1)||'top'
 const element=document.getElementById(id)
 const chosen=element?.closest('main')||document.getElementById('main')
 for (const tag of document.querySelectorAll('main')) tag.hidden=tag!==chosen
 document.title=chosen.querySelector('h1').textContent+(chosen.id==='main'?' — Stateless hash-based signatures':' · GRAFT')
 if(['specification','benchmarks','top'].includes(id))window.scrollTo({top:0,behavior:'instant'})
 else if(element)element.scrollIntoView({behavior:'instant',block:'start'})
}
function offlineFiles(){
 for (const tag of document.querySelectorAll('a[href^="downloads/"]')){
    const file=tag.getAttribute('href').slice(10)
    if(embedded[file]){tag.href=embedded[file];tag.download=file}
 }
}
offlineFiles()
new MutationObserver(offlineFiles).observe(document.getElementById('paramRows')||document.body,{childList:true,subtree:true})
window.addEventListener('hashchange',activatePage)
activatePage()
'''
(web/'assets/offline.js').write_text('const embedded='+json.dumps(files)+'\nfunction offlineFiles()'+script.split('function offlineFiles()')[1].split('window.addEventListener(\'hashchange\',activatePage)')[0])
s=s.replace('<script defer src="assets/local.js"></script>','')
s=s.replace('</body>', '<script>'+script.replace('</script','<\\/script')+'</script></body>')
# Ensure that font license terms travel with the self-contained copy.
s=s.replace('</body>','\n<!--\n'+ '\n'.join(f.read_text().replace('--','- -') for f in (web/'assets').glob('*LICENSE*'))+'\n-->\n</body>')
(base/'GRAFT.html').write_text(s)
with zipfile.ZipFile(base/'GRAFT-website.zip','w',zipfile.ZIP_DEFLATED) as z:
 for f in sorted(web.rglob('*')):
    if f.is_file() and not f.name.startswith('.'):z.write(f,'website/'+f.relative_to(web).as_posix())
for f in [base/'GRAFT.html',base/'GRAFT-website.zip']:print(f.name,len(f.read_bytes()),hashlib.sha256(f.read_bytes()).hexdigest()[:16])

