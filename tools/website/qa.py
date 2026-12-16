from playwright.sync_api import sync_playwright
from pathlib import Path
from urllib.parse import urlsplit
from urllib.request import urlopen
from html.parser import HTMLParser
import re,hashlib,sys,zipfile,shutil
here=Path(__file__).resolve().parent
root=here.parents[1]
web=root/'website'
urls=['http://127.0.0.1:4173/',(web/'index.html').as_uri(),(root/'GRAFT.html').as_uri()]
for path in web.glob('*.html'):
 s=path.read_text()
 for pre,where in re.findall(r'\b(href|src)="([^"]+)"',s):
    u=urlsplit(where)
    if u.scheme:continue
    f=web/u.path if u.path else path
    assert f.is_file(),(path,where)
    if u.fragment:assert ('id="'+u.fragment+'"') in f.read_text(),(path,where)
for f in (web/'downloads').glob('*.zip'):
 with zipfile.ZipFile(f) as z:assert z.testzip() is None
def check(page,width):
 assert page.evaluate('document.documentElement.scrollWidth')==width,(width,page.evaluate('document.documentElement.scrollWidth'))
 assert page.locator('main:visible').count()==1
 for row in page.locator('tr.pressable:visible').all():
    assert row.bounding_box()['width']<=width
def download(page,q,name):
 with page.expect_download(timeout=4000) as ev:page.locator(q).first.click()
 f=ev.value
 assert Path(f.path()).read_bytes()==(web/'downloads'/name).read_bytes(),(name,f.suggested_filename)
def test(browser,url,width):
 errors=[]
 page=browser.new_page(viewport=dict(width=width,height=920),reduced_motion='reduce',accept_downloads=True)
 page.set_default_timeout(5500)
 page.on('pageerror',lambda x:errors.append(str(x)[:130]))
 page.on('console',lambda x:errors.append(x.text[:130]) if x.type=='error' else None)
 page.on('request',lambda r:errors.append(r.url[:100]) if urlsplit(r.url).scheme in ('http','https') and urlsplit(r.url).hostname!='127.0.0.1' else None)
 page.goto(url)
 page.evaluate('document.fonts.ready')
 check(page,width)
 if width<=720:
    page.locator('.menu').click();page.locator('.nav nav a').first.click()
 for id,first in [('ethereum','ETH-Short'),('limited','24-Short'),('general','64-Short')]:
    page.locator('#'+id).click()
    check(page,width)
    assert page.locator('.params tr.pressable').count()==3
    assert page.locator('.params th[scope=row]').first.inner_text()=='GRAFT-'+first
    assert all(s.startswith('GRAFT-') for s in page.locator('.params th[scope=row]').all_inner_texts())
    if width==390:page.locator('#parameters').screenshot(path=str(here/('params-'+id+'.png')))
    row=page.locator('tr.pressable').first
    row.locator('.expand').click()
    assert page.locator('tr.extra:visible').count()==1
    check(page,width)
    if width==1200:download(page,'.extra:visible a[download]',{'ethereum':'g17','limited':'g11','general':'g41'}[id]+'.json')
    row.locator('.expand').click()
 page.locator('#general').press('ArrowRight');assert page.locator('#ethereum').get_attribute('aria-selected')=='true'
 page.locator('#routes button').last.click()
 assert page.locator('#routes button').last.get_attribute('aria-pressed')=='true'
 if width==1200:
    download(page,'#parameters a[download]','parameters.csv')
    assert page.locator('a[href*=".zip"]').count()==0
    assert page.locator('.resources a[href*="github.com/ainta/graft/tree/main/"]').count()==2
 page.locator('.actions .button').click()
 page.locator('main:visible h1',has_text='specification').wait_for()
 check(page,width)
 page.locator('main:visible .contents a').last.click()
 page.locator('main:visible a',has_text='See measurements').click()
 page.locator('main:visible h1',has_text='Benchmarks').wait_for()
 check(page,width)
 page.locator('.nav .brand').click()
 page.locator('main:visible h1',has_text='GRAFT').wait_for()
 assert not errors,errors
 page.close()
 print('Passed',url.split('/')[-1],width,flush=True)
with sync_playwright() as p:
 chrome=Path('/Applications/Google Chrome.app/Contents/MacOS/Google Chrome')
 b=p.chromium.launch(executable_path=str(chrome) if chrome.exists() else None,headless=True,args=['--disable-background-networking','--disable-sync','--disable-extensions'])
 for url in urls:
    for w in [1200,390,320,768,1024,1440] if not sys.argv[1:] else map(int,sys.argv[1:]):test(b,url,w)
 b.close()

