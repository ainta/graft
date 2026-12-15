"""Optional offline web UI checks. Install Playwright and Chromium first."""
import csv,json,io,re,os,sys
from pathlib import Path
from playwright.sync_api import sync_playwright
here=Path(__file__).resolve().parent
source=here.parent/'output/GRAFT-160.html' if len(sys.argv)<2 else Path(sys.argv[1]).resolve()
def main():
    out=here.parent/'work/site-preview';out.mkdir(exist_ok=True,parents=True)
    with sync_playwright() as p:
        browser=p.chromium.launch(headless=True,channel=os.environ.get('PLAYWRIGHT_CHANNEL') or None)
        for k,w,h in [('wide',1420,1050),('mobile',390,865),('medium',820,950),('small',340,800)]:
            errors=[]
            page=browser.new_page(viewport={'width':w,'height':h},reduced_motion="reduce",accept_downloads=True)
            page.on('pageerror',lambda e:errors.append(str(e)))
            page.on('request',lambda r:errors.append(r.url) if r.url.startswith('http') else None)
            page.goto(source.as_uri())
            assert not errors,errors
            assert page.get_by_role('heading',name='GRAFT-160').is_visible()
            assert '3,981' in page.locator('#metrics').inner_text()
            assert '0.526 s' in page.locator('#vm').inner_text()
            page.screenshot(path=out/f'{k}.png',full_page=True)
            for tab,rows in [('wallet',3),('auto',7)]:
                page.locator(f'[data-kind={tab}]').click()
                btn=page.locator('#buttons button')
                assert btn.count()==rows
                for i in range(rows):
                    item=btn.nth(i)
                    name=item.inner_text()
                    item.click()
                    assert page.locator('#legend').inner_text()=='GRAFT '+name
                    assert page.locator('#listing .chosen button').inner_text()==name
                    assert page.locator('#buttons button[aria-pressed=true]').count()==1
                    assert ('144 bits' if tab=='auto' else '140 bits') in page.locator('#caption').inner_text()
                    assert page.evaluate('document.documentElement.scrollWidth<=window.innerWidth')
                    for s in ['#native','#tx','#vm']:
                        assert page.locator(s+' th').nth(1).inner_text()==name
                        assert 'NaN' not in page.locator(s).inner_text()
            page.locator('#listing button').first.click()
            assert page.locator('#legend').inner_text()=='GRAFT Relay'
            page.locator('details').evaluate_all('(all)=>all.forEach(t=>t.open=true)')
            assert '7,635,759' in page.locator('#bounds').inner_text()
            assert page.evaluate('document.documentElement.scrollWidth<=window.innerWidth')
            body=page.locator('body').inner_text()
            assert not re.search(r'\b(NaN|undefined|Invalid Date|null|Infinity)\b',body)
            if k=='wide':
                page.screenshot(path=out/'open.png',full_page=True)
                for name in ('getdata','csv'):
                    with page.expect_download() as d:page.locator('#'+name).click()
                    data=Path(d.value.path()).read_text()
                    if name=='csv':
                        records=list(csv.DictReader(io.StringIO(data)))
                        assert len(records)==12 and records[0]['signature_bytes']=='6772'
                    else:
                        ds=json.loads(data)
                        assert len(ds['profile'])==12 and ds['profile']['68']['limit']==7635759
            print(k,'OK',page.locator('body').bounding_box(),page.evaluate(
             """Array.from(document.querySelectorAll('.scroll')).filter(x=>x.scrollWidth>x.clientWidth).map(x=>[x.id,x.scrollWidth-x.clientWidth])"""))
            assert not errors,errors
            page.close()
        browser.close()
if __name__=='__main__':main()

