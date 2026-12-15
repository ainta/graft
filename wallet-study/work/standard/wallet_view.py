"""Combine the independent cache model with the 32-node application measurements."""
from pathlib import Path
import csv,json
here=Path(__file__).resolve().parent
study=here.parent/'astra-standard'
doc=(study/'COMPARE.html').read_text()
measured=json.loads((here/'interleave/summary.json').read_text())
rows=list(csv.DictReader((here/'interleave/timings.csv').open()))
def width_cost(width):
    return {(r['seed'],r['message']): int(r['permutations']) for r in rows
            if int(r['id'])==225 and int(r['slice_width'])==width}
whole=width_cost(0)
parts=width_cost(32)
assert parts.keys()==whole.keys() and len(parts)==240
extra,={parts[x]-whole[x] for x in parts}
profiles={r['id']:r for r in measured if r['width']==32 or r['id']==1}
stored=profiles[225]['cache_bytes']
top=21462
shard=(stored-top)//512
assert stored==top+shard*512 and extra==7277 and shard==1669
def change(needle,val):
    global doc
    assert doc.count(needle)==1,needle
    doc=doc.replace(needle,val)
change('  return {touch,history,rows};','''  if(d.id===225){
    const extra=%d, each=%d;
    rows.splice(3,0,
      ["사용한 구간마다 32개 노드",c.kg/n+c.warm+touch*c.fill/n+(1-touch/n)*extra,d.top_bytes+each*touch],
      ["모든 구간에 32개 노드",c.prep/n+c.warm+extra,d.top_bytes+each*a]);
  }
  return {touch,history,rows};'''%(extra,shard))
change('  el("size").textContent=', '  el("local").hidden = d.id!==225;\n  el("size").textContent=')
change('기기 응답 + 보조 증명','전체 캐시의 기기 응답 + 보조 증명')
change('상단만 보관','상단 트리만 보관')
change('사용한 블록만 보관','사용한 구간 전체 보관')
change('공개 잎 전체 압축','잎만 압축해 보관')
change('준비 비용을 회수하는 시점','전체 캐시의 준비 비용 회수')
change('같은 시드에서 얻는 경로가 메시지마다','각 메시지의 경로가')
change('.cards{display:grid;grid-template-columns:repeat(3,1fr)', '.cards{display:grid;grid-template-columns:1fr 1fr 1.5fr')
change('</style>', '''[hidden]{display:none!important}.tablewrap{overflow-x:auto}#local td:nth-child(2){width:auto}#local td:not(:first-child){white-space:nowrap}#local td:first-child{overflow-wrap:normal}
tbody td:last-child,tbody td:nth-child(2){white-space:nowrap}
@media(max-width:680px){.cards{grid-template-columns:1fr}.cards div{display:flex;align-items:center;justify-content:space-between;gap:8px}.cards b{font-size:17px}td,th{font-size:12px;white-space:normal;overflow-wrap:anywhere}#local td,#local th{padding:9px 2px}.cards small{font-size:12px}.copy p{font-size:14px}}
@media(max-width:344px){#local td,#local th{font-size:11px}}
</style>''')
nr=[]
for i,name in ((1,"leanSPHINCS Standard"),(225,"GRAFT 225"),(220,"GRAFT 220"),(216,"GRAFT 216")):
    r=profiles[i]
    nr.append('<tr><td>%s</td><td>%s</td><td>%s</td><td>%.2f</td><td>%.1f</td></tr>'%(name,format(r['signature_bytes'],','),format(r['cache_bytes'],','),r['sign_ms'],r['verify_us']))
section='''<section id="local"><div class="label">APPLE M4 &nbsp; / &nbsp; 실측</div>
<h2>구간마다 32개 노드를 미리 저장하면</h2>
<p>GRAFT 225는 앱이 공개 데이터 875,990바이트를 보관하면 기기에서 5,397바이트를 받아 서명을 완성합니다. 남은 경로를 다시 계산하는 데 한 건당 7,277회 순열을 더 씁니다.</p>
<div class="tablewrap"><table><thead><tr><th>후보</th><th>서명 B</th><th>캐시 B</th><th>서명 ms</th><th>검증 µs</th></tr></thead>
<tbody>'''+''.join(nr)+'''</tbody></table></div>
<p class="small">이 표는 위의 예상 서명 횟수와 무관한 실측치입니다. 같은 한 코어에서 240개 메시지·시드 조합에 대해 실행 순서를 섞었습니다. 서명과 검증은 중앙값이며 준비와 통신 시간은 제외했습니다. 사용한 구간에만 32개를 저장하는 경우는 위 표에서 계산한 기댓값입니다.</p></section>'''
change('<section class="pair">',section+'\n<section class="pair">')
(here/'COMPARE.html').write_text(doc)
