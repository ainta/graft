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
      ["32 nodes per region on first use",c.kg/n+c.warm+touch*c.fill/n+(1-touch/n)*extra,d.top_bytes+each*touch],
      ["32 nodes per region in advance",c.prep/n+c.warm+extra,d.top_bytes+each*a]);
  }
  return {touch,history,rows};'''%(extra,shard))
change('  el("size").textContent=', '  el("local").hidden = d.id!==225;\n  el("size").textContent=')
change('Device response + public proof','Full cache · device response + public proof')
change('.cards{display:grid;grid-template-columns:repeat(3,1fr)', '.cards{display:grid;grid-template-columns:1fr 1fr 1.5fr')
change('</style>', '''[hidden]{display:none!important}.tablewrap{overflow-x:auto}#local td:nth-child(2){width:auto}#local td:not(:first-child){white-space:nowrap}#local td:first-child{overflow-wrap:normal}
tbody td:last-child,tbody td:nth-child(2){white-space:nowrap}
@media(max-width:680px){.cards{grid-template-columns:1fr}.cards div{display:flex;align-items:center;justify-content:space-between;gap:8px}.cards b{font-size:17px}td,th{font-size:12px;white-space:normal;overflow-wrap:normal}#local td,#local th{padding:9px 2px}.cards small{font-size:12px}.copy p{font-size:14px}}
@media(max-width:344px){#local td,#local th{font-size:11px}}
</style>''')
nr=[]
for i,name in ((1,"leanSPHINCS Standard"),(225,"GRAFT 225"),(220,"GRAFT 220"),(216,"GRAFT 216")):
    r=profiles[i]
    nr.append('<tr><td>%s</td><td>%s</td><td>%s</td><td>%.2f</td><td>%.1f</td></tr>'%(name,format(r['signature_bytes'],','),format(r['cache_bytes'],','),r['sign_ms'],r['verify_us']))
section='''<section id="local"><div class="label">APPLE M4 MACBOOK AIR &nbsp; / &nbsp; MEASUREMENTS</div>
<h2>Keeping 32 nodes per region</h2>
<p>For GRAFT 225, an app with 875,990 bytes of public data can complete the signature from a 5,397-byte device response. Recomputing the missing path costs 7,277 extra permutations per signature.</p>
<div class="tablewrap"><table><thead><tr><th>Profile</th><th>Signature (B)</th><th>Cache (B)</th><th>Sign (ms)</th><th>Verify (µs)</th></tr></thead>
<tbody>'''+''.join(nr)+'''</tbody></table></div>
<p class="small">These measurements stay the same as you change the message count above. We randomized the order of the profiles on a single core across 240 message and seed pairs. Signing and verification times are medians and exclude preparation and communication. The earlier table estimates the cost of keeping 32 nodes only in regions used so far.</p></section>'''
change('<section class="pair">',section+'\n<section class="pair">')
(here.parents[1]/'COMPARE.html').write_text(doc)
