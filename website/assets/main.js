'use strict'
const $ = (q,el=document) => el.querySelector(q)
const all = (q,el=document) => Array.from(el.querySelectorAll(q))
const icon = id => '<svg class="ico" aria-hidden="true"><use href="#'+id+'"/></svg>'
const fmt = (n,d=0) => Number(n).toLocaleString('en-US',{minimumFractionDigits:d,maximumFractionDigits:d})
const latency = n => n>=1000 ? fmt(n/1000,2)+' s' : fmt(n,2)+' ms'
const verifyTime = n => n>=1000 ? fmt(n/1000,2)+' ms' : fmt(n)+' µs'
const lifetime = n => n==32610000 ? fmt(n) : n==16777216 ? '2<sup>24</sup>' : '2<sup>64</sup>'
const cache = n => n<1024 ? fmt(n)+' B' : n<1048576 ? fmt(n/1024,1)+' KiB' : fmt(n/1048576,1)+' MiB'
const nav = $('.menu')
if(nav){
 const mobile = flag=>{nav.setAttribute('aria-expanded',flag);nav.setAttribute('aria-label',flag?'Close menu':'Open menu')}
 nav.addEventListener('click',()=>mobile(nav.getAttribute('aria-expanded')!=='true'))
 document.addEventListener('click',e=>{if(!nav.contains(e.target))mobile(false)})
 document.addEventListener('keydown',e=>{if(e.key==='Escape'&&nav.getAttribute('aria-expanded')==='true'){mobile(false);nav.focus()}})
}
function info(r){
 let pairs=[
   ['Signatures per key',lifetime(r.quota)],['Public key',r.pk+' B'],['Key generation',!r.n?'—':r.kg<.01?fmt(r.kg*1000,2)+' ms':fmt(r.kg,2)+' s'],
   ['Cache',cache(r.cache)],['Sign p95',r.n?latency(r.p95):''],['Expected sign permutations',r.estimated?fmt(r.estimated):''],['Verify permutations',fmt(r.perms,r.perms%1?1:0)],
   ['EVM execution',r.gas?fmt(r.gas)+' gas':''],['Classical targets (single / multi)',r.target?r.target+' bits':''],
   [r.H?'Tree heights':'Tree split',r.H?r.H.join(' / '):r.a!==undefined?r.a+' / '+r.b:''],['Samples',r.runs?r.runs+' × '+r.n:r.n]
 ].filter(p=>p[1])
 const ref=r.url||('specification.html#'+r.id)
 const dl=r.url||!r.n?'':'<a href="downloads/'+r.id+'.json" download>Test vector '+icon('get')+'</a>'
 return '<p>'+r.about+'</p><dl class="data-pairs">'+pairs.map(([k,v])=>'<div><dt>'+k+'</dt><dd>'+v+'</dd></div>').join('')+'</dl><div class="linkline"><a href="'+ref+'">'+(r.url?'Source':'Parameters')+' '+icon('away')+'</a>'+dl+'</div>'
}
function entry(r){
 const title=r.name
 const fields=[['Signature',fmt(r.sig)+' B'],['Public key',r.pk+' B'],['Key generation',!r.n?'—':r.kg<.01?fmt(r.kg*1000,2)+' ms':fmt(r.kg,2)+' s'],['Sign',!r.n?'—':latency(r.sign)],['Verify',!r.n?'—':verifyTime(r.verify)]]
 return '<tr class="pressable" id="row-'+r.id+'"><th scope="row">'+title+'</th>'+fields.map(([k,v])=>'<td data-label="'+k+'">'+v+'</td>').join('')+'<td><button class="expand" aria-controls="more-'+r.id+'" aria-label="Details for '+title+'" aria-expanded="false"></button></td></tr><tr class="extra" id="more-'+r.id+'" hidden><td colspan="7">'+info(r)+'</td></tr>'
}
function params(){
 const div=$('#paramRows'),wrap=$('#parameter-view'),tabs=all('.choices button')
 if(!div)return
 const table=(rows,id)=>'<table class="params" id="'+id+'" aria-label="Performance of signature parameter sets"><thead><tr><th scope="col">Parameter set</th><th scope="col">Signature</th><th scope="col">Public key</th><th scope="col">Key generation</th><th scope="col">Sign</th><th scope="col">Verify</th><th aria-label="Details"></th></tr></thead><tbody>'+rows.map(entry).join('')+'</tbody></table>'
 let mode='ethereum'
 function render(which){
   mode=which
   tabs.forEach(t=>{t.setAttribute('aria-selected',t.id===which);t.tabIndex=t.id===which?0:-1})
   wrap.setAttribute('aria-labelledby',which)
   const sets={ethereum:['g17','g20','g15'],limited:['g11','g9','g12'],general:['g41','g36','g37']}
   const main=sets[which].map(id=>window.GRAFT_DATA.find(r=>r.id===id))
   const notes={
     ethereum:'Targets of 143 bits for one user and 130 bits for up to 2<sup>40</sup> users, with 32,610,000 signatures per key.',
     limited:'Up to 2<sup>24</sup> signatures per key. GRAFT profiles for the use case described in NIST’s <a href="https://csrc.nist.gov/pubs/sp/800/230/ipd">SP 800-230 initial public draft</a>.',
     general:'Up to 2<sup>64</sup> signatures per key. GRAFT targets 128 bits in the classical model at the signing lifetime used in <a href="https://csrc.nist.gov/pubs/fips/205/final">FIPS 205</a>.'
   }
   let html='<p class="leadin">'+notes[which]+'</p>'+table(main,'sets')
   div.innerHTML=html
   for (const row of all('.pressable',div)){
     const b=$('.expand',row),details=row.nextElementSibling
     row.addEventListener('click',()=>{
       if(window.getSelection()?.type==='Range')return
       const show=details.hidden
       b.setAttribute('aria-expanded',show)
       row.classList.toggle('open-row',show)
       details.hidden=!show
     })
   }
 }
 function choose(tab,focus){
    render(tab.id)
    if(focus)tab.focus()
    try{history.replaceState(null,'','#'+tab.id)}catch{}
 }
 tabs.forEach(t=>{
    t.addEventListener('click',()=>choose(t))
    t.addEventListener('keydown',e=>{
       if(['ArrowRight','ArrowLeft','Home','End'].includes(e.key)){
          e.preventDefault()
          choose(e.key==='Home'?tabs[0]:e.key==='End'?tabs.at(-1):tabs[(tabs.indexOf(t)+(e.key==='ArrowRight'?1:tabs.length-1))%tabs.length],true)
       }
    })
 })
 const hash=()=>{if(tabs.some(t=>t.id===location.hash.slice(1)))render(location.hash.slice(1))}
 render(tabs.some(t=>t.id===location.hash.slice(1))?location.hash.slice(1):'ethereum')
 window.addEventListener('hashchange',hash)
}
function diagram(){
 const tree=$('#tree')
 if(!tree)return
 const nodes=[[240,26],[148,92],[332,92],[70,159],[240,159],[410,159],[45,227],[160,227],[320,227],[435,227]]
 const edges=[[0,1],[0,2],[1,3],[1,4],[2,4],[2,5],[3,6],[3,7],[4,7],[4,8],[5,8],[5,9]]
 const routes=[[0,1,3,6],[0,1,4,7],[0,2,4,8]]
 const buttons=all('#routes button')
 function pick(k){
   buttons.forEach((b,i)=>b.setAttribute('aria-pressed',i===k))
   let route=routes[k]
   let a='',b=''
   for(const [i,j] of edges){
     let on=route.includes(i)&&route.includes(j)
     a+='<path d="M'+nodes[i].join(' ')+' L'+nodes[j].join(' ')+'" stroke="'+(on?'#1c543c':'#c3cbbc')+'" stroke-width="'+(on?3:2)+'"/>'
     if(i===1||i===2){
        let x=(nodes[i][0]+nodes[j][0])/2, y=(nodes[i][1]+nodes[j][1])/2
        b+='<rect transform="translate('+x+' '+y+') rotate(45)" x="-6.5" y="-6.5" width="13" height="13" fill="'+(on?'#ce531e':'#f1f2e7')+'" stroke="'+(on?'#ce531e':'#a4b29e')+'" stroke-width="2"/>'
     }
   }
   nodes.forEach(([x,y],i)=>{
     let ok=route.includes(i)
     b+='<circle cx="'+x+'" cy="'+y+'" r="'+(i===0?11:8)+'" fill="'+(ok?'#1c543c':'#f1f2e7')+'" stroke="'+(ok?'#1c543c':'#98a994')+'" stroke-width="2"/>'
   })
   $('#links').innerHTML=a;$('#vertices').innerHTML=b
 }
 buttons.forEach((b,k)=>b.addEventListener('click',()=>pick(k)))
 pick(0)
}
params()
diagram()

