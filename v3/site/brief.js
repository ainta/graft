'use strict';
const $=id=>document.getElementById(id);
const set=(id,value)=>{$(id).innerHTML=value};
const groups={auto:[68,62,61,63,67,64,65],wallet:[77,72,71]};
const profiles=RECORDS.profile;
const fmt=(v,d=0)=>Number(v).toLocaleString('en-US',{minimumFractionDigits:d,maximumFractionDigits:d});
const metric=(s,value,base,unit,d=0)=>`<div class="kpi"><h3>${s}</h3>
<strong>${fmt(value,d)}<small> ${unit}</small></strong>
<div class="lines" aria-hidden="true"><i style="--w:${Math.min(100,100*value/base)}%"></i><i style="--w:100%"></i></div>
<div class="kpiFoot"><b>${fmt(100-100*value/base,1)}% ${unit==='gas'?'less':'fewer'}</b><span>vs ${fmt(base,d)} ${unit}</span></div></div>`;
const secs=t=>t<1?fmt(t*1000,1)+' ms':fmt(t,2)+' s';
const ms=x=>fmt(x,2)+' ms';
const us=x=>fmt(x,1)+' µs';
const mib=x=>x<1048576?fmt(x/1024,1)+' KiB':fmt(x/1048576,1)+' MiB';
const range=g=>secs(g.min)+' – '+secs(g.max);
const brief={
  61:'Short gives the smallest Automated signature in this set. Its graph has more work per signature than Relay’s.',
  62:'Swift has the lowest median signing time among the Automated profiles. Its three key generations varied substantially.',
  63:'Balanced stays below 3,500 bytes and signs in less than 20 ms at the median. Key generation took more than a minute in all three runs.',
  64:'Verify has the lowest permutation count in the Automated set. Its additional openings increase the signature length.',
  65:'Verify-Fast adds ten verification permutations to Verify and spends less time signing.',
  67:'Core and Relay have the same length and verification work. Core puts one graph under each one-time key. This halves the number of graphs rebuilt at signing and doubles the key-generation work.',
  68:'Relay groups two graphs under each one-time key. This halves the key-generation work relative to Core and shifts the extra computation to signing.',
  71:'Wallet-Short gives the smallest signature in the Standard set. It spends more time signing to achieve it.',
  72:'Wallet has the lowest median signing time in the Standard set. Its signature is 20 bytes shorter than Wallet-Core’s.',
  77:'Wallet-Core has the lowest verification count among the Standard profiles. It keeps only 48 KiB of tree hashes.'
};
function pair(name,fields,aria){
 return `<table class="compare" aria-label="${aria}"><thead><tr><th scope="col">Metric</th><th scope="col">${name}</th><th scope="col">leanSPHINCS</th></tr></thead><tbody>`+
 fields.map(([l,x,y])=>`<tr><th scope="row">${l}</th><td>${x}</td><td>${y}</td></tr>`).join('')+'</tbody></table>';
}
function catalog(ids,b,sel){
 let body=[b.id,...ids].map(id=>{
   const a=profiles[id];
   let name=id===b.id?'leanSPHINCS':`<button data-pick="${id}" aria-pressed="${id===sel}">${a.name}</button>`;
   return `<tr class="${id===sel?'chosen':id===b.id?'reference':''}" ${id>1?'data-row="'+id+'"':''}><th scope="row">${name}</th><td>${fmt(a.bytes)} B</td><td>${ms(a.sign_ms.p50)}</td><td>${us(a.vector.paired_us.p50)}</td><td>${fmt(a.verify_perm)}</td><td>${secs(a.generation_s.p50)}</td></tr>`;
 }).join('');
 return `<table class="catalog" aria-label="All profiles with selected quota"><thead><tr><th scope="col">Profile</th><th scope="col">Signature</th><th scope="col">Sign</th><th scope="col">Verify</th><th scope="col">Keccak-f</th><th scope="col">Key gen.</th></tr></thead><tbody>${body}</tbody></table>`;
}
let active=68;
function render(id,origin=''){
 const a=profiles[id];
 if(!a||id<=1)return;
 const kind=id>70?'wallet':'auto',b=profiles[kind==='auto'?0:1],g=groups[kind];
 active=id;
 const e=a.evm,f=b.evm,params=a.params;
 const bit=a.tiers[4][1];
 for(let btn of document.querySelectorAll('[data-kind]'))btn.setAttribute('aria-pressed',String(btn.dataset.kind===kind));
 set('buttons',g.map(n=>`<button aria-pressed="${n===id}" data-pick="${n}">${profiles[n].name}</button>`).join(''));
 set('caption',`${fmt(a.requests)} signing requests per target key · 159 bits for one user · ${bit} bits for up to 2<sup>40</sup> users`);
 set('legend','GRAFT '+a.name);
 set('metrics',metric('Signature size',a.bytes,b.bytes,'B')+metric('Verification · Keccak-f',a.verify_perm,b.verify_perm,'calls')+metric('Example frame floor',e.floor,f.floor,'gas'));
 set('summary',`<strong>${a.name}</strong> saves ${fmt(b.bytes-a.bytes)} bytes per signature. On the M4, median verification with paired hashing takes ${us(a.vector.paired_us.p50)} versus ${us(b.vector.paired_us.p50)}. Median signing takes ${ms(a.sign_ms.p50)} versus ${ms(b.sign_ms.p50)}. Both schemes have a 40-byte public key and sign 40-byte messages.`);
 set('signercopy',brief[id]+' The signing quota counts every request, including failed attempts.');
 set('native',pair(a.name,[
    ['Key generation',secs(a.generation_s.p50),secs(b.generation_s.p50)],
    ['Retained cache',mib(a.cache),mib(b.cache)],
    ['Sign · median',ms(a.sign_ms.p50),ms(b.sign_ms.p50)],
    ['Verify · paired median',us(a.vector.paired_us.p50),us(b.vector.paired_us.p50)],
    ['Mean signing permutations',fmt(a.sign_mean_perm),fmt(b.sign_mean_perm)],
    ['Key generation permutations',fmt(a.keygen),fmt(b.keygen)]
 ],'Apple M4 implementation measurements'));
 set('tail',`<div class="scroll">${pair(a.name,[
   ['Sign · p95',ms(a.sign_ms.p95),ms(b.sign_ms.p95)],
   ['Verify · scalar median',us(a.vector.scalar_us.p50),us(b.vector.scalar_us.p50)],
   ['Verify · paired p95',us(a.vector.paired_us.p95),us(b.vector.paired_us.p95)],
   ['Setup · fastest',secs(a.generation_s.min),secs(b.generation_s.min)],
   ['Setup · slowest',secs(a.generation_s.max),secs(b.generation_s.max)],
   ['Cache bytes',fmt(a.cache),fmt(b.cache)],
   ['Expected sign permutations, rounded up',fmt(a.ideal),fmt(b.ideal)]
 ],'Implementation variation and expected work')}</div>`);
 set('listing',catalog(g,b,id));
 set('tiers','<div class="tiers">'+a.tiers.map(([n,v])=>`<div><b>${v}</b><small>${n?'≤ 2<sup>'+n+'</sup>':'One key'}</small></div>`).join('')+'</div>');
 set('securitytext',`The Lean 4 statements for ${a.name} and ${b.name} use the same five user caps, the same counting rules and a limit of ${fmt(a.requests)} requests for the key being targeted.`);
 set('params',`GP5 / ${a.name} · profile tag ${id}
${params.bits}-bit labels · ${fmt(a.bytes)} signature bytes
Upper height ${params.a} · lower height ${params.h-params.a} · ${fmt(2**params.h)} graphs
${params.r} layers · owner height ${params.L} · ${2**params.u} initial owners
Digit caps [${params.c.join(', ')}] · sum ${params.e}
Guard depths [${params.pos.join(', ')}] · filter parameter ${fmt(a.grind)}
WOTS · ${params.z-params.long} × radix ${params.base}, ${params.long} × radix ${params.base+1} · sum ${params.T}
${fmt(a.fixed)} fixed signing permutations, plus two searches`);
 set('bounds',`The formal signing bound for ${a.name} allows ${fmt(a.limit)} permutations with failure probability at most 2<sup>−160</sup>. It covers all possible search inputs at once. The <a href="https://github.com/ethereum/lean-sphincs/blob/${RECORDS.comparison}/formal/Statements/Costs.lean">leanSPHINCS cost statement</a> allows ${fmt(b.limit)} with failure probability at most (q + 1) × 2<sup>−160</sup>. Both are rare-event bounds. The performance table shows observed latencies.`);
 set('txcopy',`Here the smaller signature removes <strong>${fmt(f.floor-e.floor)} gas</strong> from the example floor. The full serialized transaction shrinks by ${fmt(100-100*e.wire_bytes/f.wire_bytes,1)}%. The savings depend on the frame contents and whether the floor sets the price.`);
 set('tx',pair(a.name,[
   ['Transaction bytes',fmt(e.wire_bytes),fmt(f.wire_bytes)],
   ['RLP frame bytes',fmt(e.content_bytes),fmt(f.content_bytes)],
   ['Example floor · gas',fmt(e.floor),fmt(f.floor)],
   ['Verifier contract · median gas',fmt(e.pure_exec.median,e.pure_exec.median%1?1:0),fmt(f.pure_exec.median,f.pure_exec.median%1?1:0)],
   ['Native illustration · gas',fmt(e.illustrative_native,e.illustrative_native%1?1:0),fmt(f.illustrative_native,1)]
 ],'Local frame simulation'));
 const many=!!a.many;
 const x=many?a.many:a.vm[16],y=many?b.many:b.vm[16];
 set('vmcopy',`With <strong>${many?'16 distinct keys':'one key and 16 distinct messages'}</strong>, the ${a.name} guest produced a proof in ${fmt(x.prove_s,3)} s. The leanSPHINCS-160 guest took ${fmt(y.prove_s,3)} s. Both ran with ten CPU threads. The timing applies to these guests and this batch size.`);
 set('vm',pair(a.name,[
   ['Proving time',fmt(x.prove_s,3)+' s',fmt(y.prove_s,3)+' s'],
   ['Aggregate proof',fmt(x.proof)+' B',fmt(y.proof)+' B'],
   ['Proof verification',ms(x.verify_s*1000),ms(y.verify_s*1000)],
   ['VM cycles',fmt(x.cycles),fmt(y.cycles)],
   ['Keccak rows',fmt(x.keccak),fmt(y.keccak)],
   ['Peak RSS · largest run',fmt(Math.max(...x.peak_all)/2**30,2)+' GiB',fmt(Math.max(...y.peak_all)/2**30,2)+' GiB']
 ],'Proof comparison'));
 const series=Object.keys(a.vm).map(k=>[k+' signature'+(k==1?'':'s'),ms(1000*a.vm[k].prove_s),ms(1000*b.vm[k].prove_s)]);
 set('batches','<p>Proving time with one public key and different frame digests for each signature.</p><div class="scroll">'+pair(a.name,series,'Single-key batch-size sweep')+'</div>');
 if(origin){
   const target=$(origin).querySelector('button[aria-pressed=true]');
   if(target) target.focus({preventScroll:true});
   if(origin==='listing'&&!matchMedia('(prefers-reduced-motion: reduce)').matches)$('profile').scrollIntoView({block:'start'});
 }
}
document.addEventListener('click',event=>{
 const b=event.target.closest('[data-kind],[data-pick],[data-row]');
 if(!b)return;
 const kind=b.dataset.kind;
 if(kind){
   if(!groups[kind].includes(active))render(groups[kind][0]);
 }else render(Number(b.dataset.pick||b.dataset.row),b.closest('#listing')?'listing':'buttons');
});
function save(ext,text,type){
 let u=URL.createObjectURL(new Blob([text],{type}));
 const a=document.createElement('a');
 a.href=u;a.download='graft-160-comparison.'+ext;document.body.appendChild(a);a.click();a.remove();
 setTimeout(()=>URL.revokeObjectURL(u),1000);
}
$('getdata').onclick=()=>save('json',JSON.stringify(RECORDS,null,2),'application/json');
$('csv').onclick=()=>{
 let rows=[['profile_id','profile','requests','signature_bytes','verify_permutations','sign_p50_ms','verify_paired_p50_us','verify_scalar_p50_us','keygen_p50_s','cache_bytes','frame_bytes','tx_bytes','example_floor_gas','evm_median_exec_gas','one_key_aggregate16_s','distinct_keys_aggregate16_s']];
 for(let a of Object.values(profiles))rows.push([a.id,a.name,a.requests,a.bytes,a.verify_perm,a.sign_ms.p50,a.vector.paired_us.p50,a.vector.scalar_us.p50,a.generation_s.p50,a.cache,a.evm.content_bytes,a.evm.wire_bytes,a.evm.floor,a.evm.pure_exec.median,a.vm[16].prove_s,a.many?a.many.prove_s:'']);
 save('csv',rows.map(r=>r.join(',')).join('\r\n')+'\r\n','text/csv');
};
render(active);

