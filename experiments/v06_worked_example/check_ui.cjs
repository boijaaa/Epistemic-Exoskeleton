const fs=require('node:fs'),vm=require('node:vm'),assert=require('node:assert/strict');
const html=fs.readFileSync('Epistemic-Exoskeleton-v06.html','utf8');
class Item{constructor(v){this.value=v;this.dataset={}}
  get valueAsNumber(){return Number(this.value)}
  addEventListener(t,fn){this[t]=fn}
  setAttribute(k,v){this[k]=v}
  querySelectorAll(){return this.buttons}
}
const el=Object.fromEntries([...html.matchAll(/ id="([^"]+)"/g)].map(m=>[m[1],new Item()]));
el.a.value=86;el.b.value=15;
for(const [id,key] of [['ops','op'],['samples','p']]){
 el[id].buttons=[...html.matchAll(new RegExp('data-'+key+'="([^"]+)"','g'))].map(m=>{let i=new Item();i.dataset[key]=m[1];return i})
}
const ctx={document:{getElementById:id=>el[id]}};
vm.runInNewContext(html.split('<script>')[1].split('</script>')[0],ctx);
for (const t of el.samples.buttons){
 t.click();let [op,a,b]=t.dataset.p.split(',');
 assert.equal(+el.ans.textContent,(op==='add'?+a+ +b:+a- +b)&255)
 if(a!=='1')assert.equal(el.fixed.textContent.split(' / ')[0],el.fixed.textContent.split(' / ')[1]);
}
el.a.value=256;el.a.input();assert.equal(el.ans.textContent,'—');
const reference={add:550932039,sub:550932039,neg:45169}
for (const t of el.ops.buttons){
 let op=t.dataset.op;t.click();let count=0;
 for(let i=0;i<(op==='neg'?256:65536);i++){
  el.a.value=op==='neg'?0:(i&255);el.b.value=op==='neg'?i:(i>>8);el.b.input();
  let expected=(op==='add'?el.a.value+el.b.value:el.a.value-el.b.value)&255
  assert.equal(+el.ans.textContent,expected)
  count+=Number(el.fixed.textContent.split(' / ')[0].replace(/,/g,''))
 }
 assert.equal(count,reference[op]);
 console.log('ok',op,count)
}
