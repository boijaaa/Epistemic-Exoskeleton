const fs=require('node:fs'),vm=require('node:vm'),assert=require('node:assert/strict')
const html=fs.readFileSync('Epistemic-Exoskeleton-v05.html','utf8')
const nodes=Object.fromEntries([...html.matchAll(/ id="([^"]+)"/g)].map(d=>[d[1],{}]))
const buttons=[...html.matchAll(/data-q="([A-Z]{2})"/g)].map(d=>({dataset:{q:d[1]},addEventListener(k,v){this[k]=v},setAttribute(k,v){this[k]=v}}))
nodes.buttons.querySelectorAll=()=>buttons
vm.runInNewContext(html.split('<script>')[1].split('</script>')[0],{document:{getElementById:k=>nodes[k]}})
assert.equal(buttons.length,6)
const bank=JSON.parse(fs.readFileSync('source/kosen/stimuli.json','utf8')).study
for(const b of buttons){
 b.click()
 assert.equal(buttons.filter(t=>t['aria-pressed']==='true').length,1)
 assert.equal(b['aria-pressed'],'true')
 const q=b.dataset.q,n=q==='RQ'?24:0
 assert(nodes.evidence.textContent.includes(bank[q]))
 assert.equal(parseInt(nodes.nfixed.textContent),n)
 assert.equal((nodes.tiles.innerHTML.match(/class="on"/g)||[]).length,n)
}
console.log('All six example selections checked.')
