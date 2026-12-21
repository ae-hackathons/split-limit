const mul=require('./demo'),assert=require('node:assert/strict')
let mismatches=0
for(let i=0;i<16;i++)for(let j=0;j<16;j++){
 const [a,b]=mul(1<<i,1<<j,2)
 assert.deepEqual(a,b)
 const [c,d]=mul(1<<i,1<<j,4)
 mismatches+=c.filter((x,k)=>x!==d[k]).length
}
console.log('256 basis pairs agree modulo two,',mismatches,'coefficients differ modulo four')
assert(mismatches>0)
const [a,b]=mul(0x8421,0x8421,4)
console.log(a,b)
assert.notDeepEqual(a,b)

const fs=require('node:fs')
const html=fs.readFileSync('index.html','utf8')
const stars=JSON.parse(html.match(/const triples=(.*)/)[1])
assert.deepEqual(stars.flat().sort((a,b)=>a-b),Array.from({length:48},(_,i)=>i))
assert.equal(stars.length,16)
const lean=fs.readFileSync('Orbit.lean','utf8').split('def stars :')[1].split(':=')[1].split(']')[0]+']'
assert.deepEqual(stars,JSON.parse(lean.replaceAll('(','[').replaceAll(')',']')))
console.log('All 16 displayed conflict groups match the Lean certificate.')
