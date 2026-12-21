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
const planes=JSON.parse(html.match(/const planeData=(.*)/)[1])
const results=fs.readFileSync('planes-results.txt','utf8').trim().split('\n').slice(1)
assert.deepEqual(planes,results.map(line=>[0,1,2,4,5,7].map(i=>Number(line.split(' ')[i]))))
assert.equal(planes.length,7)
assert.equal(planes.reduce((s,row)=>s+row[3],0),6693622)
assert(planes.every(row=>row[5]===0))
console.log('All seven plane counts match the extension test.')
const steps=JSON.parse(html.match(/const stages=(.*)/)[1])
const counts=fs.readFileSync('exclude16.txt','utf8')
const rows=[...counts.matchAll(/^(\d+) extras: (\d+) bases/gm)]
assert.deepEqual(steps.map(s=>s[1]),[rows.reduce((a,b)=>a+Number(b[2]),0),rows.filter(b=>Number(b[1])>=8).reduce((a,b)=>a+Number(b[2]),0),Number(counts.match(/(\d+) bases pass/)[1])])
console.log('All three elimination stages match the 16-product verifier.')
