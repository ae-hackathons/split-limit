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
