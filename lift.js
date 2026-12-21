// Recompute the identity and both necessary extension ranks over F2.
function liftTest(core, record) {
  const bit=(x,i)=>(x>>i)&1
  function outer(a,b) {
    let x=0n
    for(let i=0;i<8;i++) if(bit(a,i)) x|=BigInt(b)<<BigInt(8*i)
    return x
  }
  function rank(rows) {
    const pivots=new Map()
    for(let x of rows) while(x){
      const low=x&-x
      if(!pivots.has(low)){pivots.set(low,x);break}
      x^=pivots.get(low)
    }
    return pivots.size
  }
  const products=[...record.terms,[record.t,2,11]]
  let match=0
  for(let i=0;i<8;i++)for(let j=0;j<8;j++)for(let k=0;k<8;k++){
    let u=0
    for(const [a,b,c] of products)u^=bit(a,i)&bit(b,j)&bit(c,k)
    if(u===(core.entries[i*64+j*8+k]&1))match++
  }
  const ranks=[[2,96,11],[1,161,2]].map(([j,d,q])=>{
    const cols=record.terms.map(p=>outer(p[0],p[j]))
    for(let i=0;i<8;i++)cols.push(outer(d,1<<i))
    return [rank(cols),rank([...cols,outer(record.t,q)])]
  })
  return {match,ranks}
}
if(typeof module!=='undefined')module.exports=liftTest
