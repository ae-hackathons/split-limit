// Build a remainder directly from tr(ABC), then apply the three row maps.
function remainder27(leaves,omit) {
  const t=new Uint8Array(4096)
  for(let i=0;i<4;i++)for(let j=0;j<4;j++)for(let k=0;k<4;k++)
    t[(4*i+j)*256+(4*j+k)*16+4*k+i]=1
  for(const [id,[a,b,c]] of Object.entries(leaves)){
    if(omit.includes(+id))continue
    for(let i=0;i<16;i++)if(a>>i&1)
      for(let j=0;j<16;j++)if(b>>j&1)
        for(let k=0;k<16;k++)t[256*i+16*j+k]^=c>>k&1
  }
  return t
}
function compare27(t,u,maps) {
  for(let d=0;d<3;d++){
    const step=[256,16,1][d],v=new Uint8Array(4096)
    for(let i=0;i<v.length;i++){
      const j=Math.floor(i/step)%16
      for(let mask=maps[d][j];mask;mask&=mask-1)
        v[i]^=t[i+step*(31-Math.clz32(mask&-mask)-j)]
    }
    t=v
  }
  return t.reduce((n,x,i)=>n+Number(x===u[i]),0)
}
function verify27(leaves,ref,rec) {
  const a=remainder27(leaves,ref),b=remainder27(leaves,rec.omit)
  return compare27(a,b,rec.forward)+compare27(b,a,rec.back)
}
if(typeof module!=='undefined') module.exports=verify27
