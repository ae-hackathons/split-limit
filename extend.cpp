#include <cstdlib>
// Little-endian host. Each byte is a column. Eliminate all columns in parallel.
#include <cstdio>
#include <cstdint>
#include <vector>
#include <algorithm>
using namespace std;
using U=uint64_t;
U read64(){U v;if(fread(&v,8,1,stdin)!=1)abort();return v;}
inline U drop1(U a){
 const U ones=0x0101010101010101ULL;
 int i=__builtin_ctzll(a);
 U pivot=(a>>(i&56))&255;
 return a^(((a>>(i&7))&ones)*pivot);
}
bool low(U v){
 for(int i=0;i<3;i++){if(!v)return true;v=drop1(v);}
 return !v;
}
inline bool together(U v,U w){
 const U ones=0x0101010101010101ULL;
 for(int k=0;k<3;k++){
 if(!v){if(w)w=drop1(w);continue;}
 int i=__builtin_ctzll(v);U p=(v>>(i&56))&255;
 v^=(((v>>(i&7))&ones)*p);w^=(((w>>(i&7))&ones)*p);
 }
 return !(v|w);
}
struct Info{U vs[16];};
int main(int argc,char**argv){
 if(argc!=9)abort(); U z=read64();int n=read64();U hits=0,surv=0;
 vector<U> dirs;for(int j=1;j<argc;j++)dirs.push_back(strtoull(argv[j],nullptr,16));
 for(int i=0;i<n;i++){
 vector<Info> G[3];
 for(auto&g:G){g.resize(read64());for(auto &row:g){
 auto &v=row.vs;v[0]=0;for(int j=1;j<=8;j*=2){U k=read64();for(int l=0;l<j;l++)v[j+l]=v[l]^k;}
 }}
 for(auto &a:G[0])for(auto&b:G[1])for(auto&c:G[2]){
 for(int x=1;x<15;x++)for(int y=1;y<15;y++)for(int w=1;w<15;w++){
 int p=__builtin_popcount(x),q=__builtin_popcount(y),r=__builtin_popcount(w);
 if(p+q+r<5||p+q-r>3||p+r-q>3||q+r-p>3)continue;
 U v=z^a.vs[x]^b.vs[y]^c.vs[w];
 if(!low(v))continue;
 hits++;
 bool ok=true;
 for(U extra:dirs){
 bool possible=false;
 for(U xx:a.vs)for(U yy:b.vs)for(U t:c.vs)if(together(v,extra^xx^yy^t)){possible=true;goto found;}
 found: if(!possible){ok=false;break;}
 }
 if(ok)surv++;
 }
 }
 }
 printf("%llu hits %llu survived\n",hits,surv);
}
