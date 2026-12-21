// C++17. Input is 512 integers in tensor order, last index fastest.
// Tests a necessary condition, retaining all inconclusive restrictions.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
using namespace std;
using Row = array<int,8>;
using Bits = bitset<256>;
using Word = uint64_t;
using Table = array<Word,1024>;
Table remove_one[256][2];
int ranks[256], points[16], excess[16], visited[121], kept[121];
long long profiles;
int parity(int x) { return __builtin_parity(x); }

int binary_rank(Row rows) {
    int pivot[256] = {}, dim = 0;
    for (int v : rows) {
        while (v) {
            int j = v & -v;
            if (!pivot[j]) { pivot[j] = v; ++dim; break; }
            v ^= pivot[j];
        }
    }
    return dim;
}

Row mats[256];
void init() {
    Row tensor[8] = {};
    for (auto &slice : tensor) for (int &row : slice)
        for (int k=0; k<8; ++k) {
            int a;
            if (!(cin >> a)) throw "missing entry";
            row |= (a & 1) << k;
        }
    for (int x=1; x<256; ++x) {
        Row M = {};
        for (int i=0; i<8; ++i) if (x >> i & 1)
            for (int j=0; j<8; ++j) M[j] ^= tensor[i][j];
        mats[x]=M; ranks[x] = binary_rank(M);
        assert(ranks[x] > 0); // the first factors must span
        for (int b=0; b<256; ++b) for (int c=0; c<256; ++c) {
            Row N = M;
            for (int j=0; j<8; ++j) if (b >> j & 1) N[j] ^= c;
            int d = binary_rank(N) + 1 - ranks[x];
            assert(0<=d && d<=2);
            int id = 256*b+c;
            for (int t=d; t<=1; ++t)
                remove_one[x][t][id/64] |= Word(1) << (id%64);
        }
    }
}

// For a projected first factor a, the SAME pair b,c must work
// at each of its eight active points. Ignore excess >= 2.
bool removable(int a) {
    const Table *tests[8];
    int n=0;
    for (int t=0; t<2; ++t)
        for (int i=1; i<16; ++i)
            if (excess[i]==t && parity(i&a))
                tests[n++]=&remove_one[points[i]][t];
    if (!n) return true;
    for (int j=0; j<1024; ++j) {
        Word z=(*tests[0])[j];
        for (int k=1; z && k<n; ++k) z &= (*tests[k])[j];
        if (z) return true;
    }
    return false;
}

// Check a subset of the terms jointly. Omit large domains (relaxation).
constexpr int cap=8192;
struct Group {
    int a, n, ids[cap];
};
Group groups[15];
int ng, selected[12], forms[12], steps;
bool compatible(int a,int u,int b,int v) {
    for(int i=1;i<16;i++) if (!excess[i] && parity(a&i) && parity(b&i)) {
        auto &t=remove_one[points[i]][0];
        int p=(u&65280)|(v&255), q=(v&65280)|(u&255);
        if (((t[p/64]>>(p%64))&1) || ((t[q/64]>>(q%64))&1)) return false;
    }
    return true;
}
using Packed = uint64_t;
Packed pc[256], blocks[12], current[16];
int lefts[16];
Packed outer(int u) {
    Packed y=0;
    for (int j=0;j<8;j++) if((u>>(8+j))&1) y|=Packed(u&255)<<(8*j);
    return y;
}
int rk(Packed p) {
    int r=0;
    while(p){
        int i=__builtin_ctzll(p);
        Packed row=(p>>(i&56))&255;
        p^=((p>>(i&7))&0x0101010101010101ull)*row;
        ++r;
    }
    return r;
}
bool extendible(){
    Packed span[4096]={};
    for(int j=0;j<12;j++){
        if(!blocks[j])return true;
        int t=1<<j;
        for(int k=0;k<t;k++)span[t+k]=span[k]^blocks[j];
    }
    int count=0;
    for(int x=1;x<256;x++){
        bool minimal=true;
        for(int y:points)if((x^y)<x)minimal=false;
        if(!minimal)continue;
        for(auto b:span){
            Packed z=pc[x]^b;
            if(!z)continue;
            int i=__builtin_ctzll(z);
            Packed p=(z>>(i&56))&255;
            if(z==((z>>(i&7))&0x0101010101010101ull)*p){count++;break;}
        }
    }
    return count>=4;
}
bool joint(int k,int n){
    if(k==ng)return n<12 || extendible();
    if(++steps>12000)return true;
    auto &g=groups[k];
    // When only one slot is left in an active slice it determines the product.
    Packed forced=0; bool must=false;
    for(int j=1;j<16;j++) if(lefts[j]==1 && parity(j&g.a)){
        forced=current[j]; must=true; break;
    }
    for(int i=0;i<g.n;i++){
        int u=g.ids[i];bool ok=true;
        if(must && outer(u)!=forced)continue;
        if(n && forms[n-1]==g.a && selected[n-1]>u)continue;
        for(int j=0;j<n;j++)if(!compatible(g.a,u,forms[j],selected[j])){ok=false;break;}
        if(!ok)continue;
        auto m=outer(u);
        for(int j=1;j<16;j++)if(parity(j&g.a)&&rk(current[j]^m)>=lefts[j]){ok=false;break;}
        if(!ok)continue;
        forms[n]=g.a;selected[n]=u;blocks[n]=m;
        for(int j=1;j<16;j++)if(parity(j&g.a)){current[j]^=m;--lefts[j];}
        if(joint(k+1,n+1))return true;
        for(int j=1;j<16;j++)if(parity(j&g.a)){current[j]^=m;++lefts[j];}
    }
    return false;
}
bool coexist(int *v){
    ng=0;
    for(int a=1;a<16;a++)if(v[a]){
        auto &g=groups[ng];g.a=a;g.n=0;
        const Table *tests[8];
        int n=0;
        for(int t=0;t<2;t++)for(int i=1;i<16;i++)
            if(excess[i]==t&&parity(i&a))tests[n++]=&remove_one[points[i]][t];
        if(!n)continue;
        for(int j=0;j<1024 && g.n<cap;j++){
            Word z=(*tests[0])[j];
            for(int k=1;z&&k<n;k++)z &= (*tests[k])[j];
            while(z&&g.n<cap){g.ids[g.n++]=64*j+__builtin_ctzll(z);z&=z-1;}
        }
        if(!g.n)return false;
        if(g.n==cap)continue;
        ++ng;
        for(int i=1;i<-v[a]/8;i++){groups[ng]=g;ng++;}
    }
    sort(groups,groups+ng,[](auto &a,auto &b){return a.n==b.n ? a.a<b.a : a.n<b.n;});
    for(int i=1;i<16;i++){
        current[i]=pc[points[i]];
        lefts[i]=ranks[points[i]]+excess[i];
    }
    steps=0;
    return joint(0,0);
}

// Walsh transform of the weights. Nonconstant coefficients are -8m_a.
bool inspect() {
    int v[16]={};
    for (int i=1; i<16; ++i) v[i]=ranks[points[i]]+excess[i];
    for (int s=1; s<16; s*=2)
        for (int i=0; i<16; ++i) if (!(i&s)) {
            int a=v[i], b=v[i+s];
            v[i]=a+b; v[i+s]=a-b;
        }
    assert(v[0]==96);
    for (int a=1; a<16; ++a) if (v[a]>0 || v[a]%8) return false;
    ++profiles;
    int first=0, best=-1;
    for (int a=1; a<16; ++a) if (v[a]) {
        int score=0;
        for (int i=1; i<16; ++i) if (!excess[i]) score+=parity(a&i);
        if (score>best) { first=a; best=score; }
    }
    if (!removable(first)) return false;
    for (int a=1; a<16; ++a) if (v[a] && a!=first && !removable(a)) return false;
    return coexist(v);
}

bool distribute(int start, int slack, int target) {
    if (!slack) return inspect();
    for (int i=start; i<16; ++i) {
        if (slack==2 && i!=target) continue;
        excess[i]+=2;
        bool hit=distribute(i,slack-2,target^i);
        excess[i]-=2;
        if (hit) return true;
    }
    return false;
}

bool retain(int sum) {
    if (sum<84) return true; // deliberate relaxation
    if (sum>96) return false;
    for (int p=0; p<16; ++p) {
        int slack=96-sum;
        for (int i=1; i<16; ++i) {
            excess[i]=(ranks[points[i]]+parity(i&p))%2;
            slack-=excess[i];
        }
        if (slack<0 || slack%2) continue;
        // For each coordinate, sum of weights over its eight points
        // must be a multiple of four. The last increment is forced.
        int target=0;
        for(int a=1;a<16;a*=2) {
            int u=0;
            for(int i=1;i<16;i++) if(i&a) u+=ranks[points[i]]+excess[i];
            if (u&2) target|=a;
        }
        if (distribute(1,slack,target)) return true;
    }
    return false;
}

// Increasing triples indexed by their colexicographic rank.
Bits fourth[2800000];
Bits &extensions(int a,int b,int c) {
    assert(0<a && a<b && b<c);
    return fourth[a + b*(b-1)/2 + c*(c-1)*(c-2)/6];
}

void record() {

    Bits space;
    for (int x=1; x<256; ++x) {
        bool ok=true;
        for (int i=1; i<16; i*=2) if (parity(points[i]&x)) ok=false;
        if (ok) space.set(x);
    }
    assert(space.count()==15);
    int t[15], n=0;
    for (int x=1; x<256; ++x) if (space[x]) t[n++]=x;
    for (int i=0; i<15; ++i) for (int j=i+1; j<15; ++j)
        for (int k=j+1; k<15; ++k) {
            int a=t[i], b=t[j], c=t[k];
            if ((a^b)==c) continue;
            Bits outside=space;
            for (int x : {a,b,c,a^b,a^c,b^c,a^b^c}) outside.reset(x);
            extensions(a,b,c) |= outside;
        }
}

int basis[8];
long long histogram[257], passed=0;
void bases(int n, Bits options, Bits span) {
    if (n==8) {
        Bits extra;
        extra.set(); extra.reset(0);
        for (int i=0; i<8; ++i) {
            extra.reset(basis[i]);
            for (int j=0; j<i; ++j) for (int k=0; k<j; ++k) {
                const Bits &e=extensions(basis[k],basis[j],basis[i]);
                // Only use the test when the fourth factor is independent.
                Bits allowed=e;
                for (int a:{0,basis[k]}) for(int b:{0,basis[j]})
                    for(int c:{0,basis[i]}) allowed.set(a^b^c);
                extra &= allowed;
            }
        }
        ++histogram[extra.count()];
        if (extra.count()<8) return;
        for(int b:basis) extra.set(b);
        for(int x=1;x<256;++x){
            int active=0;
            for(int a=1;a<256;++a) if(extra[a]) active+=parity(x&a);
            if(active<ranks[x])return;
        }
        ++passed;
        return;
    }
    for (int x=n?basis[n-1]+1:1; x<256; ++x) if (options[x]) {
        options.reset(x);
        if (options.count()<7-n) break;
        basis[n]=x;
        Bits next=options;
        for (int j=0; j<n; ++j) for (int k=0; k<j; ++k)
            next &= extensions(basis[k],basis[j],x);
        if (next.count()<7-n) continue;
        Bits enlarged=span;
        for (int y=0; y<256; ++y) if (span[y]) enlarged.set(x^y);
        bases(n+1,next & ~enlarged,enlarged);
    }
}

int main() {
    init();
    for(int x=0;x<256;x++)for(int j=0;j<8;j++)pc[x]|=Packed(mats[x][j])<<(8*j);
    // Each orbit is preceded by its size, then its representative and
    // all other four-spaces as sorted greedy bases.
    int size;
    while (cin >> size && size) {
        bool possible=false;
        int sum=0;
        for (int k=0; k<size; ++k) {
            for (int i=1; i<16; i*=2) if (!(cin>>points[i])) throw "bad basis";
            for (int i=1; i<16; ++i) if (i&(i-1))
                points[i]=points[i&(i-1)]^points[i&-i];
            if (!k) {
                for (int x:points) sum+=ranks[x];
                possible=retain(sum);
            }
            ++visited[sum];
            if (possible) { ++kept[sum]; record(); }
        }
    }
    if (!cin) throw "incomplete input";
    int total=0, survivors=0;
    cout<<"sum  tested  retained\n";
    for (int i=0; i<=120; ++i) if (visited[i]) {
        cout<<i<<" "<<visited[i]<<" "<<kept[i]<<"\n";
        total+=visited[i]; survivors+=kept[i];
    }
    cout<<"spaces "<<total<<", retained "<<survivors<<", profiles inspected "<<profiles<<endl;

    if(total!=200787) return 3;
    // Each binary three-space has 168 ordered bases, hence 28 sorted ones.
    int complete=0;
    for (int a=1; a<256; ++a) for (int b=a+1; b<256; ++b)
        for (int c=b+1; c<256; ++c) if (extensions(a,b,c).count()==248) ++complete;
    cout<<"complete sorted triples "<<complete<<endl;
    if(complete>=21*28)return 2;
    Bits all;
    all.set(); all.reset(0);
    bases(0,all,~all);
    int max_extra=0;
    long long number=0;
    for (int i=0; i<=255; ++i) if (histogram[i]) {
        max_extra=i;
        number+=histogram[i];
        cout<<i<<" extras: "<<histogram[i]<<" bases\n";
    }
    cout<<number<<" bases; maximum "<<max_extra<<" extra factors\n";
    cout<<passed<<" bases pass the size and slice tests"<<endl;
    if (passed) return 1;
    cout<<"16 products excluded over F2.\n";
}
