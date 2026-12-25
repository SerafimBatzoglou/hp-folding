// Exact square HP optima for every length-n word, low bit first.
// Enumerate walks, then optimize over their distinct contact maps.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <vector>
constexpr int limit=16, W=2*limit+3;
using Map=std::array<uint16_t,limit>;
Map graph{};
std::set<Map> maps;
int occ[W*W];
int n;
int dirs[]={1,-1,W,-W};
void walk(int x,int t){
    occ[x]=t;
    for(int d:dirs){
        int j=occ[x+d];
        if(j>=0 && j+1<t) graph[j]|=1u<<t;
    }
    if(t+1==n) maps.insert(graph);
    else for(int d:dirs){
        if(t==0 && d!=1) continue;
        if(occ[x+d]<0) walk(x+d,t+1);
    }
    for(int d:dirs){
        int j=occ[x+d];
        if(j>=0 && j+1<t) graph[j]^=1u<<t;
    }
    occ[x]=-1;
}
int main(int argc,char**argv){
    if(argc!=2 || (n=std::atoi(argv[1]))<1 || n>limit)return 2;
    std::fill_n(occ,W*W,-1);
    walk(W*W/2,0);
    std::vector<unsigned char> opt(1u<<n),f(opt);
    for(auto&g:maps){
        for(unsigned z=1;z<opt.size();++z){
            unsigned v=z&(z-1);
            f[z]=f[v]+__builtin_popcount(g[__builtin_ctz(z)]&v);
            opt[z]=std::max(opt[z],f[z]);
        }
    }
    std::fprintf(stderr,"n=%d, %zu distinct contact maps\n",n,maps.size());
    return std::fwrite(opt.data(),1,opt.size(),stdout)==opt.size()?0:1;
}
