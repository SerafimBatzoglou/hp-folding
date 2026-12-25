// S138. Lower bound for sublist.plan using links and slides on two fixed arms.
// The spacing alphabet in check_universal.cpp is 0 (any even), 1, 2,
// 3 (odd >=3), 4 (even >=4). Both caps must have length at least three.
#pragma once
#include <algorithm>
#include <cassert>
namespace ray_halves {
inline int count(int n,const int *g,const int *p,int target){
    assert(n>=4 && n<=64 && n%2==0);
    int best=0;
    for(int cut=0;cut<n;++cut){
        int x[32],y[32],a=0,b=0;
        for(int j=cut;j<cut+n/2;++j)if(!(p[j]&1))x[a++]=j;
        for(int j=cut+n-1;j>=cut+n/2;--j)if(p[j]&1)y[b++]=j;
        assert(a==b);
        if(a==0 || 2*a-1<=best)continue;
        int l=p[y[0]]-p[x[0]]==p[n]-1;
        int r=a-(p[y[a-1]]-p[x[a-1]]==1);
        if(r<=l)continue;
        // Values count contacts earned beyond one per retained rung.
        // A weaker mask can always use a drawing with both rays.
        int v[4]={};
        for(int j=l+1;j<r;++j){
            int d=p[x[j]]-p[x[j-1]],e=p[y[j-1]]-p[y[j]];
            int fixed=(d==2 && g[x[j-1]]!=0) + 2*(e==2 && g[y[j]]!=0);
            int w[4]={};
            for(int f=0;f<4;++f){
                int h=std::min(d,e)>=4 ? 3 : f|fixed;
                w[h]=std::max(w[h],v[f]);
                for(int side:{1,2})if((f&side) && (f|fixed)==3)
                    w[side&fixed]=std::max(w[side&fixed],v[f]+1);
            }
            std::copy(w,w+4,v);
        }
        best=std::max(best,r-l+*std::max_element(v,v+4));
        if(best>=target)return best;
    }
    return best;
}
}
