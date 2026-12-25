// Untrusted witness printer. Compute interval maxima in vectors, then
// descend only the entries needed for one path at the requested score.
// All moves are checked independently on import into Lean.
#pragma once
#include "lane_gate.h"

namespace gate {
struct Tracer {
    using W=unsigned __int128;
    Row rows[65];
    Byte c[width],far[width],near[width];
    int size;
    Row& at(int span){return rows[span+4];}

    struct Root {int x,y,score;};
    Root fill(int n,int target,const int* color,const int* unit) {
        size=n;
        for(int i=0;i<n;++i){
            c[i]=c[i+n]=color[i]?255:0;
            far[i]=far[i+n]=unit[i]==0?255:0;
            near[i]=near[i+n]=unit[i]==1?255:0;
        }
        for(int s=1;s<n;s++){
            auto r=&at(s);
            V best=0;
            for(int i=0;i<n;i+=16){
                V x=get(c+i),y=get(c+i+s),valid=x^y;
                V l=get(far+i),h=get(far+i+s-1);
                V cap=s>1?V(bias+1):(V(bias)+(l&1));
                V link=r[-2].q(i+1,x,0);
                auto both=[&](int f){
                    V left=l?r[-2].q(i+1,y,f):r[-3].q(i+2,y,f);
                    V right=l?r[-3].q(i+1,y,f):r[-4].q(i+2,y,f);
                    return h?left:right;
                };
                V spent=high(cap,link+1,both(1)+1)&valid;
                V fresh=high(spent,link+2,r[-2].q(i+1,x,1)+1);
                V same=r[-2].q(i+1,y,0);
                fresh=high(fresh,both(0)+3,same+1);
                fresh=high(fresh,(l?same:r[-3].q(i+2,y,0))+2,(h?same:r[-3].q(i+1,y,0))+2);
                V unitPair=get(near+i)&get(near+i+s-1);
                spent=high(spent,unitPair&(get(r[-2].fixed+i+1)+1))&valid;
                fresh=high(fresh,spent)&valid;
                set(r->fixed+i,fresh);
                r->store(i,x,spent,fresh,r[-1]);
                best=high(best,fresh);
            }
            r->extend(n,true);
            if(target && __builtin_reduce_max(best)>=target+bias){
                for(int i=0;i<n;i++){
                    int score=target+(s==n-1&&!far[i+s]);
                    if(r->fixed[i]>=score+bias)return {i,i+s,score};
                }
            }
        }
        if(!target)return {0,0,0}; // Fill all spans for the differential test.
        std::fprintf(stderr,"No trace for n=%d score=%d ",n,target);
        for(int i=0;i<n;i++)std::fprintf(stderr,"%d",color[i]);
        std::fprintf(stderr," ");
        for(int i=0;i<n;i++)std::fprintf(stderr,"%c",unit[i]==1?'1':unit[i]==0?'0':'?');
        std::fprintf(stderr,"\n");
        std::abort();
    }

    int query(int x,int y,int bit,int f){
        return x>=y?0:at(y-x).best[bit][f][x];
    }
    bool trace(Root root,int target,std::uint64_t* out){
        int x=root.x,y=root.y,score=root.score;
        W a=0,b=0;
        std::uint64_t moves=0;
        int steps=0,f=1;
        while(true){
            assert(0<=x && x<y && y<size*2 && c[x]!=c[y]);
            a|=W(1)<<x;b|=W(1)<<y;
            if(score<=int(x+1<y || far[x]))break;
            int l=x+1+!far[x],r=y-1-!far[y-1],p=c[x]!=0,q=!p;
            auto take=[&](int u,int v,int bit,int g,int gain,bool spend){
                int need=score+bias-gain;
                if(query(u,v,bit,g)<need)return false;
                while(query(u+1,v,bit,g)>=need)++u;
                while(query(u,v-1,bit,g)>=need)--v;
                x=u;y=v;f=g;score-=gain;
                if(spend)moves|=std::uint64_t(1)<<steps;
                return true;
            };
            if(take(x+1,y-1,p,f,1,false)||take(l,r,q,1,1,false)||
               (f&&(take(x+1,y-1,p,0,2,true)||take(l,r,q,0,3,true)||
                    take(l,y-1,q,0,2,true)||take(x+1,r,q,0,2,true)||take(x+1,y-1,q,0,1,true)))){
                ++steps;
            }else{
                assert(near[x]&&near[y-1]&&x+2<y&&at(y-x-2).fixed[x+1]>=score+bias-1);
                ++x;--y;--score;++steps;f=1;
            }
        }
        assert(steps>=1&&steps<=target);
        W padding=(W(1)<<(target-steps))-1;
        if(b&padding)return false;
        b|=padding;
        out[0]=moves;out[1]=std::uint64_t(a);out[2]=std::uint64_t(a>>64);
        out[3]=std::uint64_t(b);out[4]=std::uint64_t(b>>64);
        return true;
    }
};
static Tracer tracer;
} // namespace gate
