// Untrusted search for 1- and 3-path trees. A complementary arc stores
// the best price *outside* its endpoints for each incoming ray state.
// Candidate pivots are used only to ask the path printer for actual paths.
#pragma once
#include <cstring>
#include <cstdint>

namespace gate {
using Byte=std::uint8_t;
using V=Byte __attribute__((ext_vector_type(16)));
inline V high(V a,V b){return a>b?a:b;}
inline V high(V a,V b,V c){return high(a,high(b,c));}
inline V get(const Byte* p){V a;std::memcpy(&a,p,16);return a;}
inline void set(Byte* p,V a){std::memcpy(p,&a,16);}
inline void raise(Byte* p,V a){set(p,high(get(p),a));}
constexpr int width=160,bias=8;
struct Row {
    Byte best[2][2][width];
    Byte fixed[width];
    V q(int i,V x,int f) const {return x?get(best[1][f]+i):get(best[0][f]+i);}
    void extend(int size,bool twice){
        for(auto& bybit:best)for(auto& col:bybit) {
            if(twice)std::memcpy(col+size,col,size);
            else std::memcpy(col+size,col,2);
        }
        if(twice)std::memcpy(fixed+size,fixed,size);
    }
    void store(int i,V x,V a,V b,const Row& prev){
        for(int p=0;p<2;++p){
            V ok=p?x:~x;
            for(int r=0;r<2;++r){
                auto prior=prev.best[p][r]+i;
                set(best[p][r]+i,high(get(prior),get(prior+1),ok&(r?b:a)));
            }
        }
    }
};
struct Sel {int j,k;}; // -1 none, -2 unconditional
struct Tables {
    Row forward[65],back[65];
    Byte c[width],pairs[64][80];
    Sel find(int n,int t,const int* colors) {
        assert(n>=5 && n<=58);
        for(int j=0;j<n;++j)c[j]=c[n+j]=255*colors[j];
        static constexpr Byte seq[16]={0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15};
        const V pos=get(seq);
        V result=0;
        auto f=forward+4;
        auto b=back+4;
        for(int s=1;s<n;++s){
            auto r=f+s;
            const V cap=bias+(s>1);
            for(int i=0;i<n;i+=16){
                V x=get(c+i),y=get(c+i+s),valid=x^y;
                V link=r[-2].q(i+1,x,0);
                V low=r[-4].q(i+2,y,1);
                V spent=high(cap,link+1,low+1)&valid;
                V fresh=high(spent,link+2,r[-2].q(i+1,x,1)+1);
                fresh=high(fresh,r[-4].q(i+2,y,0)+3,r[-2].q(i+1,y,0)+1);
                fresh=high(fresh,r[-3].q(i+2,y,0)+2,r[-3].q(i+1,y,0)+2)&valid;
                set(r->fixed+i,fresh);
                r->store(i,x,spent,fresh,r[-1]);
                result=high(result,(pos<Byte(n-i))?fresh:V(0));
            }
            r->extend(n,true);
            if(s<n-1 && __builtin_reduce_max(result)>=bias+t)return {-2,-2};
        }
        Byte longX[width]{},longY[width]{};
        V possible=0;
        const V target=2*bias+t;
        for(int d=1;d<n;++d){
            auto r=b+d;
            const int s=n-d;
            auto q=f+s;
            const V cap=bias-(d==1);
            for(int j=0;j<n;j+=16){
                // The reverse interval starts at j and ends at i.
                int i=j+d;
                V y=get(c+j),x=get(c+i),valid=x^y;
                V a=r[-2].q(j+1,y,1);
                V fresh=high(cap,a+1,high(r[-4].q(j+2,x,1),r[-4].q(j+2,x,0))+1)&valid;
                V spent=high(a+2,r[-2].q(j+1,y,0)+1,r[-2].q(j+1,x,1)+1);
                spent=high(spent,r[-3].q(j+1,x,1)+2,r[-3].q(j+2,x,1)+2);
                spent=high(spent,r[-4].q(j+2,x,1)+3);
                spent=(spent>=bias)?spent&valid:V(0);
                r->store(j,y,spent,fresh,r[-1]);
                V parent=high(fresh,spent);
                V good=(pos<Byte(n-j))?valid:V(0);
                V left=good&(x^get(c+i+1));
                V right=good&(y^get(c+j+n-1));
                V any=fresh+q[-2].q(i+1,y,0)+2;
                V l=high(any,parent+q[-3].q(i+1,y,1)+1,fresh+q[-3].q(i+1,y,0)+3);
                V z=high(any,parent+q[-3].q(i+2,y,1)+1,fresh+q[-3].q(i+2,y,0)+3);
                if(s==1)l=high(l,parent+(bias+1));
                raise(longX+i,l&left);
                raise(longY+j,z&right);
                if(d==1){
                    V h=get(q->fixed+i)&good;
                    if(__builtin_reduce_max(h)>bias+t)return {-2,-2};
                    raise(longX+j,(h+bias)&good);
                }
                V both=left&right&(parent+1+get(q[-2].fixed+i+1));
                set(pairs[d]+j,both);
                possible=high(possible,both);
            }
            r->extend(n,false);
        }
        if(__builtin_reduce_max(possible)<2*bias+t)return {-1,-1};
        Byte yes[width]{};
        for(int j=0;j<n;++j)
            yes[j]=yes[j+n]=std::max({longX[j],longX[j+n],longY[(j+1)%n]})>=target[0];
        for(int d=1;d<=n-3;++d)for(int j=0;j<n;++j)
            if(pairs[d][j]>=target[0] && yes[j+d] && yes[j+n-1])return {(j+d)%n,(j+n-1)%n};
        return {-1,-1};
    }
};
static Tables table;
} // namespace gate
