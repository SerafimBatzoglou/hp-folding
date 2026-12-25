// S101. Compute the S16 guarantee on all initial unknown marks.
// Clang byte vectors hold the sixteen starting ranks of a given span.
// Bias 4 makes zero a sentinel, even after adding three contacts.
#pragma once
#include <cstdint>
#include <cstring>
#include <algorithm>
namespace prefix_bounds {
using B=uint8_t;
using V=B __attribute__((ext_vector_type(16)));
inline V high(V x,V y){return x>y?x:y;}
inline V low(V x,V y){return x<y?x:y;}
inline V get(const B *a){ V v; std::memcpy(&v,a,16);return v; }
inline void put(B*a,V v){std::memcpy(a,&v,16);}
struct Data {
    B best[2][2][80],exact[80];
    inline V q(int i,V x,int f)const{
        return x?get(best[1][f]+i):get(best[0][f]+i);
    }
    inline void copy(int n){
        for(int i=0;i<2;i++)for(int j=0;j<2;j++)std::memcpy(best[i][j]+n,best[i][j],4);
        std::memcpy(exact+n,exact,4);
    }
};
inline int eval(const int* t,int n,int target){
    constexpr B bias=4;
    assert(n>=5&&n<=64&&target<=3*n);
    Data d[7]{};
    B c[144];
    for(int i=0;i<n;i++)c[i]=c[n+i]=255*t[i];
    memset(c+2*n,0,16);
    V best=bias;
    // Interior span and outside span must each be at least two.
    for(int s=2;s<=n-2;s++){
        auto &out=d[s%7], &r1=d[(s+6)%7], &r2=d[(s+5)%7], &r3=d[(s+4)%7],
             &r4=d[(s+3)%7],&r5=d[(s+2)%7],&r6=d[(s+1)%7];
        for(int i=0;i<n;i+=16){
            V x=get(c+i),y=get(c+i+s),valid=x^y;
            V unit_x=x^get(c+i+1),unit_y=y^get(c+i+s-1);
            V sameS=r2.q(i+1,x,0),sameC=r2.q(i+1,x,1);
            // Ordinary link and slide in the two input states.
            V a=high(V(bias),sameS), b=high(a,high(sameC,sameS+1));
            // Minimize over possible unit indicators (0,0), (1,0),
            // (0,1), (1,1). The last case can use an exact inner rung.
            V t1=r2.q(i+1,y,0),t2=r3.q(i+2,y,0),t3=r3.q(i+1,y,0);
            V ca=high(r2.q(i+1,y,1),r4.q(i+2,x,1));
            V cb=high(r2.q(i+1,y,1),t1+2);
            V mixedL=high(r3.q(i+2,y,1),r5.q(i+3,x,1));
            V mixedR=high(r3.q(i+1,y,1),r5.q(i+2,x,1));
            V mixedLF=high(r3.q(i+2,y,1),high(t2+2,t1+1));
            V mixedRF=high(r3.q(i+1,y,1),high(t3+2,t1+1));
            V both=high(r4.q(i+2,y,1),get(r2.exact+i+1));
            V bothP=high(both,r6.q(i+3,x,1));
            V bothF=high(both,high(r4.q(i+2,y,0)+2,high(t2,t3)+1));
            ca=unit_x?low(ca,mixedL):ca;
            ca=unit_y?low(ca,mixedR):ca;
            cb=unit_x?low(cb,mixedLF):cb;
            cb=unit_y?low(cb,mixedRF):cb;
            // Add one for the current pair. The unconditional choices
            // in a,b may be used after observing either indicator.
            V P=high(a,(unit_x&unit_y)?low(ca,bothP):ca)+1;
            V F=high(b,(unit_x&unit_y)?low(cb,bothF):cb)+1;
            P &= valid; F &= valid;
            put(out.exact+i,F);
            // Ignore positions beyond the end when updating the answer.
            static constexpr B seq[16]={0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15};
            best=high(best,(get(seq)<(n-i))?F:V(0));
            // Dropping either end obtains interval maxima by left color.
            for(int p=0;p<2;p++){
                V bit=p?x:~x;
                for(int f=0;f<2;f++){
                    auto v=r1.best[p][f];
                    put(out.best[p][f]+i,high(high(get(v+i),get(v+i+1)),(f?F:P)&bit));
                }
            }
        }
        out.copy(n);
        if(s>=target && __builtin_reduce_max(best)>=target+bias)return target;
    }
    return __builtin_reduce_max(best)-bias;
}
}
