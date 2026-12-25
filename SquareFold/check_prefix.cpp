// S101. Circular prefix certificates for arbitrary H spacings.
// Use S16 unchanged for the full lists surviving both projections.
#define TWO_RUN_CHECK
#include "check_universal.cpp"
#include "prefix_bounds.h"
#include <cstdint>

namespace {
using U = unsigned long long;
int bits[65], length;
U probed[65], covered[65];

// Among rotations, reflections and color interchanges take a least
// string. These comparisons are necessary on any prefix of it.
bool possible(int k){
    U a=0;
    for(int i=0;i<k;i++)a=2*a+bits[i];
    U b=__builtin_bitreverse64(a)>>(64-k);
    for(int w=k;w>1;w--){
        U mask=(1ull<<w)-1, first=a>>(k-w);
        for(U z:{a,b}){
            U t=z&mask;
            if(t<first || mask-t<first)return false;
        }
    }
    return true;
}

// Every completion ends with a one. Either retain all its remaining
// ones, or retain the remaining zeros and the final one.
bool project(int k,int a,int b){
    for(int p=0;p<2;p++){
        int z=(a<b)^p;
        n=k+(z?b:a+1);
        for(int i=0;i<n;i++)col[i]=i<k?bits[i]:(i==n-1?1:z);
        if(prefix_bounds::eval(col,n,goal)>=goal)return true;
    }
#ifdef USE_SPLIT_PREFIX
    if(a && b>=2 && k>=20){
        // Look at the i-th remaining zero. If at least j ones follow,
        // keep 0^i 1^j. Otherwise keep b-j+1 preceding ones, the
        // remaining a-i+1 zeros and the last one. Both cases must pass.
        int i=(a+1)/2,j=(b+2)/2;
        for(int d=0;d<2;d++){
            int t=k;
            if(d==0){
                for(int u=0;u<i;u++)col[t++]=0;
                for(int u=0;u<j;u++)col[t++]=1;
            }else{
                for(int u=0;u<b-j+1;u++)col[t++]=1;
                for(int u=0;u<a-i+1;u++)col[t++]=0;
                col[t++]=1;
            }
            if(prefix_bounds::eval(col,t,goal)<goal)return false;
        }
        return true;
    }
#endif
    return false;
}

void visit(int k,int a,int b){
    assert(a>=0 && b>=1 && k+a+b==length);
    if(k==14 && !possible(k))return;
    if(k>=16 && k%2==0){
        if(!possible(k))return;
        ++probed[k];
        if(project(k,a,b)){
            ++covered[k];
            return;
        }
        if(b==1 || a==0){
            n=length;
            for(int i=0;i<n;i++)col[i]=i<k?bits[i]:int(i>=k+a);
            test();
            if(failures)exit(1);
            return;
        }
    }
    if(a){
        bits[k]=0;
        visit(k+1,a-1,b);
    }
    if(b>1){
        bits[k]=1;
        visit(k+1,a,b-1);
    }
}

void prove_count(int count,int target){
    m=count;
    length=2*m;
    goal=target;
    words=nodes=bounds=failures=seen=lc=ac=refined=0;
    fill_n(probed,65,0);
    fill_n(covered,65,0);
    bits[0]=0;
    visit(1,m-1,m);
    U total=0,passed=0;
    for(int i=0;i<=length;i++)if(probed[i]){
        cout<<"depth "<<m<<" "<<i<<" "<<probed[i]<<" "<<covered[i]<<"\n";
        total+=probed[i];
        passed+=covered[i];
    }
    cout<<"result "<<m<<" "<<goal<<" "<<total<<" "<<passed<<" "<<words
        <<" "<<nodes<<" "<<refined<<" "<<seen<<" "<<lc<<" "<<ac<<" "<<failures<<endl;
}
}

int main(int argc,char**argv){
    if(argc==2 && string(argv[1])=="probe"){
        string w;
        while(cin>>w){
            n=w.size();
            if(n<5 || n>64)return 2;
            for(int i=0;i<n;i++)col[i]=w[i]-'0';
            cout<<prefix_bounds::eval(col,n,3*n)<<"\n";
        }
        return 0;
    }
    if(argc<2 || argc>4)return 2;
    int start=atoi(argv[1]),last=argc==2?start:atoi(argv[2]);
    if(start<16 || start>last || last>30)return 2;
    traceLeaves=argc==4 && string(argv[3])=="trace";
    for(int i=start;i<=last;i++)prove_count(i,(6*i+13)/8);
    return 0;
}
