// Verify the unrestricted small-minority theorem, including arbitrary P gaps.
// Use zero-based circular positions. Mark = 1 for a unit spacing, 0 for
// a longer spacing, -1 for either. A claim may leave marks unspecified.
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <cassert>
#include <string>
using namespace std;

// The probe also handles larger run-averaging boundary cases.
constexpr int limit=16, maxN=64;
int n,m,excess,goal;
bool traceLeaves=false;
int col[2*maxN], mark[2*maxN];
long long words,nodes,bounds,failures;

// For intervals [i,j], store both anchored values and their maxima over
// subintervals with a prescribed left color. A negative sentinel excludes
// the empty set from transition rewards.
constexpr int none=-500;
struct Pair {int spent,free;};
Pair largest(Pair x,Pair y){
    return {max(x.spent,y.spent),max(x.free,y.free)};
}
Pair smallest(Pair x,Pair y){
    return {min(x.spent,y.spent),min(x.free,y.free)};
}
struct Interval {Pair fixed,best[2];};
Interval dp[2*maxN][2*maxN];

Pair query(int i,int j,int p){
    return i<j ? dp[i][j].best[p] : Pair{none,none};
}

Pair action(int i,int j,int l,int r){
    int p=col[i];
    // Even steps, in either state. From free, a Z earns one.
    Pair same=query(i+1,j-1,p);
    Pair best={max(1,1+same.spent),max({1,1+same.free,2+same.spent})};
    // For a same-color endpoint two ranks away, a nonunit first
    // spacing guarantees distance at least four, by parity.
    Pair longEven=query(i+2+l,j-2-r,p);
    best.spent=max(best.spent,1+longEven.free);
    // Opposite color on the next left. Exclude adjacent endpoints
    // exactly on sides where the first spacing is a unit.
    Pair tall=query(i+1+l,j-1-r,1-p);
    best.spent=max(best.spent,1+tall.free);
    best.free=max({best.free,1+tall.free,3+tall.spent});
    if(l||r){
        best.free=max(best.free,2+query(i+1+l,j-1,1-p).spent);
        best.free=max(best.free,2+query(i+1,j-1-r,1-p).spent);
    }
    if(l&&r && j-i>=3){
        int shortBoth=1+dp[i+1][j-1].fixed.free;
        best.spent=max(best.spent,shortBoth);
        best.free=max(best.free,shortBoth);
    }
    return best;
}

int guaranteed(int target){
    int top=0;
    for(int i=2*n-2;i>=0;--i){
        for(int j=i+1;j<min(i+n,2*n);++j){
            auto &d=dp[i][j];
            for(int p=0;p<=1;++p)
                d.best[p]=largest(query(i+1,j,p),query(i,j-1,p));
            d.fixed={none,none};
            if(col[i]==col[j] || (j-i==1 && mark[i]!=0))continue;
            // The action may depend on the actual two spacings.
            Pair worst={500,500};
            for(int l=0;l<=1;++l)if(mark[i]<0||mark[i]==l)
                for(int r=0;r<=1;++r)if(mark[j-1]<0||mark[j-1]==r)
                    worst=smallest(worst,action(i,j,l,r));
            d.fixed=worst;
            d.best[col[i]]=largest(d.best[col[i]],worst);
            if(j-i<n-1||mark[j]==0){
                top=max(top,worst.free);
                if(top>=target)return top;
            }
        }
    }
    return top;
}

// Exact unit marks are known in this second stage. g=1,2 denotes
// exactly that length, g=3,4 at least that length with same parity.
// g=0 is even, still unsplit. p is the prefix sum of lower bounds.
int g[2*maxN],p[2*maxN+1];
long long seen,lc,ac,refined;
int chain(){
    int v=0,D[2*maxN][2*maxN][2]={};
    for(int i=2*n-1;i>=0;i--)for(int j=i+1;j<min(i+n,2*n);j++){
        if((p[i]+p[j])%2==0||p[j]-p[i]<3)continue;
        int a=1,b=1;
        for(int x=i+1;x<j;x++)for(int y=j-1;y>x;y--){
            if(!D[x][y][0])continue;
            int d=p[x]-p[i],e=p[j]-p[y];
            int f=1+D[x][y][0],h=1+D[x][y][1];
            if(d%2){
                if((d==1)==(e==1))a=max(a,h),b=max(b,h);
                b=max(b,f+(d>1)+(e>1));
            }else{
                a=max(a,f);
                if(min(d,e)>=4){
                    a=max(a,h);
                    // Two partners on the right at equal parity of the new right.
                    for(int z=j-1;z>y;z--)if((p[z]-p[y])%2==0){
                        if(d>=6 || (j-z==1 && g[z]==2))a=max(a,f+1);
                        b=max(b,f+1);
                        break;
                    }
                    for(int z=i+1;z<x;z++)if((p[z]-p[x])%2==0){
                        if(e>=6 || (z-i==1 && g[i]==2))a=max(a,f+1);
                        b=max(b,f+1);
                        break;
                    }
                    bool L=false,R=false;
                    for(int z=i+1;z<x;z++)if((p[z]-p[i])%2 && p[z]-p[i]>=3 && p[x]-p[z]>=3)L=true;
                    for(int z=y+1;z<j;z++)if((p[z]-p[j])%2 && p[z]-p[y]>=3 && p[j]-p[z]>=3)R=true;
                    b=max(b,h+L+R+(L&&R));
                }
                b=max({b,h,f+1});
            }
        }
        D[i][j][0]=a;D[i][j][1]=b;
        if(j-i!=n-1||g[j]!=1)v=max(v,b);
        if(v>=goal)return v;
    }
    return v;
}
bool isShort(int i,int j){
    if(i>j)swap(i,j);
    return p[j]-p[i]==2 && g[i]!=0;
}
int zips(){
    int v=0;
    for(int i=0;i<n;i++){
        int x[maxN],y[maxN],a=0,b=0;
        for(int j=i;j<i+n/2;j++)if(p[j]%2==0)x[a++]=j;
        for(int j=i+n-1;j>=i+n/2;j--)if(p[j]%2)y[b++]=j;
        assert(a==b);
        if(!a)continue;
        int score=a-(p[y[0]]-p[x[0]]==p[n]-1)-(p[y[a-1]]-p[x[a-1]]==1);
        int z=0;
        for(int j=1;j<a;j++){
            z++;
            v=max(v,score+z);
            if(j+1<a && !(isShort(y[j],y[j-1]) && isShort(x[j],x[j+1])))z=0;
        }
    }
    return v;
}
void trace(char method){
    if(!traceLeaves)return;
    cerr<<method<<" ";
    for(int i=0;i<n;i++)cerr<<g[i];
    cerr<<'\n';
}
#ifdef USE_RAY_HALVES
#include "ray_halves.h"
#endif
bool go(int k){
    ++seen;
    for(int i=0;i<2*n;i++)p[i+1]=p[i]+(g[i]?g[i]:2);
    if(zips()>=goal){++lc;trace('Z');return true;}
#ifdef USE_RAY_HALVES
    if(ray_halves::count(n,g,p,goal)>=goal){++lc;trace('R');return true;}
#endif
    if(chain()>=goal){++ac;trace('C');return true;}
    while(k<n && g[k])k++;
    if(k==n){
        for(int j=0;j<n;j++)cerr<<g[j]; cerr<<" FAIL"<<endl;
        return false;
    }
    for(int val:{2,4}){
        g[k]=g[k+n]=val;
        if(!go(k+1))return false;
    }
    g[k]=g[k+n]=0;
    return true;
}

void setmark(int k,int flag){
    mark[k]=mark[k+n]=flag;
}

void prove(int start,int units){
    ++nodes;
    if(units==n)return;  // impossible across padding
    int upper=2*m+2;
    if(m<=6 && excess<2){
        int b=0;
        while(b*b<4*n)++b;
        upper=min({2*m+1+excess,m*(m+excess)-units,2*n-b-units});
    }
    int need=(3*upper+7)/8;
    int v=guaranteed(need);
    if(v>=need){
        bounds+=(need<goal && v<goal);
        return;
    }
    while(start<n && mark[start]!=-1)++start;
    if(start==n){
        if(m>=7){
            ++refined;
            for(int k=0;k<n;k++)
                g[k]=g[k+n]=col[k]==col[k+1]?0:mark[k]?1:3;
            if(go(0))return;
        }
        ++failures;
        if(failures<=5){
            for(int k=0;k<n;k++)
                cerr<<(col[k]==col[k+1]?2:mark[k]?1:3);
            cerr<<" got "<<v<<" need "<<need<<endl;
        }
        return;
    }
    setmark(start,0);
    prove(start+1,units);
    setmark(start,1);
    prove(start+1,units+1);
    setmark(start,-1);
}

void test(){
    ++words;
    for(int i=0;i<n;i++)col[i+n]=col[i];
    for(int i=0;i<n;i++)setmark(i,col[i]==col[i+1]?0:-1);
    prove(0,0);
}

// Generate binary necklaces of fixed weight via the current least period.
void generate(int t,int p,int ones){
    if(ones>m || ones+n-t<m)return;
    if(t==n){
        if(n%p==0)test();
        return;
    }
    int a=col[t-p];
    col[t]=a;
    generate(t+1,p,ones+a);
    if(!a){col[t]=1;generate(t+1,t+1,ones+1);}
}

#ifndef TWO_RUN_CHECK
int main(int argc,char**argv){
    if(argc==2 && string(argv[1])=="probe"){
        // Compare the robust DP with an independent lookup-free search.
        string gaps;
        while(cin>>gaps){
            n=gaps.size();
            if(n<3 || n>maxN)return 2;
            col[0]=0;
            for(int i=0;i<n;i++){
                if(string("013?").find(gaps[i])==string::npos)return 2;
                col[i+1]=col[i]^(gaps[i]!='0');
                setmark(i,gaps[i]=='?'?-1:(gaps[i]=='1'));
            }
            if(col[n])return 2;
            for(int i=0;i<n;i++)col[i+n]=col[i];
            cout<<guaranteed(3*n)<<'\n';
        }
        return 0;
    }
    traceLeaves=argc==4 && string(argv[3])=="trace";
    int first=argc>1?atoi(argv[1]):3, last=argc>2?atoi(argv[2]):limit;
    if(first<3||last>limit||first>last)return 2;
    cout<<"m excess words nodes tighter refined cases zip chain failures"<<endl;
    for(m=first;m<=last;++m){
        for(excess=0;excess<=(m<=6?2:0);++excess){
            n=m*2+excess;
            words=nodes=bounds=failures=seen=lc=ac=refined=0;
            goal=(6*m+6+7)/8;
            col[0]=0;
            generate(1,1,0);
            cout<<m<<" "<<excess<<" "<<words<<" "<<nodes<<" "<<bounds<<" "<<refined<<" "<<seen<<" "<<lc<<" "<<ac<<" "<<failures<<endl;
            if(failures)return 1;
        }
    }
}
#endif
