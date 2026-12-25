// S101. Independent scalar recurrences. No solver or vector imports.
// Probe rows use binary parity lists. C and Z are refinement leaves.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <string>
using namespace std;

struct Scores { int spent, clear; };
Scores D[128][128];
int p[129],gap[128];

int robust(const string &binary) {
    const int n=binary.size();
    assert(n>=5 && n<=64);
    const string h=binary+binary;
    int result=0;
    for(int span=2;span<n-1;span++){
        for(int i=0;i+span<2*n;i++){
            int j=i+span;
            D[i][j]={};
            if(h[i]==h[j])continue;
            Scores w{1000,1000};
            for(int u=0;u<=(h[i]!=h[i+1]);u++){
                for(int v=0;v<=(h[j]!=h[j-1]);v++){
                    Scores z{1,1};
                    for(int a=i+1;a+2<j;a++)for(int b=a+2;b<j;b++){
                        if(!D[a][b].clear)continue;
                        int low=1+D[a][b].spent,high=1+D[a][b].clear;
                        if(h[a]==h[i]){
                            bool tall=a-i>=2+u && j-b>=2+v;
                            z.spent=max(z.spent,tall?high:low);
                            z.clear=max({z.clear,high,1+low});
                        }else{
                            bool L=a-i>u,R=j-b>v;
                            if(L==R){
                                z.spent=max(z.spent,high);
                                z.clear=max(z.clear,high);
                            }
                            z.clear=max(z.clear,low+L+R);
                        }
                    }
                    w.spent=min(w.spent,z.spent);
                    w.clear=min(w.clear,z.clear);
                }
            }
            D[i][j]=w;
            result=max(result,w.clear);
        }
    }
    return result;
}

// Enumerate successive anchors with the literal lower lengths. Only
// a known gap two, or two unit gaps, allows an equality test at two.
bool exact2(int i,int j){
    return p[j]-p[i]==2 && gap[i]!=0;
}
bool zip(int n,int target){
    for(int i=0;i<n;i++)for(int color=0;color<2;color++){
        int a[32],b[32],l=0,r=0;
        for(int k=0;k<n/2;k++){
            if((p[i+k]&1)==color)a[l++]=i+k;
            if((p[i+n-1-k]&1)!=color)b[r++]=i+n-1-k;
        }
        assert(l==r);
        if(l<2)continue;
        int base=l-(p[b[l-1]]-p[a[l-1]]==1)-(p[n]-p[b[0]]+p[a[0]]==1);
        for(int j=1;j<l;j++){
            int val=base+1;
            for(int k=j+1;k<l;k++){
                if(!exact2(a[k-1],a[k])||!exact2(b[k-1],b[k-2]))break;
                ++val;
            }
            if(val>=target)return true;
        }
    }
    return false;
}

bool path(int n,int target){
    for(int s=1;s<n;s++)for(int i=0;i+s<2*n;i++){
        int j=i+s,dist=p[j]-p[i];
        auto &z=D[i][j];
        z={0,0};
        if(dist<3 || !(dist&1))continue;
        z={1,1};
        for(int a=i+1;a<j;a++){
            int l=p[a]-p[i];
            bool splitLeft=false,hookLeft=false;
            for(int x=i+1;x<a;x++){
                int d=p[x]-p[i];
                splitLeft|=!(d&1);
                hookLeft|=(d&1)&&d>=3&&l-d>=3;
            }
            bool splitRight=false,hookRight=false;
            for(int b=j-1;b>a;b--){
                int r=p[j]-p[b];
                if(b+1<j){
                    int d=p[j]-p[b+1];
                    splitRight|=!(d&1);
                }
                // Hook on the right depends on the final endpoint.
                if(!hookRight && r>=6){
                    for(int x=b+1;x<j;x++){
                        int d=p[j]-p[x];
                        if((d&1)&&d>=3&&r-d>=3)hookRight=true;
                    }
                }
                auto inner=D[a][b];
                if(!inner.spent)continue;
                int u=1+inner.spent,v=1+inner.clear;
                assert((r&1)==(l&1));
                if(l&1){
                    z.clear=max(z.clear,u+(l>1)+(r>1));
                    if((l==1)==(r==1)){
                        z.spent=max(z.spent,v);
                        z.clear=max(z.clear,v);
                    }
                }else{
                    z.spent=max(z.spent,u);
                    z.clear=max({z.clear,v,u+1});
                    if(min(l,r)>=4){
                        z.spent=max(z.spent,v);
                        if((splitLeft && (r>=6||gap[i]==2)) ||
                           (splitRight && (l>=6||gap[j-1]==2)))z.spent=max(z.spent,u+1);
                        z.clear=max(z.clear,v+hookLeft+hookRight+(hookLeft&&hookRight));
                    }
                }
            }
        }
        if(z.clear>=target && p[n]-dist>=3)return true;
    }
    return false;
}

// S138. Evaluate from the innermost retained pair outwards.
// Try all cuts and both choices of the forward color.
int reverse_links(int n,int colors=2){
    int high=0;
    for(int left=0;left<n;++left)for(int col=0;col<colors;++col){
        int A[32],B[32],x=0,y=0;
        for(int k=0;k<n/2;++k){
            if((p[left+k]&1)==col) A[x++]=left+k;
            if((p[left+n-1-k]&1)!=col) B[y++]=left+n-1-k;
        }
        assert(x==y);
        int last=x-1;
        while(last>=0 && p[B[last]]-p[A[last]]<3)--last;
        if(last<0)continue;
        int val[2][2]={{1,1},{1,1}};
        for(int t=last;t>=0;--t){
            if(t<last){
                bool a=exact2(A[t],A[t+1]),b=exact2(B[t+1],B[t]);
                bool tall=p[A[t+1]]-p[A[t]]>2 && p[B[t]]-p[B[t+1]]>2;
                int before[2][2];
                for(int l=0;l<=1;++l) for(int r=0;r<=1;++r){
                    int score=1+val[a||l||tall][b||r||tall];
                    if(l && (b||r))score=max(score,2+val[a][0]);
                    if(r && (a||l))score=max(score,2+val[0][b]);
                    before[l][r]=score;
                }
                for(int l=0;l<=1;++l)for(int r=0;r<=1;++r)val[l][r]=before[l][r];
            }
            if(p[n]-(p[B[t]]-p[A[t]])>=3)high=max(high,val[1][1]);
        }
    }
    return high;
}

int main(int argc,char**argv){
    string w;
    if(argc==2 && string(argv[1])=="probe"){
        while(cin>>w)cout<<robust(w)<<"\n";
        return 0;
    }
    bool rays=argc==2 && string(argv[1])=="rays";
    bool probe=argc==2 && string(argv[1])=="links";
    long long paths=0,zips=0,links=0;
    char mode;
    while(cin>>mode>>w){
        int n=w.size(),m=n/2;
        assert(n<=64 && n==2*m && m>=(probe?2:16));
        int sum=0;
        for(int i=0;i<2*n;i++){
            gap[i]=w[i%n]-'0';
            assert(gap[i]>=0 && gap[i]<=4);
            p[i+1]=p[i]+(gap[i]?gap[i]:2);
            if(i<n)sum+=p[i]&1;
        }
        assert(sum==m && p[n]%2==0);
        int need=(6*m+13)/8;
        if(probe){cout<<reverse_links(n,1)<<"\n";continue;}
        if(mode=='R'){
            assert(rays && reverse_links(n)>=need);
            ++links;
        }else if(mode=='Z'){
            assert(zip(n,need));
            ++zips;
        }else{
            assert(mode=='C' && path(n,need));
            ++paths;
        }
    }
    if(probe)return 0;
    if(rays)cout<<links<<" links, ";
    cout<<"rechecked "<<paths<<" paths and "<<zips<<" slides\n";
}
