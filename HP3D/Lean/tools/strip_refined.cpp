// Assignment certificates for offer 35. Read rows as in joint_forward, but
// allow only uncompressed rows and enforce widths even across positive exits.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
constexpr int N=175, H=130, INF=100000;
int k[N], price[2][N][N];
vector<int> masks[N];
using V=array<int,6>;
V dp[H][2][N], traceRow[H][2][N], bestEnd[H][2], lastRow[H][2];
vector<int> live[H];
int get() {int x; cin>>x;assert(cin);return x;}
void input(){
    for(int i=0;i<2;i++)for(int n=6*get();n;n--)get();
    for(int j=0;j<N;j++){
        k[j]=get();get();
        for(int n=get();n;n--)masks[j].push_back(get());
    }
    for(int p:{0,1})for(int j=0;j<N;j++)for(int i=0;i<N;i++){
        int v=get();price[p][i][j]=v<0?-INF:3*v-8*k[j];
    }
}
bool accepts(int j,int d,int rev){
    int a=d-k[j],m=(rev>>1)&((1<<(k[j]-1))-1);
    int x=0;
    for(int i=1;i<k[j];i++) x=x*2+((m>>(i-1))&1);
    // Check all possible overlap flags.
    int w=max(0,3-a);
    if(w>k[j]-1)w=k[j]-1;
    for(int bits=0;bits<(1<<w);bits++){
        int y=x^bits;
        if(!binary_search(masks[j].begin(),masks[j].end(),y))return false;
    }
    return true;
}
// dp[d][p][j][b] reads exactly to position d from input class b.
// Shape j was just used and p is the phase of the next row.
void extend(int d,int rev){
    live[d].clear();
    for(int p:{0,1})bestEnd[d][p].fill(-INF);
    for(int j=0;j<N;j++){
        int a=d-k[j];
        if(a<0 || !accepts(j,d,rev)) continue;
        live[d].push_back(j);
        for(int p:{0,1}){
            V &dst=dp[d][1-p][j];
            dst.fill(-INF);
            for(int i:live[a]){
                int w=price[p][i][j];
                if(w==-INF)continue;
                for(int b=0;b<6;b++){
                    int u=dp[a][p][i][b];
                    if(u!=-INF && u+w>dst[b]){
                        dst[b]=u+w;
                        traceRow[d][1-p][j][b]=i;
                    }
                }
            }
            for(int b=0;b<6;b++)if(dst[b]>bestEnd[d][1-p][b]){
                bestEnd[d][1-p][b]=dst[b];
                lastRow[d][1-p][b]=j;
            }
        }
    }
}
string word;
int stops=0,deepestUsed=0;
// Match all six input classes to different target classes. Use
// exact endings at the three new offsets in both orientations.
bool certificate(int d,int cost){
    int z[64]={},who[64]={};
    for(int m=1;m<64;m++){
        int b=__builtin_popcount(m)-1;
        z[m]=-INF;
        for(int a=0;a<6;a++) if(m>>a&1){
            int u=z[m^(1<<a)]+bestEnd[d-3+b%3][b/3][a];
            if(u>z[m]){z[m]=u;who[m]=a;}
        }
    }
    if(20*z[63]<6*cost)return false;
    ++stops;
    int out[6];
    for(int m=63;m; m^=1<<who[m])out[who[m]]=__builtin_popcount(m)-1;
    cout<<word;
    for(int a=0;a<6;a++){
        int b=out[a],t=d-3+b%3,p=b/3;
        vector<int> path;
        int j=lastRow[t][p][a];
        while(t>a%3){
            path.push_back(j+N*(1-p));
            int i=traceRow[t][p][j][a];
            t-=k[j];p^=1;j=i;
        }
        assert(t==a%3 && p==a/3 && j==0);
        cout<<" "<<b;
        for(auto it=path.rbegin();it!=path.rend();it++)cout<<","<<*it;
    }
    cout<<"\n";
    return true;
}
void branch(int d,unsigned rev,int cost){
    deepestUsed=max(deepestUsed,d);
    if(certificate(d,cost))return;
    assert(d<H-1);
    extend(d,rev&0x7fffffff);
    word+='0'; branch(d+1,2*rev,cost+45);word.pop_back();
    word+='1'; branch(d+1,2*rev+1,cost-6-((rev&1)?0:157));word.pop_back();
}
int main(){
    input();
    for(int d=0;d<3;d++){
        live[d]={0};
        for(int p:{0,1}){
            dp[d][p][0].fill(-INF);
            dp[d][p][0][d+3*p]=0;
            bestEnd[d][p]=dp[d][p][0];
        }
    }
    extend(3,7);
    word="1";branch(4,15,-6);
    word="0";branch(4,14,45);
    cerr<<stops<<" leaves, depth "<<deepestUsed-3<<"\n";
}
