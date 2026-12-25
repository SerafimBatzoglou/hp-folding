// Search for a proof of the BURST strip price (offer 3) with ordinary rows.
// Read joint_prefix.forward(EXTENDED, steep=True), ignoring all shortcuts.
// Write a postorder proof to stdout. No search result is trusted in Lean.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>

namespace {
using namespace std;
constexpr int n=175, w=2*n, small=113, cap=240, no=-100000000;
int take(){
    int x;
    if(!(cin>>x)) throw runtime_error("short input");
    return x;
}
int low(int k){return (1<<k)-1;}
struct Row {int k,group;};
Row row[n];
unordered_map<int,vector<int>> moves[25];
int edge[3][n][n], price[2][small][16], entry[256][n];
struct Cut {int pay,id;};
Cut finish[3][16][n];
bool viable[16][n];

void read_table(){
    for(int i=0;i<2;i++)for(int count=6*take();count>0;--count)take();
    for(int j=0;j<n;++j){
        int k=take(),b=take();
        if(k<3||k>24||b<3||b>4)throw runtime_error("shape");
        row[j]={k,4*(b-3)+(k-3)/3};
        for(int t=take();t>0;--t){
            int m=take(),v=0;
            for(int l=0;l<k-1;l++)v=2*v+((m>>l)&1);
            moves[k][v].push_back(j);
            for(int x=0;x<16;x++)if((x>>max(0,5-k))==(v>>max(0,k-5)))viable[x][j]=true;
        }
    }
    for(int p=0;p<3;p++)for(int j=0;j<n;j++)for(int i=0;i<n;i++){
        int u=take();
        edge[p][i][j]=u<0?no:200*u;
    }
    for(auto &a:price)for(auto &b:a)for(auto &v:b)v=take();
    for(auto &a:price)for(auto &b:a)for(auto &v:b)v=25*((v+take()+24)/50);
    for(int id=0;id<256;id++){
        int off=take(),p=id/128,x=id/8%16,g=id%8;
        for(int j=0;j<n;j++){
            int v=100000000;
            for(int i=0;i<small;i++)if(row[i].group==g)
                v=min(v,price[p][i][x]+25*off+edge[p][i][j]);
            entry[id][j]=v<0||!viable[x][j]?no:v;
        }
    }
    int x;
    if(cin>>x)throw runtime_error("trailing input");
}

void reprice(){
    for(int e=0;e<3;e++)for(int x=0;x<16;x++)for(int i=0;i<n;i++){
        Cut c={10000000,-1};
        for(int g=0;g<8;g++){
            int id=min(e,1)*128+x*8+g;
            int v=no;
            for(int j=0;j<n;j++)if(entry[id][j]!=no)
                v=max(v,entry[id][j]-edge[e][i][j]);
            if(v<c.pay)c={v,id};
        }
        if(c.id<0)throw runtime_error("no legal exit");
        finish[e][x][i]=c;
    }
}

// Fee at age d refers to the position d bits before the current frontier.
// The row's own meter less its length is prepaid, in units of 1/200.
struct Fact {int key,fee;};
using Requests=vector<Fact>;
struct Proof {int id,span; Requests list;};
unordered_map<int,vector<Proof>> cache[16];
int cash[cap+1][w];
Fact source[cap+1][w];
int unique_count,visits,deepest;
long long slots,issues;
int saved[256][n];
bool output;
void merge(Requests &a,Fact x){
    for(auto &r:a)if(r.key==x.key){r.fee=max(r.fee,x.fee);return;}
    a.push_back(x);
}
int amount(int d,int key){return cash[d-key/w][key%w];}
int gate(int i,int flag){return i>=n?0:(flag?2:1);}

Proof prove(int d,unsigned pre,int x,int debt){
    if(d>=cap||++visits>4000000)throw runtime_error("search limit");
    deepest=max(deepest,d);
    auto &bank=cache[x];
    for(int a=0;d>0&&a<=min(23,d);a++){
        auto it=bank.find((pre&low(a))+(1<<a));
        if(it==bank.end())continue;
        for(auto &q:it->second){
            bool ok=true;
            for(auto r:q.list)if(amount(d,r.key)<r.fee+debt){ok=false;break;}
            if(ok)return q;
        }
    }
    int flag=x>>3,s=d+1;
    int cost=742-1770*flag+1340*((x>>2)==2)+1530*((x>>1)==7);
    unsigned bits=2*pre+flag;
    auto &next=cash[s];
    fill_n(next,w,no);
    int gain[2]={no,no}, child[2]={};
    Fact leaf[2]={};
    for(int k=3;k<=min(24,s);k++){
        auto it=moves[k].find(pre&low(k-1));
        if(it==moves[k].end())continue;
        for(int i:it->second)for(int p:{0,1}){
            int r=p*n+i,v=cash[s-k][r];
            if(v==no)continue;
            int e=gate(r,flag),key=(k-1)*w+r;
            for(int b:{0,1}){
                Cut c=finish[e][(2*x+b)&15][i];
                int z=v-debt-cost-c.pay;
                if(z>gain[b]){
                    gain[b]=z;
                    child[b]=-1-c.id;
                    leaf[b]={key,cost+c.pay};
                }
            }
            for(int j=0;j<n;j++){
                int t=(1-p)*n+j,delta=edge[e][i][j];
                if(delta!=no&&v+delta>next[t]){
                    next[t]=v+delta;
                    source[s][t]={key,delta};
                }
            }
        }
    }
    Requests need,fire;
    int span=0;
    for(int b:{0,1}){
        if(gain[b]>=0){merge(fire,leaf[b]);continue;}
        Proof sub=prove(s,bits,(2*x+b)&15,debt+cost);
        child[b]=sub.id;
        span=max(span,sub.span-1);
        for(auto r:sub.list){
            if(r.key>=w)merge(need,{r.key-w,r.fee+cost});
            else{
                auto a=source[s][r.key];
                merge(fire,{a.key,r.fee+cost-a.fee});
            }
        }
    }
    for(auto r:fire)merge(need,r);
    for(auto r:need){
        span=max(span,r.key/w);
        if(r.key/w>d||amount(d,r.key)<debt+r.fee)throw runtime_error("credit");
    }
    if(output){
        cout<<x<<" "<<child[0]<<" "<<child[1]<<" "<<fire.size();
        for(auto a:fire)cout<<" "<<a.key%w<<" "<<a.fee;
        cout<<"\n";
    }
    issues+=fire.size();
    slots+=need.size();
    Proof q={unique_count++,span,std::move(need)};
    if(d>0){
        auto &v=bank[(pre&low(span))+(1<<span)];
        if(v.size()<25)v.push_back(q);
        else v[(q.id/7)%25]=q;
    }
    return q;
}

void search(){
    reprice();
    for(auto &bank:cache)bank.clear();
    unique_count=visits=deepest=0;
    issues=slots=0;
    int ids[256];
    for(int id=0;id<256;id++){
        int p=id/128;
        fill_n(cash[0],w,no);
        copy_n(entry[id],n,cash[0]+p*n);
        auto q=prove(0,0,id/8%16,0);
        ids[id]=q.id;
        fill_n(saved[id],n,no);
        saved[id][0]=-8500;
        for(auto a:q.list){
            if(a.key/n!=p)throw runtime_error("start");
            saved[id][a.key%n]=max(saved[id][a.key%n],a.fee);
        }
        for(int j=0;j<n;j++)if(saved[id][j]>entry[id][j])throw runtime_error("root");
    }
    for(int id=0;id<256;id++)copy_n(saved[id],n,entry[id]);
    if(output){
        cout<<"-1\n";
        for(int id:ids)cout<<id<<"\n";
    }
    cerr<<unique_count<<" nodes, "<<issues<<" rows, "<<slots<<" requests, search depth "
        <<deepest<<"\n";
}
}
int main(int argc,char**argv){
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    read_table();
    int rounds=argc>1?stoi(argv[1]):1;
    for(int i=0;i<rounds;i++){output=i+1==rounds;search();}
    return cout?0:1;
}
