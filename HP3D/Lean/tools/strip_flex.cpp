// Candidate producer for the seven strip prices. No proof depends on this program.
// Read joint_prefix.forward and the independent candidate list from strip_flex_menu.py.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <limits>
#include <memory>
#include <stdexcept>
#include <unordered_map>
#include <vector>

namespace {
using namespace std;
constexpr int n=175, W=350, small=113, cap=320, no=-100000000;
int take(){
    int x;
    if(!(cin>>x))throw runtime_error("short input");
    return x;
}
int low(int k){return (1<<k)-1;}
struct Move {int k, src, dst, side, gain; uint64_t label;};
unordered_map<int,vector<Move>> moves;
int edge[3][n][n], spread[3][n][n], price[2][small][16], entry[256][n], band[small];
bool viable[16][n];
struct Cut {int cost,id;};
Cut finish[3][16][n];

void prepare(const char* path){
    ifstream data(path);
    Move m;
    int a;
    while(data>>m.k>>a>>m.src>>m.dst>>m.side>>m.gain>>m.label){
        if(m.k<3||m.k>28||a<0||a>low(m.k)||m.src<0||m.src>=n||m.dst<0||m.dst>=n
           ||m.side< -1||m.side>1||m.label>=(1ull<<50)||m.gain< -128||m.gain>128)
            throw runtime_error("bad move");
        moves[(1<<m.k)+a].push_back(m);
        if(m.k>=4)viable[a>>(m.k-4)][m.src]=true;
        else for(int b:{0,1})viable[2*a+b][m.src]=true;
    }
    if(!data.eof()||moves.empty())throw runtime_error("moves");
    for(int i=0;i<2;i++)for(int count=6*take();count>0;--count)take();
    for(int j=0;j<n;j++){
        int k=take(),b=take();
        if(k<3||k>24||b<3||b>4)throw runtime_error("shape");
        if(j<small)band[j]=4*(b-3)+(k-3)/3;
        for(int t=take();t>0;--t)take();
    }
    for(int e=0;e<3;e++)for(int j=0;j<n;j++)for(int i=0;i<n;i++){
        int v=take();
        if(v< -1||v>120)throw runtime_error("edge");
        edge[e][i][j]=v<0?no:200*v;
    }
    for(int e=0;e<3;e++)for(int i=0;i<n;i++)for(int t=0;t<n;t++)
        for(int j=0;j<n;j++)
            spread[e][i][t]=max(spread[e][i][t],edge[e][i][j]-edge[e][t][j]);
    for(auto &a:price)for(auto &b:a)for(auto &v:b)v=take();
    for(auto &a:price)for(auto &b:a)for(auto &v:b)v=25*((v+take()+24)/50);
    for(int id=0;id<256;id++){
        int off=take(),p=id/128,x=id/8%16,g=id%8;
        for(int j=0;j<n;j++){
            int v=100000000;
            for(int i=0;i<small;i++)if(band[i]==g)
                v=min(v,price[p][i][x]+25*off+edge[p][i][j]);
            entry[id][j]=v<0||!viable[x][j]?no:v;
        }
    }
    if(cin>>a)throw runtime_error("trailing input");
}

void improve(int id){
    int p=id/128,x=id/8%16;
    for(int e=0;e<3;e++)if(min(e,1)==p)for(int i=0;i<n;i++){
        auto &c=finish[e][x][i];
        int v=no;
        for(int j=0;j<n&&v<c.cost;j++)if(entry[id][j]!=no)
            v=max(v,entry[id][j]-edge[e][i][j]);
        if(v<c.cost)c={v,id};
    }
}

int offer;
int charge(int x,int b){
 int a=x>>3,e=(x>>2)==2,t=(x>>1)==7,u=x==15;
 switch(offer){
 case 1: return 744-338*a-145*e;
 case 2: return 720-275*a-112*e;
 case 5: return 720-275*a-300*e+300*(t-u);
 case 6: return 714-272*a-112*e+10*t+75*(x==13&&b);
 case 7: return 720-285*a-240*e-45*t+85*u;
 case 19:return 720-245*a-238*e-167*(u&&!b);
 case 20:return 720+168*a-958*e-387*t-56*u;
 }
 throw runtime_error("offer");
}

struct Fact {int key,fee;};
struct Proof {int id,span; vector<Fact> list;};
struct Fire {int key,fee; uint64_t label;};
int cash[cap][W], width;
Fire prevMove[cap][W];
unordered_map<unsigned,vector<Proof>> cache[16];
int visits, made, deepest, limit;
long long slots, issues, stops;
ofstream out;

template<typename T> void write(T v){
    out.write(reinterpret_cast<const char*>(&v),sizeof(v));
}
int available(int d,int key){
    return cash[d-key/W][key%W];
}
void merge(vector<Fact> &l,Fact v){
    for(auto& r:l)if(r.key==v.key){r.fee=max(r.fee,v.fee);return;}
    l.push_back(v);
}
uint64_t encode(const Move& m,int i){
    if(m.label==0)return i;
    if(m.label<394)return m.label;
    return m.label+(uint64_t(i)<<9);
}

void emitFires(vector<Fire>& fire){
    // Canonicalize the order. An interrupted STEEP run can reconstruct
    // all fee fields even though its internal search order is gone.
    if(offer==1)sort(fire.begin(),fire.end(),[](const Fire& a,const Fire& b){
        return a.label<b.label;
    });
    write(uint16_t(fire.size()));
    for(auto a:fire){
        if(a.fee< -32768||a.fee>32767)throw runtime_error("fee");
        write(a.label);
        write(int16_t(a.fee));
    }
}

void remember(vector<Proof>& v,const Proof& q){
    if(int(v.size())<width)v.push_back(q);
    else v[(q.id/7)%width]=q;
}

Proof prove(int d,unsigned pre,int x,int debt){
    if(d+1>=cap||++visits>limit)throw runtime_error("search bound");
    deepest=max(deepest,d);
    auto &bank=cache[x];
    if(d)for(int a=0;a<=min(27,d);a++){
        auto it=bank.find((pre&low(a))+(1<<a));
        if(it==bank.end())continue;
        for(auto &q:it->second){
            bool ok=true;
            for(auto r:q.list)if(available(d,r.key)<r.fee+debt){ok=false;break;}
            if(ok)return q;
        }
    }
    int s=d+1,flag=x>>3,cost[2]={charge(x,0),charge(x,1)};
    unsigned bits=2*pre+flag;
    auto& next=cash[s];
    auto& back=prevMove[s];
    fill_n(next,W,no);
    int best[2]={no,no},winner[2]={},profit[2]={no,no},child[2]={};
    Fire leaf[2]={};
    for(int k=3;k<=min(s,28);k++){
        auto it=moves.find((1<<k)+(bits&low(k)));
        if(it==moves.end())continue;
        for(const auto& m:it->second)for(int p:{0,1}){
            if(m.side>=0&&m.side!=p)continue;
            int i=n*p+m.src;
            int v=cash[s-k][i];
            if(v==no)continue;
            int gain=200*m.gain, dst=m.dst, e=p?0:1+flag, key=(k-1)*W+i;
            int val=v+gain;
            for(int b:{0,1}){
                Cut end=finish[e][(2*x+b)&15][dst];
                int z=val-debt-cost[b]-end.cost;
                if(z>profit[b]){
                    profit[b]=z;
                    child[b]=-1-end.id;
                    leaf[b]={key,cost[b]+end.cost-gain,encode(m,i)};
                }
            }
            if(val+spread[e][dst][winner[p]]<=best[p])continue;
            if(val>best[p]){best[p]=val;winner[p]=dst;}
            for(int j=0;j<n;j++){
                int a=(1-p)*n+j, extra=edge[e][dst][j];
                if(extra!=no&&val+extra>next[a]){
                    next[a]=val+extra;
                    back[a]={key,gain+extra,encode(m,i)};
                }
            }
        }
    }
    vector<Fact> need;
    vector<Fire> fire;
    auto add=[&](Fire a){
        for(auto& f:fire)if(f.label==a.label){
            if(f.key!=a.key)throw runtime_error("label");
            f.fee=max(f.fee,a.fee);
            return;
        }
        fire.push_back(a);
    };
    int span=0;
    for(int b:{0,1}){
        if(profit[b]>=0){add(leaf[b]);stops++;continue;}
        auto sub=prove(s,bits,(2*x+b)&15,debt+cost[b]);
        child[b]=sub.id;
        span=max(span,sub.span-1);
        for(auto r:sub.list){
            if(r.key>=W)merge(need,{r.key-W,r.fee+cost[b]});
            else{
                auto a=back[r.key];
                add({a.key,r.fee+cost[b]-a.fee,a.label});
            }
        }
    }
    // When several proposals draw on the same deposit, use a single fee
    // for every copy so that bitwise OR will not increase it in Lean.
    for(auto f:fire)merge(need,{f.key,f.fee});
    for(auto& a:fire)for(auto f:need)if(a.key==f.key){a.fee=f.fee;break;}
    int worst=10000000,locus=0;
    for(int t=0;t<int(need.size());t++){
        auto a=need[t];
        span=max(span,a.key/W);
        if(span>d)throw runtime_error("past");
        int z=available(d,a.key)-debt-a.fee;
        if(z<0)throw runtime_error("funds");
        if(z<worst){worst=z;locus=t;}
    }
    if(need.empty()||fire.size()>=2048)throw runtime_error("count");
    swap(need[0],need[locus]);
    if(out.is_open()){
        uint64_t head=x+16*span+(uint64_t(pre&low(span))<<9);
        write(head);
        write(int32_t(child[0]));
        write(int32_t(child[1]));
        emitFires(fire);
    }
    slots+=need.size();
    issues+=fire.size();
    Proof q={made++,span,std::move(need)};
    if(d){
        auto& v=bank[(pre&low(span))+(1<<span)];
        remember(v,q);
    }
    return q;
}

void startRow(int id){
    int p=id/128;
    fill_n(cash[0],W,no);
    copy_n(entry[id],n,cash[0]+p*n);
}

void setRow(int id,const vector<Fact>& requirements){
    int p=id/128;
    auto& a=entry[id];
    fill_n(a,n,no);
    a[0]=-20000;
    for(auto r:requirements){
        if(r.key/n!=p)throw runtime_error("root");
        a[r.key%n]=max(a[r.key%n],r.fee);
    }
    for(int j=0;j<n;j++)if(a[j]>cash[0][p*n+j])throw runtime_error("start");
    improve(id);
}

#include "strip_flex_reduce.hpp"
#include "strip_flex_resume.hpp"

int search(int count,istream* src=nullptr,int len=0){
    int ids[256];
    for(auto& phase:finish)for(auto& row:phase)for(auto& t:row)t={10000000,-1};
    for(int id=0;id<256;id++)improve(id);
    for(auto& bank:cache)bank.clear();
    made=visits=deepest=issues=stops=slots=0;
    int start=src?Resume::prefix(*src,len,count,ids):0;
    for(int id=start;id<count;id++){
        startRow(id);
        auto root=prove(0,0,id/8%16,0);
        ids[id]=root.id;
        setRow(id,root.list);
        if(out.is_open()&&offer==1)out.flush();
        if(id%8==7||id+1==count)
            cerr<<id+1<<" roots, "<<made<<" instructions, "<<visits<<" visits, "
                <<issues<<" deposits, "<<slots<<" requests, "<<stops<<" stops, depth "
                <<deepest<<"\n";
    }
    if(out.is_open()){
        write(UINT64_MAX);
        write(int32_t(offer));
        write(int32_t(count));
        for(int id=0;id<count;id++)write(int32_t(ids[id]));
        for(auto& row:entry)for(int v:row)write(int32_t(v));
    }
    return made;
}

}
int main(int argc,char**argv){
    try{
        if(argc==8&&string(argv[1])=="--resume-steep"){
            // --resume-steep menu previous records target_roots visit_limit new
            ios::sync_with_stdio(false);
            cin.tie(nullptr);
            prepare(argv[2]);
            offer=1;width=64;limit=stoi(argv[6]);
            int len=stoi(argv[4]),count=stoi(argv[5]);
            if(len<1||len>100000000||count<1||count>256||limit<1||
               limit>200000000||filesystem::exists(argv[7])||filesystem::is_symlink(argv[7]))
                throw runtime_error("resume arguments");
            ifstream src(argv[3],ios::binary);
            if(!src)throw runtime_error("resume input");
            out.exceptions(ios::badbit|ios::failbit);
            out.open(argv[7],ios::binary);
            search(count,&src,len);
            out.close();
            return 0;
        }
        if(argc==6&&string(argv[1])=="--trim"){
            ios::sync_with_stdio(false);
            cin.tie(nullptr);
            prepare(argv[2]);
            return Trim::shrink(argv[3],argv[4],stoi(argv[5]));
        }
        if(argc!=8&&argc!=9)throw runtime_error(
            "arguments: menu offer width visit_limit passes roots output [initial_table]");
        ios::sync_with_stdio(false);
        cin.tie(nullptr);
        prepare(argv[1]);
        offer=stoi(argv[2]);width=stoi(argv[3]);limit=stoi(argv[4]);
        int passes=stoi(argv[5]),count=stoi(argv[6]);
        if(count<1||count>256||width<1||passes<1)throw runtime_error("ranges");
        if(argc==9){
            ifstream f(argv[8],ios::binary);
            if(!f.read(reinterpret_cast<char*>(entry),sizeof(entry)))throw runtime_error("table");
            for(auto& row:entry)for(int v:row)
                if(v!=no&&(v< -32768||v>32767))throw runtime_error("table fee");
        }
        for(int t=1;t<=passes;t++){
            if(t==passes&&string(argv[7])!="-"){
                out.exceptions(ios::badbit|ios::failbit);
                out.open(argv[7],ios::binary);
            }
            search(count);
        }
        if(out.is_open())out.close();
    }catch(const exception& e){
        cerr<<"Search stopped at "<<visits<<" visits, depth "<<deepest<<", "<<e.what()<<"\n";
        return 1;
    }
}
