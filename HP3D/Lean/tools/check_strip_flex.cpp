// Independent replay with the physical charge (01) and explicit lists of flags.
// Reject every malformed deposit, including those unnecessary for the final bound.
// The Lean kernel is the final verifier.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using namespace std;
constexpr int N=175,W=350,none=-100000000;
int here=-1;
void require(bool b,const char* reason){if(!b)throw runtime_error(reason);}
template<typename T> T take(istream& f){
    T v;
    require(bool(f.read(reinterpret_cast<char*>(&v),sizeof(T))),"short proof");
    return v;
}
int number(istream& f,int l,int u){
    int x;
    require(bool(f>>x)&&l<=x&&x<=u,"geometry");
    return x;
}
void finish(istream& f){
    string s;
    require(!(f>>s)&&f.eof(),"trailing geometry");
}
int mask(int k){return (1<<k)-1;}
struct Path {int bits;int extra[13][3];};
struct Shape {int n; vector<int> masks; vector<Path> paths;};
struct Crossing {int src,dst,age,free,gain;};
Shape shapes[N];
Crossing paths[44];
int meter[W],links[3][N][N];

void setup(istream& geometry,istream& physical){
    for(auto& s:shapes){
        number(geometry,0,722);
        s.n=number(geometry,3,24)-1;
        int count=number(geometry,1,4096);
        for(int i=0;i<count;i++)s.masks.push_back(number(geometry,0,mask(s.n)));
        require(is_sorted(s.masks.begin(),s.masks.end()),"order");
    }
    for(auto& e:links)for(auto& r:e)for(auto& a:r)a=number(geometry,-1,120);
    finish(geometry);
    for(int i=0;i<W;i++){
        meter[i]=links[i<N?0:2][0][i%N]+shapes[i%N].n+1;
        require(meter[i]>=shapes[i%N].n+1,"meter");
    }
    for(int i=0;i<113;i++){
        auto& s=shapes[i];require(s.n<=13,"width");
        for(size_t k=0;k<s.masks.size();k++){
            Path a{};
            a.bits=number(physical,0,mask(s.n));
            for(int j=0;j<s.n;j++)for(int &v:a.extra[j])v=number(physical,0,3);
            s.paths.push_back(a);
        }
    }
    for(auto &a:paths){
        int p=number(physical,0,1),i=number(physical,0,112);
        int j=number(physical,0,112),k=number(physical,0,112);
        a.src=p*N+i;a.dst=p*N+k;
        a.age=number(physical,1,27);
        a.free=number(physical,0,mask(a.age));
        a.gain=links[2*(1-p)][i][j]+links[2*p][j][k];
    }
    finish(physical);
}

struct Frame {int window,span,past;};
Frame unpack(uint64_t a){
    require(a<(1ull<<36),"frame width");
    Frame h={int(a%16),int((a>>4)%32),int(a>>9)};
    require(h.span<=27&&h.past<=mask(h.span),"history");
    return h;
}
struct Fire {int src,dst,age,fee,bonus;};
long long kinds[5]={};
Fire decode(Frame h,uint64_t code,int fee){
    int tag=code%512;
    int src=tag<350?tag:int((code>>9)%512),x=h.window/8;
    if(tag>=350&&tag<394){
        kinds[1]++;
        auto& c=paths[tag-350];
        require(code==uint64_t(tag)&&c.age<=h.span&&
            ((h.past&mask(c.age))&~c.free)==0,"crossing");
        return {c.src,c.dst,c.age,fee,c.gain};
    }
    require(src<W,"row");
    auto& s=shapes[src%N];
    int n=s.n,gain=0,age=n;
    auto accepted=[&](int v){return binary_search(s.masks.begin(),s.masks.end(),v);};
    if(tag<350){
        kinds[0]++;
        require(code<350&&accepted(h.past&mask(n)),"literal");
    }else if(tag==394){
        kinds[2]++;
        require(code<(1ull<<18)&&accepted((h.past>>1)&mask(n)),"exit pair");
        gain=1-(h.past&1)-x;
        age++;
    }else if(tag==395){
        kinds[3]++;
        int i=code>>29,k=(code>>18)%2048;
        require(code<(1ull<<33)&&i<n&&k<int(s.paths.size()),"split slot");
        auto& path=s.paths[k];
        age++;
        int m=0,b=-1;
        for(int j=0,t=age;j<n;j++){
            if(j==i){
                t-=2;b=(h.past>>t)&3;m=2*m+1;
            }else m=2*m+((h.past>>--t)&1);
        }
        require(m==path.bits&&accepted(m),"split word");
        gain=1-b/2-b%2+(b==3?0:path.extra[i][b]);
    }else{
        kinds[4]++;
        require(tag==396&&code<(1ull<<50),"selector");
        age=(code>>18)%32;
        require(age>=n&&age<=27,"arch length");
        int m=0,count=0;
        for(int j=0;j<age;){
            int start=j;
            while(j+1<age&&((code>>(23+j))&1))j++;
            int bit=j==start?(h.past>>(age-1-j))&1:1;
            m=2*m+bit;
            j++;count++;
        }
        require(count==n&&accepted(m),"arch word");
        gain=__builtin_popcount(m)-__builtin_popcount(h.past&mask(age));
    }
    require(age<=h.span,"truncated");
    return {src,src,age,fee,gain};
}

struct Req {int key,fee;};
struct Node {Frame h;int height=0,users=0;vector<Req> need;};
vector<Node> graph;
array<Node,256> entries;
int plan,total,roots[256];
long long checked=0,waiting=0,tight=0,stops=0;
int shift(){
    switch(plan){
        case 1:case 2:return 0;
        case 5:return -300;
        case 6:return -112;
        case 7:return -240;
        case 19:return -238;
        case 20:return -958;
    }
    throw runtime_error("plan");
}
int physical(int w,int b){
    int x=w/8,y=(w/4)%2,z=(w/2)%2,a=w%2;
    int rise=!x&&y, three=x&&y&&z, four=three&&a;
    switch(plan){
        case 1:return 944-338*x-145*(x&&!y);
        case 2:return 920-275*x-112*(x&&!y);
        case 5:return 920-275*x-300*rise+300*(three&&!a);
        case 6:return 914-272*x-112*rise+10*three+75*(x&&y&&!z&&a&&b);
        case 7:return 920-285*x-240*rise-45*three+85*four;
        case 19:return 920-245*x-238*rise-167*(four&&!b);
        case 20:return 920+168*x-958*rise-387*three-56*four;
    }
    throw runtime_error("charge");
}
int offset(int key,int flag){
    int i=key%W;
    return 200*(meter[i]-1-shapes[i%N].n+key/W)+flag*shift();
}
void load(ifstream& f){
    for(here=0;;here++){
        auto c=take<uint64_t>(f);
        if(c==UINT64_MAX)break;
        Node a{};
        a.h=unpack(c);
        for(int b=0;b<2;b++){
            int id=take<int32_t>(f),y=(2*a.h.window+b)%16;
            require(id>=-256&&id<here,"cycle");
            if(id<0){
                require(((-1-id)/8)%16==y,"restart window");
                stops++;
            }else{
                auto& t=graph[id];
                require(t.h.window==y&&t.h.span<=a.h.span+1&&
                    ((2*a.h.past+a.h.window/8)&mask(t.h.span))==t.h.past,"inconsistent suffix");
                a.height=max(a.height,t.height);
                t.users++;
            }
        }
        a.height++;
        int count=take<uint16_t>(f);
        require(count<2048,"large stream");
        f.seekg(10*count,ios::cur);
        graph.push_back(std::move(a));
    }
    plan=take<int32_t>(f);
    total=take<int32_t>(f);
    require(total==256,"incomplete roots");
    for(int i=0;i<total;i++){
        int id=roots[i]=take<int32_t>(f);
        require(id>=0&&id<here,"root id");
        auto& t=graph[id];
        require(t.h.window==(i/8)%16&&t.h.span==0,"wrong root");
        t.users++;
    }
    for(int i=0;i<256;i++){
        auto& a=entries[i];
        a.h={(i/8)%16,0,0};
        for(int j=0;j<N;j++){
            int v=take<int32_t>(f);
            if(!j)require(v>=-20000,"bare");
            if(v!=none){
                require(-32768<=v&&v<=32767,"entry fee");
                a.need.push_back({j+(i/128)*N,v});
            }
        }
    }
    require(f.peek()==EOF,"trailing data");
    f.clear();
    f.seekg(0);
}

void pay(Frame h,const vector<Fire>& from,Req r,int cost){
    int x=h.window/8,y=h.window/4%2;
    int j=r.key;
    int need=cost+r.fee-offset(j,y);
    checked++;
    for(auto f:from){
        if(f.src/N==j/N)continue;
        int e=j<N?0:1+x;
        int reward=links[e][f.dst%N][j%N];
        if(reward<0)continue;
        int at=f.src+W*f.age;
        int v=reward+1+f.age+f.bonus;
        v+=meter[f.src]-1-shapes[f.src%N].n;
        v-=meter[j]-1-shapes[j%N].n;
        require(v>=0&&v<=1024,"meter");
        int have=f.fee-offset(at,x)+200*v;
        if(need<=have){tight+=need==have;return;}
    }
    throw runtime_error("unpaid child");
}

ofstream output;
void record(int i,const Node& a){
    if(!output.is_open())return;
    output.write(reinterpret_cast<const char*>(&i),4);
    auto count=uint16_t(a.need.size());
    output.write(reinterpret_cast<const char*>(&count),2);
    for(auto r:a.need){
        uint16_t k=r.key;
        output.write(reinterpret_cast<const char*>(&k),2);
        output.write(reinterpret_cast<const char*>(&r.fee),4);
    }
}

void replay(ifstream& f,int chunk){
    vector<int> cost(W*28,none);
    vector<int> touched;
    vector<Fire> calls;
    long long count=0;
    int longest=0;
    vector<bool> wanted(graph.size());
    if(chunk){
        for(int i=0;i<total;i++)wanted[roots[i]]=true;
        for(int i=0;i<int(graph.size());i++){
            take<uint64_t>(f);
            for(int b=0;b<2;b++){
                int id=take<int32_t>(f);
                if(id>=0&&id/chunk<i/chunk)wanted[id]=true;
            }
            int n=take<uint16_t>(f);f.seekg(n*10,ios::cur);
        }
        f.seekg(0);
        for(int i=0;i<256;i++)record(-1-i,entries[i]);
    }
    for(here=0;here<int(graph.size());here++){
        auto& a=graph[here];
        Frame h=unpack(take<uint64_t>(f));
        int sub[2]={take<int32_t>(f),take<int32_t>(f)};
        int n=take<uint16_t>(f);
        calls.clear();
        auto add=[&](int key,int value){
            if(cost.at(key)==none)touched.push_back(key);
            cost[key]=max(cost[key],value);
        };
        for(int j=0;j<n;j++){
            auto code=take<uint64_t>(f);
            int fee=take<int16_t>(f);
            auto v=decode(h,code,fee);
            int key=v.src+W*v.age;
            require(cost.at(key)==none||cost[key]==fee,"conflicting duplicates");
            add(key,fee);
            calls.push_back(v);
        }
        for(int b=0;b<2;b++){
            auto& c=sub[b]<0?entries[-1-sub[b]]:graph[sub[b]];
            int d=physical(h.window,b);
            for(auto r:c.need){
                if(r.key<W)pay(h,calls,r,d);
                else{
                    int amt=r.fee-offset(r.key,c.h.window/8)+d;
                    add(r.key-W,amt+offset(r.key-W,h.window/8));
                    waiting++;
                }
            }
            if(sub[b]>=0&&--c.users==0)vector<Req>().swap(c.need);
        }
        a.need.reserve(touched.size());
        count+=touched.size();
        for(int k:touched){
            int v=cost[k]+786432-1200*(k/W);
            require(v>=524288&&v<1048576,"packed range");
            a.need.push_back({k,cost[k]});
            cost[k]=none;
        }
        touched.clear();
        if(wanted[here])record(here,a);
        if(!a.users)vector<Req>().swap(a.need);
    }
    for(int i=0;i<total;i++){
        here=roots[i];
        auto& q=graph[here];
        longest=max(longest,q.height);
        for(auto r:q.need){
            bool ok=false;
            for(auto s:entries[i].need)if(r.key==s.key&&s.fee>=r.fee)ok=true;
            require(ok,"root credit");
        }
    }
    cout<<"plan "<<plan<<" roots "<<total<<" nodes "<<graph.size()<<" depth "<<longest
        <<" stops "<<stops<<" requests "<<count<<" fresh "<<checked<<" waiting "<<waiting
        <<" tight "<<tight<<"\ndeposits (usual, crossing, exit, pair, arch)";
    for(long long v:kinds)cout<<" "<<v;
    cout<<"\n";
}
}
int main(int argc,char**argv){
    try{
        require(argc==4||argc==6,"usage: geometry physical proof [block_size tags]");
        ifstream g(argv[1]),p(argv[2]),f(argv[3],ios::binary);
        setup(g,p);
        load(f);
        int k=0;
        if(argc==6){
            k=stoi(argv[4]);require(0<k&&k<=4096,"block size");
            output.exceptions(ios::badbit|ios::failbit);
            output.open(argv[5],ios::binary);
        }
        replay(f,k);
        if(output.is_open())output.close();
    }catch(const exception& e){
        cerr<<"Rejected at "<<here<<": "<<e.what()<<"\n";
        return 1;
    }
}
