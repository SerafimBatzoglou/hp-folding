// Check the ordinary-row proof without calling the search recurrence.
// Reconstruct each node's requests. The charge here uses 01, as in Lean.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using namespace std;
constexpr int N=175,W=2*N;
using Pay=long long;
struct Req { int key; Pay fee; };
struct Node {
    int x,sub[2],height=0,span=0,depth=-1,users=0;
    unsigned past=0;
    vector<Req> use,need;
};
struct Shape {int k,id;vector<int> masks;};
Shape rows[N];
int val[3][N][N],base[W];
vector<Node> proof;
int roots[256];
int first=0;
vector<bool> detailed;
ofstream dump;
void record(int id,const Node& a){
    if(!dump.is_open())return;
    dump<<id<<" "<<a.x<<" "<<a.height<<" "<<a.span<<" "<<a.past;
    auto ticket=[&](Req r){
        int age=r.key/W, row=r.key%W;
        dump<<" "<<age<<" "<<row<<" "<<r.fee+200*(base[row]+age)+1340*(a.x>>3);
    };
    if(id<0||detailed.empty()||detailed.at(id))for(auto r:a.need)ticket(r);
    if(id<0)ticket({N*((-1-id)/128),-20000});
    dump<<"\n";
}
long long issued=0,requested=0,checked=0,stops=0,tight=0;
void require(bool b,const char* s){if(!b)throw runtime_error(s);}
int read(istream& f,int a,int b){
    int i;
    require(bool(f>>i)&&a<=i&&i<=b,"syntax");
    return i;
}
void eof(istream &f){string s;require(!(f>>s)&&f.eof(),"trailing characters");}
unsigned mask(int k){return (1u<<k)-1;}
void geometry(istream& f){
    for(auto &a:rows){
        a.id=read(f,0,722);
        a.k=read(f,3,24);
        int n=read(f,1,65536);
        for(int i=0;i<n;i++)a.masks.push_back(read(f,0,mask(a.k-1)));
        require(is_sorted(a.masks.begin(),a.masks.end()),"mask order");
    }
    require(rows[0].id==0,"bare row");
    for(auto &q:val)for(auto &i:q)for(int &j:i)j=read(f,-1,96);
    for(int r=0;r<W;r++){
        base[r]=val[r<N?0:2][0][r%N];
        require(base[r]>=0,"meter");
    }
    eof(f);
}
void load(istream& f){
    for(;;){
        int x=read(f,-1,15);
        if(x<0)break;
        Node a;
        a.x=x;
        for(int b=0;b<2;b++){
            int t=a.sub[b]=read(f,-256,int(proof.size())-1);
            int y=(2*x+b)%16;
            if(t<0){
                require(((-1-t)/8)%16==y,"wrong restart");
                stops++;
            }else{
                Node &child=proof[t];
                child.users++;
                require(child.x==y,"wrong next window");
                a.height=max(a.height,child.height);
                a.span=max(a.span,child.span-1);
            }
        }
        a.height++;
        int m=read(f,0,W);
        issued+=m;
        for(int i=0;i<m;i++){
            int r=read(f,0,W-1),age=rows[r%N].k-1;
            Pay z=read(f,-1000000,1000000);
            // Eliminate the prepaid part of the row, charge the age,
            // and transfer the run adjustment from 10 to 01.
            a.use.push_back({r,z-200*(base[r]+age)-1340*(x>>3)});
            a.span=max(a.span,age);
        }
        proof.push_back(std::move(a));
    }
    for(int id=0;id<256;id++){
        int i=roots[id]=read(f,0,int(proof.size())-1);
        require(proof[i].x==id/8%16&&proof[i].span==0,"root window or history");
        proof[i].depth=0;
        proof[i].users++;
    }
    eof(f);
}
// All parents of a node must agree on the part of history it reads.
void histories(){
    for(int i=int(proof.size())-1;i>=0;i--){
        Node &a=proof[i];
        require(a.depth>=a.span,"missing history");
        for(int t:a.sub)if(t>=0){
            Node &b=proof[t];
            unsigned p=(a.past*2+a.x/8)&mask(b.span);
            if(b.depth>=0)require(p==b.past,"conflicting parents");
            b.past=p;b.depth=a.depth+1;
        }
        for(auto r:a.use){
            auto &v=rows[r.key%N];
            require(binary_search(v.masks.begin(),v.masks.end(),
                a.past&mask(v.k-1)),"impossible row");
        }
    }
}
Pay charge(int x){
    return 942-1770*(x/8)+1340*(x/4==1)+1530*(x/2==7);
}
void cover(const Node &a,Req r){
    Pay want=charge(a.x)+r.fee;
    checked++;
    for(auto s:a.use){
        int i=s.key,j=r.key;
        if(i/N==j/N)continue;
        int e=(j<N?0:(a.x>=8?2:1));
        int v=val[e][i%N][j%N];
        if(v<0)continue;
        int cross=v-base[j];
        require(cross>=0,"bad geometry");
        int amount=rows[i%N].k+base[i]+cross;
        require(amount<=384,"amount");
        Pay have=s.fee+200*amount;
        if(want<=have){
            tight+=want==have;
            return;
        }
    }
    throw runtime_error("unpaid successor");
}
void replay(){
    vector<Pay> amount(24*W,-1000000000000LL);
    vector<int> touched;
    auto add=[&](int key,Pay v){
        if(amount.at(key)==-1000000000000LL)touched.push_back(key);
        amount[key]=max(amount[key],v);
    };
    for(auto &a:proof){
        for(auto r:a.use)add((rows[r.key%N].k-1)*W+r.key,r.fee);
        for(int t:a.sub)if(t>=0){
            auto &c=proof[t];
            for(auto r:c.need){
                if(r.key<W)cover(a,r);
                else add(r.key-W,charge(a.x)+r.fee);
            }
            if(--c.users==0)vector<Req>().swap(c.need);
        }
        a.need.reserve(touched.size());
        requested+=touched.size();
        for(int t:touched){
            a.need.push_back({t,amount[t]});
            amount[t]=-1000000000000LL;
        }
        touched.clear();
        int id=int(&a-proof.data());
        if(id<first)record(id,a);
    }
    int height=0;
    for(int id=0;id<256;id++){
        auto &q=proof[roots[id]];
        record(-1-id,q);
        height=max(height,q.height);
        for(auto r:q.need)require(r.key/W==0&&r.key/N==id/128,"wrong initial phase");
    }
    for(auto &a:proof)for(int t:a.sub)if(t<0){
        auto &q=proof[roots[-1-t]];
        for(auto r:q.need)cover(a,r);
        cover(a,{N*((-1-t)/128),-20000});
    }
    cout<<"nodes "<<proof.size()<<" depth "<<height<<" rows "<<issued<<" requests "
        <<requested<<" stops "<<stops<<" cover checks "<<checked<<" tight "<<tight<<"\n";
}
}
int main(int argc,char**argv){
    try{
        require(argc==3||argc==5||argc==6,"arguments");
        if(argc>=5){first=stoi(argv[3]);dump.open(argv[4]);require(bool(dump),"cannot write record file");}
        ifstream data(argv[1]),cert(argv[2]);
        geometry(data);load(cert);
        if(argc==6){
            // Always write frame information. Only named nodes need full summaries.
            ifstream ids(argv[5]);
            require(bool(ids),"cannot read index file");
            detailed.resize(proof.size());
            int i;
            while(ids>>i)detailed.at(i)=true;
            require(ids.eof(),"bad index file");
        }
        histories();replay();
        if(dump.is_open()){dump.close();require(bool(dump),"cannot flush record file");}
    }catch(const exception& e){cerr<<"rejected: "<<e.what()<<"\n";return 1;}
}
