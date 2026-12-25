// Optional shrinking pass on a complete candidate. Reuses the search menu,
// never the physical verifier. Every result needs independent replay.
namespace Trim {
template<class T> T readOne(istream &f){
    T v;
    if(!f.read(reinterpret_cast<char*>(&v),sizeof(v)))throw runtime_error("short input");
    return v;
}
struct Action {int age,src,dst,gain;};
struct Options {int k=0;unordered_map<unsigned,Action> table;};
unordered_map<uint64_t,Options> byLabel;
void reverseMenu(){
    for(auto& kv:moves)for(auto m:kv.second)for(int p:{0,1}){
        if(m.side>=0&&p!=m.side)continue;
        int i=p*n+m.src;
        auto& a=byLabel[encode(m,i)];
        if(a.k&&a.k!=m.k)throw runtime_error("ambiguous label");
        a.k=m.k;
        a.table[kv.first]={m.k-1,i,m.dst,200*m.gain};
    }
}
struct Bid {
    uint64_t code;
    int key,dst,gain,capFee,fee=no;
    int minFee(Fact r,int x)const{
        int p=(key/n)%2;
        if(p==r.key/n)return -no;
        int v=edge[p?0:1+x][dst][r.key%n];
        return v==no?-no:r.fee-gain-v;
    }
};

struct Ref {int a,b;};
vector<Ref> links;
vector<int> users;
array<int,256> roots;
int prices[256][n];
void load(istream& in){
    while(readOne<uint64_t>(in)!=UINT64_MAX){
        if(users.size()>=100000000)throw runtime_error("too many records");
        int i=int(users.size());
        for(int b=0;b<2;b++){
            int id=readOne<int32_t>(in);
            if(id< -256||id>=i)throw runtime_error("bad reference");
            if(id>=0)users[id]++;
        }
        users.push_back(0);
        in.seekg(10*readOne<uint16_t>(in),ios::cur);
    }
    offer=readOne<int32_t>(in);
    if(readOne<int32_t>(in)!=256)throw runtime_error("not complete");
    for(int& v:roots){
        v=readOne<int32_t>(in);
        if(v<0||v>=int(users.size()))throw runtime_error("unknown root");
        users[v]++;
    }
    if(!in.read(reinterpret_cast<char*>(entry),sizeof(entry)))throw runtime_error("price table");
    for(auto& row:entry)for(int v:row)
        if(v!=no&&(v< -32768||v>32767))throw runtime_error("initial fee");
    if(in.peek()!=EOF)throw runtime_error("trailing data");
    in.clear();in.seekg(0);
}

struct State {int id,span;vector<Fact> needs;};
using Ptr=shared_ptr<State>;
unordered_map<int,Ptr> live;
unordered_map<uint64_t,vector<Ptr>> old;
int amount[W*28],young[W];
vector<int> keys;
void deposit(int k,int r){
    if(amount[k]==no)keys.push_back(k);
    amount[k]=max(amount[k],r);
}
void compress(istream& in, int maxSpan){
    fill_n(amount,W*28,no);fill_n(young,W,no);
    vector<Bid> bids;
    vector<Fact> fresh;
    long long retained=0,dropped=0;
    for(int i=0;i<int(users.size());i++){
        auto h=readOne<uint64_t>(in);
        if(h>=(1ull<<36)||((h>>4)%32)>27)throw runtime_error("history");
        int x=h%16,flag=x/8,span=0;
        unsigned past=h>>9,bits=2*past+flag;
        int child[2];
        for(int b:{0,1}){
            int v=readOne<int32_t>(in),priceNow=charge(x,b);
            child[b]=v;
            if(v>=0){
                auto& q=*live.at(v);
                child[b]=q.id;span=max(span,q.span-1);
                for(auto f:q.needs){
                    if(f.key>=W)deposit(f.key-W,f.fee+priceNow);
                    else young[f.key]=max(young[f.key],f.fee+priceNow);
                }
                if(!--users[v])live.erase(v);
            }else{
                int id=-1-v;
                for(int j=0;j<n;j++)if(entry[id][j]!=no){
                    int k=id/128*n+j;
                    young[k]=max(young[k],entry[id][j]+priceNow);
                }
            }
        }
        for(int j=0;j<W;j++)if(young[j]!=no){
            fresh.push_back({j,young[j]});young[j]=no;
        }
        int count=readOne<uint16_t>(in);
        if(count>=2048)throw runtime_error("too many bids");
        for(int j=0;j<count;j++){
            uint64_t code=readOne<uint64_t>(in);
            int fee=readOne<int16_t>(in);
            auto& t=byLabel.at(code);
            auto a=t.table.at((1u<<t.k)+(bits&low(t.k)));
            int k=W*a.age+a.src;
            bids.push_back({code,k,a.dst,a.gain,max(amount[k],fee)});
        }
        // Each bid has a fixed ceiling already supported by the input.
        // Pay as many open demands as possible. Break ties by preferring
        // a key used for waiting already, then a shorter required history.
        while(!fresh.empty()){
            int win=-1,best=0;
            for(int j=0;j<count;j++)if(bids[j].fee==no){
                auto& b=bids[j];
                int score=0;
                for(auto r:fresh)score+=b.minFee(r,flag)<=b.capFee;
                if(!score)continue;
                score=score*64+32*(amount[b.key]!=no)+27-b.key/W;
                if(score>best){best=score;win=j;}
            }
            if(win<0)throw runtime_error("no payment");
            auto& b=bids[win];
            int rem=0;
            for(auto r:fresh){
                int f=b.minFee(r,flag);
                if(f<=b.capFee)b.fee=max(b.fee,max(-32768,f));
                else fresh[rem++]=r;
            }
            fresh.resize(rem);
            deposit(b.key,b.fee);
        }
        for(int k:keys)span=max(span,k/W);
        if(span>int((h>>4)%32)||keys.empty())throw runtime_error("span");
        // A certificate on a shorter suffix with a subset of our demands
        // and smaller or equal fees can replace this entire branch.
        Ptr cur;
        auto header=[&](int a){return uint64_t(x+16*a)+(uint64_t(past&low(a))<<9);};
        for(int j=0;j<=min(span,maxSpan)&&!cur;j++){
            auto t=old.find(header(j));
            if(t==old.end())continue;
            for(auto& r:t->second){
                if(r->needs.size()>keys.size())continue;
                bool good=true;
                for(auto f:r->needs)if(amount[f.key]<f.fee){good=false;break;}
                if(good){cur=r;break;}
            }
        }
        if(!cur){
            cur=make_shared<State>();
            cur->id=int(links.size());cur->span=span;
            cur->needs.reserve(keys.size());
            for(int k:keys)cur->needs.push_back({k,amount[k]});
            if(span<=maxSpan){
                auto& vec=old[header(span)];
                if(vec.size()<24)vec.push_back(cur);
                else vec[(i/7)%24]=cur;
            }
            links.push_back({child[0],child[1]});
            write(header(span));write(int32_t(child[0]));write(int32_t(child[1]));
            int num=0;
            for(auto b:bids)num+=b.fee!=no;
            write(uint16_t(num));
            for(auto b:bids)if(b.fee!=no){
                if(amount[b.key]>32767)throw runtime_error("high fee");
                write(b.code);write(int16_t(amount[b.key]));
            }
            retained+=num;dropped+=count-num;
        }
        if(users[i])live.emplace(i,cur);
        for(int k:keys)amount[k]=no;
        keys.clear();bids.clear();
    }
    for(int j=0;j<256;j++){
        auto& q=*live.at(roots[j]);
        roots[j]=q.id;
        fill_n(prices[j],n,no);prices[j][0]=-20000;
        for(auto f:q.needs){
            int t=f.key%n;
            if(f.key/n!=j/128||f.fee>entry[j][t])throw runtime_error("root payment");
            prices[j][t]=max(prices[j][t],f.fee);
        }
    }
    cerr<<"input "<<users.size()<<" retained "<<links.size()<<" instructions "<<retained
        <<" deposits, dropped "<<dropped<<" redundant deposits\n";
}
// Mark just the instructions reachable from the 256 roots and renumber
// in their original topological order. Use the new fees at the entries.
void prune(istream& tmp){
    vector<int> pos(links.size(),-1);
    for(int i:roots)pos[i]=0;
    for(int i=int(pos.size());i-->0;)if(pos[i]>=0)
        for(int c:{links[i].a,links[i].b})if(c>=0)pos[c]=0;
    int k=0;
    auto rename=[&](int i){return int32_t(i<0?i:pos[i]);};
    for(int i=0;i<int(pos.size());i++){
        auto h=readOne<uint64_t>(tmp);
        readOne<int32_t>(tmp);readOne<int32_t>(tmp);
        auto num=readOne<uint16_t>(tmp);
        if(pos[i]<0){tmp.seekg(10*num,ios::cur);continue;}
        pos[i]=k++;
        write(h);write(rename(links[i].a));write(rename(links[i].b));write(num);
        for(int j=0;j<num;j++){
            write(readOne<uint64_t>(tmp));write(readOne<int16_t>(tmp));
        }
    }
    write(UINT64_MAX);write(int32_t(offer));write(int32_t(256));
    for(int i:roots)write(rename(i));
    out.write(reinterpret_cast<const char*>(prices),sizeof(prices));
    cerr<<"reachable "<<k<<"\n";
}
int shrink(const string& input,const string& file,int maxSpan){
    if(input==file||input==file+".stage"||maxSpan<0||maxSpan>27)
        throw runtime_error("trim arguments");
    ifstream src(input,ios::binary);
    load(src);reverseMenu();moves.clear();
    out.exceptions(ios::badbit|ios::failbit);
    auto mid=file+".stage";
    out.open(mid,ios::binary);
    compress(src,maxSpan);
    out.close();
    ifstream tmp(mid,ios::binary);
    out.open(file,ios::binary);
    prune(tmp);
    out.close();
    tmp.close();
    remove(mid.c_str());
    return 0;
}
} // namespace Trim
