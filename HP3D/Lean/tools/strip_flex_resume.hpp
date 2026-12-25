// Continue a one-pass STEEP search at a complete group of roots.
// The input may end in an incomplete instruction after that boundary.
// The final independent checker still reads and verifies every record.
namespace Resume {
using Trim::readOne;

vector<int> references(istream& src,int len){
    vector<int> refs(len,0);
    for(int i=0;i<len;i++){
        uint64_t h=readOne<uint64_t>(src);
        if(h>=(1ull<<36)||((h>>4)%32)>27)throw runtime_error("short history");
        for(int b=0;b<2;b++){
            int j=readOne<int32_t>(src);
            if(j< -256||j>=i)throw runtime_error("bad child");
            if(j>=0)refs[j]++;
        }
        int n=readOne<uint16_t>(src);
        if(n>=2048)throw runtime_error("large record");
        src.seekg(n*10,ios::cur);
    }
    src.clear();src.seekg(0);
    return refs;
}

int prefix(istream& src,int len,int count,int* ids){
    auto refs=references(src,len);
    // Every recursive call that emitted a new record has a parent in
    // the same completed prefix. Depth-zero calls never enter the cache.
    int roots=int(std::count(refs.begin(),refs.end(),0));
    if(roots>count||!roots||refs.back()!=0)throw runtime_error("root boundary");
    Trim::reverseMenu();
    unordered_map<int,vector<Fact>> pending;
    vector<int> field(W*28,no),keys;
    auto add=[&](int k,int v){
        if(field.at(k)==no)keys.push_back(k);
        if(v< -1000000||v>1000000)throw runtime_error("request size");
        field[k]=max(field[k],v);
    };
    int id=0;
    for(int i=0;i<len;i++){
        auto h=readOne<uint64_t>(src);
        int x=h%16,span=(h>>4)%32,past=h>>9;
        if(past>low(span))throw runtime_error("history overflow");
        write(h);
        for(int b:{0,1}){
            int j=readOne<int32_t>(src);
            write(int32_t(j));
            if(j<0){stops++;continue;}
            for(auto f:pending.at(j))
                if(f.key>=W)add(f.key-W,f.fee+charge(x,b));
            if(!--refs[j])pending.erase(j);
        }
        int nfire=readOne<uint16_t>(src);
        vector<Fire> fires;
        for(int c=0;c<nfire;c++){
            auto label=readOne<uint64_t>(src);
            int fee=readOne<int16_t>(src);
            auto& t=Trim::byLabel.at(label);
            auto a=t.table.at((1u<<t.k)+((2*past+x/8)&low(t.k)));
            int key=W*a.age+a.src;
            add(key,fee);
            fires.push_back({key,fee,label});
        }
        emitFires(fires);
        vector<Fact> list;
        list.reserve(keys.size());
        for(int k:keys){
            if(k/W>span)throw runtime_error("short suffix");
            list.push_back({k,field[k]});field[k]=no;
        }
        keys.clear();
        if(list.empty())throw runtime_error("empty predecessor");
        slots+=list.size();issues+=nfire;
        if(refs[i]){
            remember(cache[x][past+(1<<span)],Proof{i,span,list});
            pending.emplace(i,std::move(list));
        }else{
            if(span||x!=id/8%16)throw runtime_error("wrong boundary");
            startRow(id);
            setRow(id,list);
            ids[id++]=i;
        }
    }
    Trim::byLabel.clear();
    made=len;
    // Each non-root record is one non-cached recursive visit. Counting
    // child edges also counts the visits that returned cached results.
    visits=2*made+id-int(stops);
    cerr<<"Restored "<<id<<" roots, "<<made<<" records and "<<visits<<" visits\n";
    return id;
}
} // namespace Resume
