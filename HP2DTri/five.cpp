// Five eighths for every finite HP string. See FIVE.md.
#define HP_FIVE_EIGHTHS
#include "finite.cpp"
#include "frontier.hpp"
#include <fstream>
#include "component.hpp"

namespace five {

const frontier::Graph graph;
const int nclasses=int(graph.edges.size());
using Column=vector<int8_t>;
using Forward=vector<pair<int,int>>;
constexpr int absent=-120;
array<vector<Column>,2> suffix[71];
map<string,int> extras;
long long portTests=0,frontTests=0,wideTests=0;
int limitMargin=10000;

int scoreFront(const string& w) {
    vector<int> a(nclasses),b(nclasses);
    for (int i=0;i<nclasses;i++) a[i]=graph.final[i]?0:-1;
    for (auto it=w.rbegin();it!=w.rend();it++) {
        int k=trit(*it);
        for (int i=0;i<nclasses;i++) {
            int value=-1;
            for (auto e:graph.edges[i][k])
                if (a[e.to]>=0) value=max(value,a[e.to]+e.value);
            b[i]=value;
        }
        a.swap(b);
    }
    return a[graph.cls[0]];
}

void direct(const string& w) {
    int s=stripScore(w),u=upper(w);
    if (8*s<5*u) {
        ++portTests;
        u=min(u,component::portBound(w));
    }
    if (8*s<5*u) {
        ++frontTests;
        s=max({s,scoreFront(w),scoreFront(string(w.rbegin(),w.rend()))});
    }
    if (8*s<5*u) {
        ++wideTests;
        if (extras.contains(w)) s=max(s,extras.at(w));
    }
    if (8*s<5*u) {
        cerr<<"Uncovered "<<w<<" score "<<s<<" upper "<<u<<endl;
        abort();
    }
    limitMargin=min(limitMargin,8*s-5*u);
}

bool lower(const Column& a,const Column& b) {
    for (int i=0;i<nclasses;i++) if (a[i]>b[i]) return false;
    return true;
}

// Read a still unknown prefix left to right, which means prepending
// flags to a reversed word in the frontier graph.
void extendFront(int j) {
    for (int x=0;x<3;x++) for (int p=0;p<=1;p++)
        for (const auto& a:suffix[j-1][p]) {
            int charge=5*(4-(x==0 && p)-(x==2))-5*(j==1 && x!=0);
            Column b(nclasses,absent);
            for (int i=0;i<nclasses;i++) {
                int best=absent;
                for (auto e:graph.edges[i][x]) if (a[e.to]!=absent)
                    best=max(best,int(a[e.to])+16*e.value-charge);
                if (best>=-66) b[i]=min(96,best);
            }
            auto& list=suffix[j][x!=0];
            if (any_of(list.begin(),list.end(),[&](auto& v){return lower(v,b);}))
                continue;
            erase_if(list,[&](auto& v){return lower(b,v);});
            list.push_back(std::move(b));
        }
    for (auto& list:suffix[j]) {
        assert(!list.empty());
        sort(list.begin(),list.end(),[](auto& a,auto& b){return a[0]<b[0];});
    }
}

// Use only the frontier graph when the profiles already suffice.
void buildFront() {
    Column base;
    for (bool ok:graph.final) base.push_back(ok?0:absent);
    suffix[0][1].push_back(base);
    int least=10000;
    for (int j=1;j<=70;j++) {
        extendFront(j);
        if (j>=64) {
            for (int p=0;p<=1;p++) for (auto& a:suffix[j][p])
                least=min(least,int(a[graph.cls[0]])+5*p);
            suffix[j-1]={};
        }
    }
    assert(least>=35);
    cout<<"N = 64..70, minimum "<<least<<" (required 35)"<<endl;
}

// Exact forward offers on the reversal of a known suffix.
Forward append(const Forward& a,int k) {
    static vector<int> value(nclasses,-1);
    Forward b;
    for (auto [i,v]:a) for (auto e:graph.edges[i][k]) {
        if (value[e.to]<0) b.emplace_back(e.to,0);
        value[e.to]=max(value[e.to],v+16*e.value);
    }
    for (auto& [i,v]:b) {
        v=value[i];
        value[i]=-1;
    }
    sort(b.begin(),b.end(),[](auto& x,auto& y){return x.second>y.second;});
    return b;
}
map<string,Forward> cache;
const Forward& known(const string& w) {
    if (w.empty()) return cache[""]={{graph.cls[0],0}};
    if (!cache.contains(w)) cache[w]=append(known(w.substr(1)),trit(w[0]));
    return cache.at(w);
}

bool certifies(const Forward& a,int cut,bool p,const string& w) {
    int target=35-5*(w.back()!='0')+cost(p,w);
    target+=16*int(count_if(w.begin(),w.end(),[](char c){return c!='0';}));
    const auto& list=suffix[cut][p];
    assert(!list.empty());
    for (const auto& v:list) {
        bool found=false;
        for (auto [i,y]:a)
            if (v[i]!=absent && y+v[i]>=target) {
                found=true;
                break;
            }
        if (!found) return false;
    }
    return true;
}

struct Check {
    int k;
    array<vector<Seed>,54> seeds;
    vector<Layer> layers;
    long long visited=0, pruned=0,second=0;
    int maxNodes=0;
    explicit Check(int size):k(size),layers(102) {
        for (int z=power(k);z<2*power(k);z++) {
            string w=word(z);
            int u=key(w[k-4]!='0',w.substr(k-3));
            Profile a=seed(w);
            seeds[u].push_back({a,w.substr(0,k-3)});
            insertMinimal(layers[k-3][u],a);
        }
    }

    // All continuations have a fixed suffix w here. At cut j we can forget
    // the whole family if each minimal prefix has a paying coordinate.
    void refine(int j,bool prev,const string& w,const Finish& b,const Forward& a1) {
        ++visited;
        int u=key(prev,w.substr(0,3));
        int target=35-5*(w.back()!='0')+cost(prev,w);
        auto& group=layers[j][u];
        assert(!group.empty());
        if (all_of(group.begin(),group.end(),[&](const Profile& a){return enough(a,b,target);})) {
            ++pruned;
            return;
        }
        if (certifies(a1,j,prev,w)) {
            ++second;
            return;
        }
        if (j==k-3) {
            for (auto& a:seeds[u])
                if (!enough(a.a,b,target)) direct(a.prefix+w);
            return;
        }
        for (int i=0;i<3;i++) if ((i!=0)==prev) {
            char x=letters[i];
            Finish f=prepend(x,w,b);
            Forward next=append(a1,i);
            for (bool q:{false,true}) refine(j-1,q,x+w,f,next);
        }
    }

    void run(int stop) {
        auto t=suffixes(k);
        long long initial=explicitCount;
        for (int j=k-3;j<=stop-k;j++) {
            if (j>k-3) extend(layers[j-1],layers[j]);
            int nodes=0;
            for (auto& g:layers[j]) nodes+=int(g.size());
            maxNodes=max(nodes,maxNodes);
            int n=j+k;
            if (n<2*k+1) continue;
            long long before=explicitCount;
            for (int z=power(k);z<2*power(k);z++) {
                Finish b;
                for (int i=0;i<4;i++) {
                    int v=power(k-i);
                    auto& a=t[v+z%v];
                    copy(a.begin(),a.end(),b.begin()+i*D);
                }
                string w=word(z);
                for (bool p:{false,true}) refine(j,p,w,b,known(w));
            }
            if (n%10==0 || n==stop || n==2*k+1)
                cout<<"N = "<<n<<", "<<nodes<<" profiles, "
                    <<explicitCount-before<<" direct checks"<<endl;

        }
        cout<<"N = "<<2*k+1<<".."<<stop<<", "<<visited<<" suffix tests, "
            <<pruned<<" strip discharges, "<<second<<" frontier discharges, "<<explicitCount-initial
            <<" direct checks, peak "<<maxNodes<<" profiles per layer"<<endl;
    }
};


} // namespace five

int main(int argc,char** argv) {
    assert(argc==2);
    readCatalog();
    ifstream records(argv[1]);
    string flags;
    int value;
    while (records>>flags>>value) five::extras[flags]=value;
    assert(records.eof());
    five::buildFront();
    for (int n=1;n<=12;n++)
        for (int z=power(n);z<2*power(n);z++) five::direct(word(z));
    five::Check(6).run(18);
    five::Check(9).run(63);
    cout<<explicitCount<<" concrete words, "<<five::portTests<<" port tests, "
        <<five::frontTests<<" frontier tests, "<<five::wideTests<<" wide tests"<<endl;
    cout<<"Verified N = 1..70, minimum direct margin "<<five::limitMargin<<endl;
}
