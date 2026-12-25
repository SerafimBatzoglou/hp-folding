// Exhaustive certificate for the bounded-H part of ENDS.md. C++20.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

#ifdef NDEBUG
#error "This checker requires assertions."
#endif
using namespace std;
// T5 uses 3/5. T9 and T11 use the same cut logic with other prices.
#ifdef HP_TWO_THIRDS
constexpr int numerator=1, unit=3, bottom=-28, ceiling=90;
#elif defined(HP_FIVE_EIGHTHS)
constexpr int numerator=5, unit=16, bottom=-40, ceiling=112;
#else
constexpr int numerator=3, unit=10, bottom=-28, ceiling=90;
#endif
constexpr int D = 36, R = 4*D, initial = 14, missing = -100000;
constexpr char letters[] = "0SL";
using Row = array<int,D>;
struct Move { int src, dest, pay; };
struct Cap { int state, pay; };
struct Entry {
    vector<Cap> caps;
    Row ending;
    Entry() { ending.fill(missing); }
};

int power(int k) {
    int b=1;
    while (k--) b*=3;
    return b;
}
int trit(char c) {
    assert(c=='0' || c=='S' || c=='L');
    return c=='0' ? 0 : c=='S' ? 1 : 2;
}
int code(const string& w) {
    assert(w.size()<=12);
    int z=1;
    for (char c:w) z=3*z+trit(c);
    return z;
}
string word(int id) {
    string w;
    while (id>1) {
        w+=letters[id%3];
        id/=3;
    }
    assert(id==1);
    reverse(w.begin(),w.end());
    return w;
}
int reverseCode(int x) {
    int z=1;
    while (x>1) {
        z=3*z+x%3;
        x/=3;
    }
    return z;
}
int pending(int i) { return (i%6==5)+(i/6==5); }

// a/6 and a%6 index the lower and upper records. Turn b through 180 degrees.
int join(int a,int b) {
    int links=0;
    for (auto [i,j]:{pair{a/6,b%6},pair{a%6,b/6}}) {
        int sum=i/2+j/2-2;
        if (sum>0) return missing;
        if (!sum && i%2 && j%2) ++links;
    }
    return links;
}

array<vector<Move>,162> moves;
vector<Entry> entries(1);
vector<int> indexOf(2*power(12));
const Entry& entry(int x) { return entries[indexOf.at(x)]; }

void readCatalog() {
    string op,w;
    int i,j,r,nm=0,nc=0;
    while (cin>>op && op!="END") {
        cin>>w>>i;
        assert(cin && !w.empty() && 0<=i && i<D);
        int x=code(w);
        if (op=="M") {
            cin>>j>>r;
            assert(cin && w.size()<=4 && 0<=j && j<D && 0<=r && r<=6);
            moves[x].push_back({i,j,r});
            ++nm;
        } else {
            cin>>r;
            assert(cin && op=="A" && 0<=r && r<=36);
            if (!indexOf[x]) {
                indexOf[x]=int(entries.size());
                entries.emplace_back();
            }
            auto& e=entries[indexOf[x]];
            e.caps.push_back({i,r});
            for (int s=0;s<D;++s) {
                int links=join(s,i);
                if (links>=0) e.ending[s]=max(e.ending[s],r+links);
            }
            ++nc;
        }
    }
    assert(op=="END" && nm && nc);
    cout<<nm<<" moves, "<<nc<<" cap offers"<<endl;
}

int upper(const string& w) {
    int n=int(w.size()), z=0, runs=0, longs=0;
    for (int i=0;i<n;i++) {
        z+=w[i]=='0';
        runs+=w[i]=='0' && (!i || w[i-1]!='0');
        longs+=w[i]=='L';
    }
    int h=n+1, b=0;
    while (b*b<12*h-3) ++b;
    return min(3*h-b-z,(4*h+3-runs-longs-(w.front()!='0')-(w.back()!='0'))/2);
}

int firstCode(const string& w,int i,int k) {
    int x=1;
    for (int a=0;a<k;++a) x=3*x+trit(w[i+a]);
    return x;
}
long long explicitCount=0;
int verifiedSlack=10000;
// Exact DP on a concrete word. A right cap can follow only a central move.
// Test the one-cap case separately, subtracting both possible forward links.
int stripScore(const string& w) {
    int n=int(w.size()), g=0;
    assert(1<=n && n<=101);
    ++explicitCount;
    array<Row,102> t;
    for (int i=0;i<=n;i++) t[i].fill(missing);
    t[0][initial]=0;
    int best=missing;
    int head=1;
    for (int i=1;i<=n;i++) {
        g+=w[i-1]!='0';
        for (int k=1;k<=min(i,4);k++)
            for (auto m:moves[firstCode(w,i-k,k)]) {
                int v=t[i-k][m.src];
                if (v!=missing) t[i][m.dest]=max(t[i][m.dest],v+m.pay);
            }
        if (n-i<=12) {
            if (i==n) {
                for (int s=0;s<D;s++) best=max(best,t[i][s]-pending(s));
            } else {
                const auto& b=entry(reverseCode(firstCode(w,i,n-i))).ending;
                for (int s=0;s<D;s++)
                    if (b[s]!=missing && t[i][s]!=missing)
                        best=max(best,t[i][s]+b[s]);
            }
        }
        if (i<=12) {
            head=3*head+trit(w[i-1]);
            for (auto [s,v]:entry(head).caps) {
                if (i==n) best=max(best,v-pending(s));
                else t[i][s]=max(t[i][s],v);
            }
        }
    }
    return g+best;
}

#ifdef HP_TWO_THIRDS
void direct(const string& w);
#elif !defined(HP_FIVE_EIGHTHS)
void direct(const string& w) {
    int score=stripScore(w);
    int margin=5*score-3*upper(w);
    if (margin<0) {
        cerr<<"Failed on "<<w<<" with "<<score<<" versus "<<upper(w)<<endl;
        abort();
    }
    verifiedSlack=min(verifiedSlack,margin);
}

#endif

// Prefix certificates. Prices are charged through the cut, even in rows
// whose witnesses have already consumed up to three more letters.
constexpr int none=-120;
struct Profile {
    array<int8_t,R> v;
    Profile() { v.fill(none); }
    void offer(int coord,int a) {
        if (a>=bottom) v[coord]=max(v[coord],int8_t(min(a,ceiling)));
    }
};
using Layer=array<vector<Profile>,54>;
struct Seed { Profile a; string prefix; };

bool weaker(const Profile& a,const Profile& b) {
    for (int i=0;i<R;i++) if (a.v[i]>b.v[i]) return false;
    return true;
}
void insertMinimal(vector<Profile>& group,const Profile& a) {
    for (auto& b:group) if (weaker(b,a)) return;
    erase_if(group,[&](const Profile& b){return weaker(a,b);});
    group.push_back(a);
}

int price(bool prev,char c) {
    return numerator*(4-(c=='0' && prev)-(c=='L'))-unit*(c!='0');
}
int cost(bool prev,const string& w) {
    int r=0;
    for (char c:w) {
        r+=price(prev,c);
        prev=c!='0';
    }
    return r;
}
int key(bool p,const string& look) {
    assert(look.size()==3);
    return 27*p+code(look)-27;
}

Profile seed(const string& w) {
    int j=int(w.size())-3;
    array<Row,10> t;
    for (auto& a:t) a.fill(missing);
    t[0][initial]=0;
    for (int i=1;i<=j+3;i++)
        for (auto [s,v]:entry(firstCode(w,0,i)).caps)
            t[i][s]=max(t[i][s],v);
    for (int i=0;i<j;i++)
        for (int k=1;k<=4;k++)
            for (auto m:moves[firstCode(w,i,k)]) {
                int a=t[i][m.src];
                if (a!=missing) t[i+k][m.dest]=max(t[i+k][m.dest],a+m.pay);
            }
    int c=cost(true,w.substr(0,j))-numerator*(w[0]!='0');
    Profile a;
    for (int i=0;i<R;i++) a.offer(i,unit*t[j+i/D][i%D]-c);
    return a;
}

Profile step(const Profile& a,int c,const array<int,4>& ids) {
    Profile result;
    for (int i=D;i<R;i++)
        if (a.v[i]!=none) result.offer(i-D,a.v[i]-c);
    for (int i=0;i<4;i++)
        for (auto m:moves[ids[i]])
            if (a.v[m.src]!=none)
                result.offer(i*D+m.dest,a.v[m.src]+unit*m.pay-c);
    return result;
}
void extend(const Layer& current,Layer& next) {
    for (int u=0;u<54;u++) {
        string w=word(27+u%27);
        int c=price(u>=27,w[0]);
        for (int d=0;d<3;d++) {
            string four=w+letters[d];
            array<int,4> ids;
            for (int k=1;k<=4;k++) ids[k-1]=firstCode(four,0,k);
            auto& group=next[key(w[0]!='0',four.substr(1))];
            for (const auto& a:current[u]) insertMinimal(group,step(a,c,ids));
        }
    }
}

// Backward DP. Entries are additional payments scaled by unit.
// Rows after row zero start one to three gaps farther into the suffix.
using Finish=array<int,R>;
vector<Row> suffixes(int k) {
    vector<Row> t(2*power(k));
    for (int s=0;s<D;s++) t[1][s]=-unit*pending(s);
    for (int n=1;n<=k;n++)
        for (int z=power(n);z<2*power(n);z++) {
            auto& b=t[z];
            const auto& close=entry(reverseCode(z)).ending;
            for (int s=0;s<D;s++) b[s]=unit*close[s];
            for (int i=1;i<=min(n,4);i++) {
                int div=power(n-i);
                for (auto m:moves[z/div])
                    b[m.src]=max(b[m.src],unit*m.pay+t[div+z%div][m.dest]);
            }
        }
    return t;
}
Finish prepend(char x,const string& w,const Finish& b) {
    Finish f;
    fill_n(f.begin(),D,missing);
    copy_n(b.begin(),3*D,f.begin()+D);
    int id=3+trit(x);
    for (int i=0;i<4;i++) {
        if (i) id=3*id+trit(w[i-1]);
        for (auto m:moves[id])
            f[m.src]=max(f[m.src],unit*m.pay+b[i*D+m.dest]);
    }
    return f;
}
bool enough(const Profile& a,const Finish& b,int target) {
    for (int i=0;i<R;i++)
        if (a.v[i]!=none && a.v[i]+b[i]>=target) return true;
    return false;
}

#ifndef HP_FIVE_EIGHTHS
struct Check {
    int k;
    array<vector<Seed>,54> seeds;
    vector<Layer> layers;
    long long visited=0, pruned=0;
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
    void refine(int j,bool prev,const string& w,const Finish& b) {
        ++visited;
        int u=key(prev,w.substr(0,3));
        int target=7*numerator-numerator*(w.back()!='0')+cost(prev,w);
        auto& group=layers[j][u];
        assert(!group.empty());
        if (all_of(group.begin(),group.end(),[&](const Profile& a){return enough(a,b,target);})) {
            ++pruned;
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
            for (bool q:{false,true}) refine(j-1,q,x+w,f);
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
                for (bool p:{false,true}) refine(j,p,w,b);
            }
            if (n%10==0 || n==stop || n==2*k+1)
                cout<<"N = "<<n<<", "<<nodes<<" profiles, "
                    <<explicitCount-before<<" direct checks"<<endl;
            // Later layers turn out to need no deep recursion. A missing
            // layer would abort via the nonempty assertion in refine.
            if (n>=50) layers[j-1]=Layer{};
        }
        cout<<"N = "<<2*k+1<<".."<<stop<<", "<<visited<<" suffix tests, "
            <<pruned<<" family discharges, "<<explicitCount-initial
            <<" direct checks, peak "<<maxNodes<<" profiles per layer"<<endl;
    }
};

#ifndef HP_PREFIX_GENERATOR
int main() {
    readCatalog();
    for (int n=1;n<=12;n++)
        for (int z=power(n);z<2*power(n);z++) direct(word(z));
    cout<<"N = 1..12, "<<explicitCount<<" direct checks"<<endl;
    Check(6).run(18);
    Check(9).run(101);
    cout<<"Verified N = 1..101. Direct checks "<<explicitCount
        <<", minimum direct margin "<<verifiedSlack<<endl;
}
#endif
#endif
