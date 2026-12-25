// A second coverage check. Treat the prefix generator from finite.cpp as
// a source of conjectured lower bounds. Certify them without truncation or
// pruning, recompute every suffix from scratch, and score words backward.
#define HP_PREFIX_GENERATOR
#include "finite.cpp"

namespace replay {

using Raw = array<int,R>;
constexpr int absent=-30000;
long long transitions=0, families=0, concrete=0;
int rawPrice(const string& w,bool positive) {
    int z=0,r=0,l=0;
    for (char c:w) {
        if (c=='L') ++l;
        if (c=='0') {
            ++z;
            if (positive) ++r;
        }
        positive=(c!='0');
    }
    return 2*int(w.size())+10*z-3*r-3*l;
}

int base(bool prev,const string& w) {
    int j=prev;
    for (int i=0;i<3;i++) j=3*j+trit(w[i]);
    return j;
}
void cover(const vector<Profile>& list,const Raw& v) {
    ++transitions;
    for (const auto& b:list) {
        int i=0;
        while (i<R && (b.v[i]==none || b.v[i]<=v[i])) ++i;
        if (i==R) return;
    }
    cerr<<"Missing profile inclusion"<<endl;
    abort();
}

// Extend *one* cut. Check each incoming row of the next profile by
// its possible sources, using unbounded integer offers.
void verifySteps(const Layer& before,const Layer& after) {
    for (int i=0;i<54;i++) {
        for (char ch:string("LS0")) {
            string w=word(i%27+27)+ch;
            int delta=rawPrice(w.substr(0,1),i>=27);
            const auto& candidates=after[base(w.front()!='0',w.substr(1))];
            array<int,4> key;
            for (int k=0;k<4;k++) key[k]=code(w.substr(0,k+1));
            for (const Profile& a:before[i]) {
                Raw v;
                for (int j=0;j<R;j++)
                    v[j]=j+D<R && a.v[j+D]!=none ? a.v[j+D]-delta : absent;
                for (int j=3;j>=0;j--)
                    for (auto e:moves[key[j]]) if (a.v[e.src]!=none) {
                        int& to=v[D*j+e.dest];
                        to=max(to,10*e.pay+int(a.v[e.src])-delta);
                    }
                cover(candidates,v);
            }
        }
    }
}

Raw start(const string& w) {
    int n=int(w.size()),cut=n-3;
    Row a[10];
    a[0].fill(absent);
    a[0][14]=0;
    for (int j=1;j<=n;j++) {
        a[j].fill(absent);
        for (int i=max(0,j-4);i<min(j,cut);i++)
            for (auto e:moves[code(w.substr(i,j-i))])
                a[j][e.dest]=max(a[j][e.dest],a[i][e.src]+e.pay);
        for (auto c:entry(code(w.substr(0,j))).caps)
            a[j][c.state]=max(a[j][c.state],c.pay);
    }
    int adj=3*(w.front()!='0')-rawPrice(w.substr(0,cut),true);
    Raw v;
    for (int t=0;t<R;t++) v[t]=10*a[cut+t/D][t%D]+adj;
    return v;
}

// Rebuild the right-end payment table using the individual records.
vector<Row> endsById;
int leftIndex(int s) { return s/6; }
int rightIndex(int s) { return s%6; }
int seam(int x,int y) {
    int u=x/2-1, v=1-y/2;
    if (u>v) return absent;
    return u==v && x%2 && y%2;
}
void prepare() {
    endsById.resize(entries.size());
    for (size_t i=0;i<entries.size();i++) {
        auto& v=endsById[i];
        v.fill(absent);
        for (auto [b,pay]:entries[i].caps)
            for (int a=0;a<D;a++) {
                int x=seam(leftIndex(a),rightIndex(b));
                int y=seam(rightIndex(a),leftIndex(b));
                if (min(x,y)>=0) v[a]=max(v[a],pay+x+y);
            }
    }
}

// Pay the last move first. Each row permits an immediate cap, but an
// opening cap must precede a genuine move unless it covers the word.
int backward(const string& w,Row* t,bool whole,int rightLimit=12) {
    int n=int(w.size()),best=absent;
    int id=1;
    for (int s=0;s<D;s++) t[n][s]=-(s%6==5)-(s/6==5);
    for (int i=n-1;i>=0;i--) {
        int length=n-i;
        auto& a=t[i];
        a.fill(absent);
        int z=1;
        for (int j=i;j<min(i+4,n);j++) {
            z=3*z+trit(w[j]);
            for (auto e:moves[z])
                a[e.src]=max(a[e.src],e.pay+t[j+1][e.dest]);
        }
        if (whole && i<=12) {
            if (i==0) best=max(best,a[14]);
            else for (auto [s,r]:entry(code(w.substr(0,i))).caps)
                best=max(best,r+a[s]);
        }
        if (length<=rightLimit) {
            id=3*id+trit(w[i]);
            const auto& e=endsById[indexOf[id]];
            for (int s=0;s<D;s++) a[s]=max(a[s],e[s]);
        }
    }
    if (whole && n<=12)
        for (auto c:entry(code(w)).caps)
            best=max(best,c.pay+t[n][c.state]);
    return best;
}

// Derive the conflict bound by literally counting changing edges and
// alternating triples on the shortest representative of the trimmed word.
void verifyWord(const string& w) {
    ++concrete;
    string chain="H";
    int g=0;
    for (char c:w) {
        if (c!='0') ++g;
        if (c!='0') chain+='P';
        if (c=='L') chain+='P';
        chain+='H';
    }
    int h=1+int(w.size()),limit=4*h+2;
    for (int i=1;i<int(chain.size());i++)
        if (chain[i]!=chain[i-1]) {
            --limit;
            if (i>1 && chain[i]==chain[i-2]) ++limit;
        }
    int m=0;
    while ((m+1)*(m+1)<12*h-3) ++m;
    int bound=min(limit/2,2*h+g-m);
    Row b[102];
    int score=g+backward(w,b,true);
    if (score<(3*bound+4)/5) {
        cerr<<"Failure on "<<w<<endl;
        abort();
    }
}

struct Audit {
    int k;
    array<vector<pair<string,Raw>>,54> words;
    vector<Layer> levels;
    explicit Audit(int length):k(length),levels(102) {
        // Take only the proposed profiles from the search.
        Check search(k);
        levels[k-3].swap(search.layers[k-3]);
        for (int i=0;i<power(k);i++) {
            string w=word(i+power(k));
            assert(code(w)==i+power(k));
            int j=base(w[k-4]!='0',w.substr(k-3));
            Raw v=start(w);
            cover(levels[k-3][j],v);
            words[j].emplace_back(w.substr(0,k-3),v);
        }
    }

    // Enumerate suffixes right to left. Each branch is certified using an
    // independently recomputed reverse DP and the literal prefix price.
    void visit(int cut,const string& w) {
        ++families;
        Row b[102];
        backward(w,b,false,k);
        for (bool p:{true,false}) {
            int ask=21+rawPrice(w,p)-3*(w.back()!='0');
            int u=base(p,w);
            const auto& group=levels[cut][u];
            assert(!group.empty());
            bool success=true;
            for (const Profile& a:group) {
                int i=0;
                while (i<R && (a.v[i]==none || a.v[i]+10*b[i/D][i%D]<ask)) ++i;
                if (i==R) {
                    success=false;
                    break;
                }
            }
            if (success) continue;
            if (cut>k-3) {
                if (!p) visit(cut-1,"0"+w);
                else {
                    visit(cut-1,"S"+w);
                    visit(cut-1,"L"+w);
                }
            } else {
                assert(int(words[u].size())==(1+p)*power(k-4));
                for (const auto& [prefix,a]:words[u]) {
                    int i=0;
                    while (i<R && a[i]+10*b[i/D][i%D]<ask) ++i;
                    if (i==R) verifyWord(prefix+w);
                }
            }
        }
    }

    void run(int hi) {
        for (int j=k-2;j<=hi-k;j++) {
            extend(levels[j-1],levels[j]);
            verifySteps(levels[j-1],levels[j]);
            if (j<=k) continue;
            for (int z=power(k);z<2*power(k);z++) visit(j,word(z));
            if (j+k>=50) levels[j-1]=Layer{};
            if ((j+k)%10==0 || j+k==hi)
                cout<<"Cross-check through "<<j+k<<", inclusions "<<transitions<<endl;
        }
    }
};

} // namespace replay

int main() {
    readCatalog();
    replay::prepare();
    for (int i=1;i<=12;i++)
        for (int x=power(i);x<2*power(i);x++) replay::verifyWord(word(x));
    replay::Audit(6).run(18);
    replay::Audit(9).run(101);
    cout<<replay::transitions<<" inclusions, "<<replay::families
        <<" suffixes, "<<replay::concrete<<" backward DP checks"<<endl;
}
