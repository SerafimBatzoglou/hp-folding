// S118. Find a tree of covering inequalities. Pipe stdout to replay_run_covers.py.
// The replay needs no LP solver or knowledge of the pivot rule.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <vector>
using namespace std;

using I = int64_t;
constexpr int N = 10, M = 320;
using Row = array<I,N+1>;
int n, p, q, t, c, d;
long long splits, leaves, pivots;
int height, maxrows;

struct Pattern {
    vector<int> covers;
    int start, code;
};
map<vector<int>,pair<int,int>> distinct_patterns;
vector<Pattern> patterns;

// Every step advances the left endpoint by i and the right endpoint by 2-i.
// Keep only the minimal vertex covers of this prefix.
void generate(int l, int r, int start, int code, const vector<int>& prefix) {
    int x = 1<<(l%n), y = 1<<(r%n);
    vector<int> all, minimal;
    for (int u : prefix) {
        if (u & (x|y)) all.push_back(u);
        else {
            all.push_back(u|x);
            all.push_back(u|y);
        }
    }
    sort(all.begin(),all.end());
    for (int u : all) {
        bool keep = true;
        for (int v : minimal)
            if ((u&v)==v) { keep=false; break; }
        if (keep) minimal.push_back(u);
    }
    if (l+1==r) {
        distinct_patterns.emplace(minimal, make_pair(start,code));
        return;
    }
    for (int i=0; i<3; ++i)
        generate(l+i,r-2+i,start,3*code+i,minimal);
}

// Row zero is the objective. The rest represent the nonnegative slacks
// of the inequalities in the order used by the independent checker.
// den*slack[i] = A[i][0] - sum_j A[i][j]*slack[nb[j]].
struct Tableau {
    int rows;
    I den;
    Row A[M];
    int nb[N+1];

    void add(const Row& a, I rhs) {
        assert(rows<M);
        Row& u=A[rows++];
        u={};
        u[0]=rhs*den;
        for (int i=1; i<=n; ++i) if (a[i])
            for (int k=0; k<=n; ++k) u[k]-=a[i]*A[i][k];
    }
    void bound(int mask, int dir) {
        Row a={};
        for (int i=1; i<=n; ++i)
            if (mask & (1<<(i-1))) a[i]=dir;
        add(a,dir);
    }
    void start() {
        den=1;
        rows=2*n+1;
        for (int i=1; i<=n; ++i) {
            A[i][0]=A[i][i]=1;
            A[n+i][i]=-1;
            nb[i]=n+i;
            A[0][i]=(i&1)?p:q;
            A[0][0]+=A[0][i];
        }
        Row h={},g={};
        for (int i=1; i<=n; ++i) {
            h[i]=(i&1)?-1:1;
            g[i]=(i&1)?d:-c;
        }
        add(h,0);
        add(g,0);
        for (int i=3; i<=n; i+=2) {
            Row s={};
            s[i]=1;
            s[1]=-1;
            add(s,0);
        }
        Row s={};
        s[n]=1;
        s[2]=-1;
        add(s,0);
    }
    // A positive initial number proves the indicated multiple of the
    // target. A zero proves a contradiction. A negative one starts a split.
    bool close(int i) const {
        ++leaves;
        printf("%lld", i ? 0LL : (long long)den);
        if (i) printf(" %d %lld",i,(long long)den);
        for (int j=1; j<=n; ++j) if (A[i][j]) {
            assert(A[i][j]>0);
            printf(" %d %lld",nb[j],(long long)A[i][j]);
        }
        putchar('\n');
        return false;
    }
    bool solve() {
        maxrows=max(maxrows,rows);
        for (int it=0; ; ++it) {
            assert(it<2000);
            if (A[0][0]<=t*den) return close(0);
            int i=1;
            while (i<rows && A[i][0]>=0) ++i;
            if (i==rows) return true;
            int j=-1;
            for (int k=1; k<=n; ++k) if (A[i][k]<0) {
                if (j<0 || A[0][k]*A[i][j]>A[0][j]*A[i][k] ||
                    (A[0][k]*A[i][j]==A[0][j]*A[i][k] && nb[k]<nb[j])) j=k;
            }
            if (j<0) return close(i);
            ++pivots;
            Row v=A[i];
            I e=-v[j];
            for (int u=0; u<rows; ++u) {
                Row& r=A[u];
                I a=r[j];
                for (int k=0; k<=n; ++k) {
                    I z=e*r[k]+a*v[k];
                    assert(z%den==0);
                    r[k]=z/den;
                }
                r[j]=a;
            }
            den=e;
            nb[j]=i;
            for (int k=1; k<=n; ++k) assert(A[0][k]>=0);
        }
    }
};

vector<Tableau> pool(80);
I vals[1<<N];
void check(int depth) {
    Tableau& l=pool.at(depth);
    height=max(height,depth);
    if (!l.solve()) return;
    for (int i=1; i<(1<<n); ++i)
        vals[i]=vals[i&(i-1)]+l.A[1+__builtin_ctz(i)][0];
    I best=l.den;
    const Pattern* choice=nullptr;
    for (const auto& pat : patterns) {
        I v=l.den*(n+1);
        for (int m : pat.covers) {
            v=min(v,vals[m]);
            if (v<=best) break;
        }
        if (v>best) { best=v; choice=&pat; }
    }
    if (!choice) {
        fprintf(stderr,"No separation at depth %d\n",depth);
        exit(1);
    }
    ++splits;
    printf("-1 %d %d\n",choice->start,choice->code);
    // The proof tests all covers in increasing mask order. For later
    // children earlier covers may be assumed to cost at least one.
    const auto& covers=choice->covers;
    for (size_t j=0; j<covers.size(); ++j) {
        int m=covers[j];
        Tableau& h=pool.at(depth+1);
        h.rows=l.rows;
        h.den=l.den;
        copy_n(l.A,l.rows,h.A);
        copy_n(l.nb,n+1,h.nb);
        h.bound(m,1);
        check(depth+1);
        if (j+1==covers.size()) break;
        l.bound(m,-1);
        // A negative two introduces the union of the remaining children.
        // A negative three continues it. A leaf closes the entire union.
        puts("-2");
        if (!l.solve()) return;
        puts("-3");
    }
}
int main(int argc, char** argv) {
    if (argc!=2) return 2;
    n=2*atoi(argv[1]);
    if (n==8) { p=5; q=9; t=20; c=22; d=15; }
    else if (n==10) { p=3; q=6; t=13; c=3; d=2; }
    else return 2;
    for (int i=0; i<n; ++i) generate(i,i+n-1,i,0,{0});
    for (const auto& [s,key] : distinct_patterns)
        patterns.push_back({s,key.first,key.second});
    stable_sort(patterns.begin(),patterns.end(),
                [](const auto& a,const auto& b){return a.covers.size()<b.covers.size();});
    pool[0].start();
    check(0);
    fprintf(stderr,"%zu patterns, %lld splits, %lld leaves, %lld pivots, depth %d, rows %d\n",
            patterns.size(),splits,leaves,pivots,height,maxrows);
    return ferror(stdout) ? 1 : 0;
}
