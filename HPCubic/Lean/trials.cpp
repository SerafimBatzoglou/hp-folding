// Proof search for Lean/CubicHP/Trial.lean. Only emit deductions used
// in the final contradiction. All proof premises are explicit in the DAG.
// A matrix entry f[i][j] is an upper bound for f(j) - f(i).
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <initializer_list>
#include <vector>
using namespace std;

namespace {
constexpr int N = 12, offset = 1024;
int I[600], J[600], cases, nodes, kept, depth;
enum Op {
    Init, Add, Wide, Site, Mass, Prefix, Score,
    SingleD, SingleE, SingleV, Close, PoolE, PoolD, PoolV, PoolG,
    ReservedThree, Clash, Assume, Fork
};
struct Bound { int value, id; };
struct Line {
    Op op;
    int args[6], kids[5], na, nk;
    int idx, value;
    uint64_t used;
};
vector<Line> proof;
Bound line(int value, Op op, initializer_list<int> args, initializer_list<Bound> kids = {}) {
    Line row{};
    row.op = op;
    row.value = value;
    assert(args.size() <= 6 && kids.size() <= 5);
    for (int a : args) row.args[row.na++] = a;
    for (auto kid : kids) {
        row.kids[row.nk++] = kid.id;
        row.used |= proof[kid.id].used;
    }
    int id = int(proof.size());
    proof.push_back(row);
    return {value,id};
}

// Number the needed inferences in dependency order. The wire format
// uses natural numbers only, with a fixed bias on signed differences.
vector<int> order;
int visit(int id) {
    auto &p = proof[id];
    if (p.idx) return p.idx;
    for (int j=0; j<p.nk; j++) visit(p.kids[j]);
    order.push_back(id);
    return p.idx = int(order.size());
}

struct Search {
    int n,s;
    Bound box[3][N][N];
    Bound cache[N][N]{};
    Bound neg(int f,int i,int j) const { return box[f][j][i]; }
    int low(int f,int i,int j) const { return -neg(f,i,j).value; }
    int high(int f,int i,int j) const { return box[f][i][j].value; }

    Bound wide(int i,int j) {
        Bound &r = cache[i][j];
        if (j==i+1) {
            Bound step = neg(0,j-1,j);
            int need = -(step.value <= -2);
            if (!r.id || r.value > need) r = line(need,Wide,{j},{step});
        } else {
            Bound h = wide(j-1,j), rest = wide(i,j-1);
            int need = h.value + rest.value;
            if (!r.id || r.value > need) r = line(need,Add,{3,j,j-1,i},{h,rest});
        }
        return r;
    }
    // Exit as soon as two opposite differences sum to a negative number.
    // The variadic argument is evaluated only on strict improvement.
#define PUT(f,i,j,rhs,...) do {                                             \
    int next = (rhs);                                                        \
    Bound &dst = box[f][i][j];                                               \
    if (next < dst.value) {                                                  \
        changed = true;                                                      \
        dst = line(next,__VA_ARGS__);                                        \
        Bound rev = box[f][j][i];                                            \
        if (next + rev.value < 0) return line(0,Clash,{f,i,j},{dst,rev});     \
    }                                                                        \
} while(false)

    Bound run(int level) {
        nodes++;
        depth = max(depth,level);
        auto &d = box[0], &v = box[1], &e = box[2];
        bool changed = true;
        for (int pass=0; changed && pass<20; pass++) {
            changed = false;
            for (int k=0; k<=n; k++) for (int i=0; i<=n; i++)
                for (int j=0; j<=n; j++) for (int f=0; f<3; f++) {
                    auto &a = box[f];
                    PUT(f,i,j,a[i][k].value+a[k][j].value,Add,{f,i,k,j},{a[i][k],a[k][j]});
                }
            int w[N] = {};
            for (int j=1; j<=n; j++) {
                w[j] = w[j-1] + (low(0,j-1,j) >= 2);
                int base = 6*j + 2*w[j];
                PUT(0,j,0,-((3*((low(2,0,j)+base+2)/3)+4)/5),Site,{j},{e[j][0],wide(0,j)});
                PUT(2,0,j,3*(5*high(0,0,j)/3)-base,Mass,{j},{d[0][j],wide(0,j)});
                if (j<n) {
                    PUT(2,0,j,max(1,10*high(1,0,j)-1),Prefix,{j},{v[0][j]});
                    if (low(2,0,j)>1) {
                        PUT(1,j,0,-(low(2,0,j)/10+1),Score,{j},{e[j][0]});
                    }
                }
                // If n=11, the first retained entry might already include
                // earlier marks. No length test is made on that increment.
                if (j==1 && n==11) continue;
                int y = max(3,2+(low(2,j-1,j)+2)/3);
                for (int m=0; m<j; m++) {
                    int t = high(1,m,j);
                    if (y>J[t]) {
                        PUT(0,m,j,I[t],SingleD,{m,j},{v[m][j],e[j][j-1]});
                    }
                    if (low(0,m,j)>I[t]) {
                        PUT(2,j-1,j,3*J[t]-6,SingleE,{m,j},{v[m][j],d[j][m]});
                    }
                    int h = low(1,m,j);
                    while (y>J[h] && low(0,m,j)>I[h]) h++;
                    PUT(1,j,m,-h,SingleV,{m,j},{d[j][m],e[j][j-1]});
                    for (int i=m+1; i<j; i++) {
                        int gap = high(0,i,j);
                        int z = t+3*gap;
                        if (low(0,m,i)>=2 && gap<=3 && y>=gap+2) {
                            PUT(1,j,m,-low(0,i,j)-(y>=gap+3?4:2),Close,{m,i,j},
                                {d[i][m],d[i][j],d[j][i],e[j][j-1]});
                        }
                        if (i==1 && n==11) continue;
                        int price = 6*(j-i+1)+2*(w[j]-w[i]);
                        if (low(0,m,i)>I[z]) {
                            PUT(2,i-1,j,3*J[z]-price,PoolE,{m,i,j},
                                {v[m][j],d[i][j],d[i][m],wide(i,j)});
                        }
                        if (low(2,i-1,j)+price>3*J[z]) {
                            PUT(0,m,i,I[z],PoolD,{m,i,j},
                                {v[m][j],d[i][j],e[j][i-1],wide(i,j)});
                        }
                        int z0 = low(1,m,j)+3*low(0,i,j);
                        while (low(0,m,i)>I[z0] && low(2,i-1,j)+price>3*J[z0]) z0++;
                        PUT(1,j,m,3*gap-z0,PoolV,{m,i,j},
                            {d[i][j],d[i][m],e[j][i-1],wide(i,j)});
                        PUT(0,j,i,-((z0-t+2)/3),PoolG,{m,i,j},
                            {v[m][j],d[i][m],e[j][i-1],wide(i,j)});
                    }
                }
            }
        }
#undef PUT
        for (int j=n; j>0; j--) for (int f : {1,0}) {
            int cap = f ? s : 4;
            int lo = low(f,j-1,j), hi = high(f,j-1,j);
            if (lo>=hi || lo>=cap) continue;
            int mid = min(cap-1,lo+(f ? (hi-lo)/5 : 0));
            assert(level<63);
            uint64_t bit = uint64_t(1)<<level;
            Search first = *this;
            Bound x = line(mid,Assume,{f,j-1,j});
            proof[x.id].used = bit;
            first.box[f][j-1][j] = x;
            Bound left = first.run(level+1);
            if (!(proof[left.id].used & bit)) return left;
            Bound y = line(-mid-1,Assume,{f,j,j-1});
            proof[y.id].used = bit;
            box[f][j][j-1] = y;
            Bound right = run(level+1);
            if (!(proof[right.id].used & bit)) return right;
            Bound both = line(0,Fork,{f,j-1,j},{x,y,left,right});
            proof[both.id].used &= ~bit;
            return both;
        }
        fprintf(stderr,"Open branch at n=%d s=%d\n",n,s);
        exit(1);
    }

    Bound test(int length,int payment) {
        n = length;
        s = payment;
        for (int i=0; i<=n; i++) for (int j=0; j<=n; j++) {
            int u = i==j ? 0 : i<j ? 138 : j-i-(j==0);
            int v = i==n && j==0 ? -s : i<j ? s : 0;
            int e = i==n && j==0 ? -10*s : i<j ? 690 : j-i;
            box[0][i][j] = line(u,Init,{0,i,j});
            box[1][i][j] = line(v,Init,{1,i,j});
            box[2][i][j] = line(e,Init,{2,i,j});
        }
        return run(0);
    }
};
}

int main(int argc, char **argv) {
    if (argc!=1 && argc!=2) return 2;
    FILE *out = argc==2 ? fopen(argv[1],"w") : nullptr;
    if (argc==2 && !out) return 2;
    for (int t=0; t<600; t++) {
        I[t] = !t?2:t<=3?3:t==4?4:t<=17?t+3:t<=19?t+2:(t+28)/3+6;
        J[t] = t<=1?t+2:t<=3?4:t==4?5:t<=17?t+3:t<=19?20:I[t]-2;
    }
    int cap[] = {0,68,66,65,62,60,59,56,54,53,53,50};
    int biggest = 0;
    for (int n=1; n<=11; n++) {
        int before = nodes, old = kept;
        for (int s=1; s<=cap[n]; s++) {
            proof.clear();
            order.clear();
            Search search;
            Bound root = search.test(n,s);
            assert(!proof[root.id].used);
            visit(root.id);
            kept += int(order.size());
            biggest = max(biggest,int(order.size()));
            cases++;
            if (!out) continue;
            fprintf(out,"%d %d %zu\n",n,s,order.size());
            for (int id : order) {
                auto &p = proof[id];
                assert(p.value+offset>=0);
                fprintf(out,"%d %d",int(p.op),p.value+offset);
                for (int a=0; a<p.na; a++) fprintf(out," %d",p.args[a]);
                for (int k=0; k<p.nk; k++) fprintf(out," %d",proof[p.kids[k]].idx);
                fputc('\n',out);
            }
        }
        printf("width %2d   cases %2d   search %5d   inferences %7d\n",
               n,cap[n],nodes-before,kept-old);
    }
    if (out && (ferror(out) || fclose(out))) return 2;
    printf("%d cases, %d search nodes, depth %d, %d lines, largest case %d\n",
           cases,nodes,depth,kept,biggest);
}
