// Independent coordinate audit for all offered moves. This reads
// the tables but never calls the mask updater or the move generator
// to decide the correctness of an edge.
#include "mobile.hpp"
using namespace mobile;

bool adjacent(Point a,Point b) {
    int i=a.x-b.x,j=a.y-b.y;
    return max({abs(i),abs(j),abs(i-j)})==1;
}
bool readBit(uint64_t m,int x,int y) {
    assert(-4<=x && x<=4 && abs(y)<=2);
    return (m>>(5*x+22+y))&1;
}
bool blocked(const State& s,Point p) {
    if (p.x<s.right-2) return true;
    return p.x<=s.right && readBit(s.used,p.x,clamp(p.y,-2,2));
}
bool known(const State& s,Point p) {
    return p.x>=s.right-3 && p.x<=s.right && abs(p.y)<=2 && readBit(s.hs,p.x,p.y);
}

void audit(const State& s,const State& t,int flag,Action a,int gain) {
    Point q=a.q;
    assert(abs(q.y)<=1 && !blocked(s,q) && q!=O);
    int far=max(s.right,q.x);
    auto relative=[&](Point p){return Point{p.x-q.x,p.y-q.y};};
    auto reserve=[&](Point p){
        far=max(far,p.x);
        assert(!blocked(s,p) && p!=q);
        assert(blocked(t,relative(p)));
    };
    if (!flag) {
        assert(adjacent(O,q) && a.a==O && a.b==O);
    } else if (flag==1) {
        assert(adjacent(O,a.a) && adjacent(a.a,q) && a.b==O);
        reserve(a.a);
    } else {
        assert(adjacent(O,a.a) && adjacent(a.a,a.b) && adjacent(a.b,q));
        int d=a.sign;
        assert(abs(d)==1);
        auto ray=[&](Point p){
            assert(abs(p.y)<=2);
            while (abs(p.y)<=4) {
                reserve(p);
                p.y+=d;
            }
        };
        ray(a.a);
        ray(a.b);
        if (a.a.x==a.b.x) {
            Point v=a.a.y*d>a.b.y*d?a.a:a.b;
            Point c{v.x+d,v.y};
            assert(adjacent(c,a.a) && adjacent(c,a.b));
            ray(c);
        } else {
            assert(adjacent(a.a+Point{0,d},a.b)!=adjacent(a.b+Point{0,d},a.a));
        }
    }
    assert(far==t.right+q.x);
    // Check every part of the old forbidden set. Beyond heights
    // +/-4 both the old and translated row labels are constant.
    for (int x=s.right-2;x<=s.right;x++) for (int y=-4;y<=4;y++)
        if (blocked(s,{x,y})) assert(blocked(t,{x-q.x,y-q.y}));
    // No previously forgotten H or P can be introduced as an H.
    for (int x=t.right-3;x<=t.right;x++) for (int y=-2;y<=2;y++) {
        Point p{x,y};
        if (known(t,p) && p!=O) assert(known(s,p+q));
    }
    int hits=0;
    for (int x=s.right-3;x<=s.right;x++) for (int y=-2;y<=2;y++)
        hits+=known(s,{x,y}) && adjacent({x,y},q);
    assert(hits==gain+int(flag==0));
}

int main() {
    Graph g;
    State start=g.states.at(0);
    assert(start.right==0 && start.hs==(uint64_t(1)<<22));
    for (int x=-3;x<=0;x++) assert(blocked(start,{x,0}));
    long long count=0;
    for (int i=0;i<int(g.states.size());i++) {
        State s=g.states[i];
        assert(0<=s.right && s.right<=2 && known(s,O) && blocked(s,O));
        for (int x=s.right-3;x<=s.right;x++) for (int y=-2;y<=2;y++)
            if (known(s,{x,y})) assert(blocked(s,{x,y}));
        auto j=g.cls[i];
        if (g.final[j]) for (int x=1;x<=s.right;x++) assert(!blocked(s,{x,0}));
        for (int f=0;f<3;f++) {
            for (auto e:g.physical[i][f]) {
                audit(s,g.states.at(e.to),f,g.moves[f].at(e.action),e.value);
                count++;
            }
            for (auto e:g.edges[j][f]) {
                bool witness=false;
                for (auto a:g.physical[i][f])
                    if (g.cls.at(a.to)==e.to && a.value==e.value) witness=true;
                assert(witness);
            }
        }
    }
    cout<<"Audited "<<g.states.size()<<" states and "<<count<<" physical edges"<<endl;
}
