// Read HP strings one per line. Output each score followed by x y pairs.
#include "frontier.hpp"
#include <set>
#include <stdexcept>

namespace frontier {

bool adjacent(Point p,Point q) {
    for (auto d:dirs) if (p+d==q) return true;
    return false;
}

// A and B are the sites next to the two successive H's.
// Coordinates here are still relative in x.
void detour(vector<Point>& out,Point a,Point b,int n,int offset,int sign) {
    assert(n>=2 && adjacent(a,b) && abs(sign)==1);
    if (a.x==b.x && n>2) {
        Point c{a.x+sign,sign>0?max(a.y,b.y):min(a.y,b.y)};
        if (sign*a.y<sign*b.y) {
            out.push_back({offset+a.x,a.y});
            detour(out,c,b,n-1,offset,sign);
        } else {
            detour(out,a,c,n-1,offset,sign);
            out.push_back({offset+b.x,b.y});
        }
        return;
    }
    Point u{0,sign};
    int m=(n+int(adjacent(a+u,b)))/2;
    for (int j=0;j<m;j++) out.push_back({offset+a.x,a.y+sign*j});
    for (int j=n-m-1;j>=0;j--) out.push_back({offset+b.x,b.y+sign*j});
}

struct Result {
    int score;
    vector<Point> path;
};

Result fold(const Graph& g,const string& w) {
    vector<int> sites;
    for (int i=0;i<int(w.size());i++) {
        if (w[i]=='H') sites.push_back(i);
        else if (w[i]!='P') throw invalid_argument("expected H or P");
    }
    vector<Point> path;
    if (sites.empty()) {
        for (int i=0;i<int(w.size());i++) path.push_back({i,0});
        return {0,path};
    }

    // Reverse values for each class, retaining the best outgoing edge.
    int n=int(g.edges.size()),m=int(sites.size())-1;
    vector<int> a(n,-1),b(n);
    vector<vector<int>> choice(m,vector<int>(n,-1));
    for (int i=0;i<n;i++) if (g.final[i]) a[i]=0;
    for (int j=m-1;j>=0;j--) {
        int f=min(2,sites[j+1]-sites[j]-1);
        for (int i=0;i<n;i++) {
            b[i]=-1;
            const auto& options=g.edges[i][f];
            for (int k=0;k<int(options.size());k++) {
                auto e=options[k];
                if (a[e.to]>=0 && a[e.to]+e.value>b[i]) {
                    b[i]=a[e.to]+e.value;
                    choice[j][i]=k;
                }
            }
        }
        a.swap(b);
    }

    int optimum=a[g.cls[0]];
    assert(optimum>=0);
    for (int x=-sites[0];x<=0;x++) path.push_back({x,0});
    int state=0,earned=0;
    for (int j=0;j<m;j++) {
        int r=sites[j+1]-sites[j]-1, f=min(r,2);
        int i=g.cls[state];
        auto e=g.edges[i][f].at(choice[j][i]);
        const auto& row=g.physical[state][f];
        auto it=find_if(row.begin(),row.end(),[&](Edge t) {
            return g.cls[t.to]==e.to && t.value==e.value;
        });
        assert(it!=row.end());
        if (it->action<0) {
            assert(f==0 && g.flexible);
            const Point moves[]={{1,0},{0,1},{0,1},{0,1},{1,0},{0,-1},{0,-1},{0,-1}};
            path.push_back(path.back()+moves[-1-it->action]);
            earned+=e.value;
            state=it->to;
            continue;
        }
        auto act=g.actions[1+g.states[state].y][f][it->action];
        int x=path.back().x;
        if (r==1) path.push_back({x+act.a.x,act.a.y});
        if (r>=2) detour(path,act.a,act.b,r,x,act.sign);
        path.push_back({x+act.target.x,act.target.y});
        earned+=e.value;
        state=it->to;
    }
    assert(g.states[state].right==0 && earned==optimum);
    while (path.size()<w.size()) path.push_back(path.back()+Point{1,0});
    assert(path.size()==w.size());
    if (g.flexible) {
        // A dense block may forget contacts. Count all of them on output.
        set<pair<int,int>> hs;
        int actual=0;
        for (int j:sites) {
            for (Point d:dirs) {
                auto q=path[j]+d;
                actual+=hs.contains({q.x,q.y});
            }
            if (j>0 && w[j-1]=='H') actual--;
            hs.emplace(path[j].x,path[j].y);
        }
        assert(actual>=earned);
        earned=actual;
    }
    return {earned,path};
}
} // namespace frontier

int main(int argc,char** argv) {
    if (argc>2 || (argc==2 && std::string(argv[1])!="--flex")) return 1;
    frontier::Graph graph(argc==2);
    std::string w;
    while (std::getline(std::cin,w)) {
        auto result=frontier::fold(graph,w);
        std::cout<<result.score;
        for (auto p:result.path) std::cout<<" "<<p.x<<" "<<p.y;
        std::cout<<'\n';
    }
}
