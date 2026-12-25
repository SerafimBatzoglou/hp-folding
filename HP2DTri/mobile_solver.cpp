// Input is one nonempty 0/S/L flag string per line. Output gives
// the graph credit and two direction strings as in mobile.txt.
#include "mobile.hpp"
#include <cmath>
#include <stdexcept>

namespace mobile {
char direction(Point a,Point b) {
    for (int j=0;j<6;j++) if (a+steps[j]==b) return char('0'+j);
    throw logic_error("nonunit move");
}
struct Plan {
    int64_t credit=0;
    string path;
    string rays="3"; // from the first H to the start of the chain

    void append(int k,Action a) {
        Point prev=O;
        for (Point p:{a.a,a.b}) {
            if (p==O) continue;
            path+=direction(prev,p);
            prev=p;
        }
        if (k==2) rays+=a.sign==1?'2':'5';
        path+=direction(prev,a.q);
    }
};

using Scores=vector<int64_t>;
Plan optimize(const Graph& g,const string& w) {
    if (w.find_first_not_of("0SL")!=string::npos) throw invalid_argument("invalid flag");
    size_t m=w.size(),n=g.edges.size();
    Scores values(n),scratch(n);
    for (size_t i=0;i<n;i++) values[i]=g.final[i]?0:-1;
    auto flag=[&](size_t j) {return w[j]=='0'?0:w[j]=='S'?1:2;};
    auto step=[&](size_t j,vector<int>* save) {
        int k=flag(j);
        for (size_t i=0;i<n;i++) {
            int64_t best=-1;
            int idx=-1;
            const auto& row=g.edges[i][k];
            for (int x=0;x<int(row.size());x++) {
                auto e=row[x];
                if (values[e.to]>=0 && best<values[e.to]+e.value) {
                    best=values[e.to]+e.value;
                    idx=x;
                }
            }
            scratch[i]=best;
            if (save) (*save)[i]=idx;
        }
        values.swap(scratch);
    };

    // Save one value vector per block boundary and recover decisions
    // for one block at a time. The last block has the terminal values.
    size_t width=max<size_t>(256,size_t(sqrt(double(m))));
    vector<Scores> ends;
    for (size_t j=m;j>width;) {
        size_t start=(j-1)/width*width;
        ends.push_back(values);
        while (j>start) step(--j,nullptr);
    }
    ends.push_back(values);
    vector<vector<int>> choice(min(m,width),vector<int>(n,-1));
    Plan out;
    int physical=0;
    int64_t expected=-1;
    for (size_t left=0;left<m;left+=width) {
        values=std::move(ends.back());
        ends.pop_back();
        size_t right=min(m,left+width);
        for (size_t j=right;j>left;j--) step(j-1,&choice[j-1-left]);
        if (!left) expected=values[g.cls[0]];
        assert(out.credit+values[g.cls[physical]]==expected);
        for (size_t j=left;j<right;j++) {
            int k=flag(j),i=g.cls[physical];
            auto edge=g.edges[i][k].at(choice[j-left][i]);
            const auto& list=g.physical[physical][k];
            auto act=find_if(list.begin(),list.end(),[&](Edge e){
                return g.cls[e.to]==edge.to && e.value==edge.value;
            });
            assert(act!=list.end());
            out.append(k,g.moves[k][act->action]);
            out.credit+=act->value;
            physical=act->to;
        }
    }
    assert(g.states[physical].terminal() && out.credit==expected);
    out.rays+='0';
    return out;
}
} // namespace mobile

int main() {
    mobile::Graph g;
    std::string w;
    while (std::cin>>w) {
        auto answer=mobile::optimize(g,w);
        std::cout<<answer.credit<<" "<<answer.path<<" "<<answer.rays<<'\n';
    }
}
