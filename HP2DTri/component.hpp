#pragma once
#include <algorithm>
#include <map>
#include <string>
#include <cassert>

namespace component {
using namespace std;
// Compute the component term in PORTS.md for the bounded range.
inline int portBound(const string& w) {
    assert(w.size()<=70);
    static map<int,int> choices[72];
    if (choices[0].empty()) {
        choices[0][0]=0;
        for (int h=1;h<=71;h++) for (int t=1;t<=h;t++) {
            int d=0;
            while (d*d<12*t-3) ++d;
            int j=min(3,2*t-d);
            for (auto [sum,v]:choices[h-t]) {
                auto [it,fresh]=choices[h].emplace(sum+j,v+d);
                if (!fresh) it->second=min(it->second,v+d);
            }
        }
    }
    int h=int(w.size())+1,z=count(w.begin(),w.end(),'0');
    int p=h-1-z+int(count(w.begin(),w.end(),'L'));
    int bound=3*h;
    for (auto [a,b]:choices[h]) bound=min(bound,max(b,p-a));
    return 3*h-z-bound;
}

} // namespace component
