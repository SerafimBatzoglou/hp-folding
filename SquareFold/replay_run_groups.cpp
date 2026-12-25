// Independent lower bound on products by varying a common minimum mean.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using I = long long;
using W = __int128;
struct Interval { int low, high; };
struct Profile { Interval length, longs; };
using State = array<Profile,4>;

// Make a lower estimate for either ordering of the arms.
// Units are six times the number of additional contacts.
int oriented(Profile l, Profile r) {
    int x = l.length.low, y = r.length.low;
    int q = min(x,y);
    int a = l.longs.low, b = r.longs.low;
    int u = l.longs.high, v = r.longs.high;
    int weighted = 3 * min(x+x+a, y+y+b);
    int time = 4 * (x+y-max(y-x+v-a, x-y+u-b));
    int both = 6 * (q+q-u-v);
    int retained = 6 * (q-u) + min(3*q,6*(y-v));
    int paired = min(6*(x+a),6*(y-v));
    return max({weighted, time, both, retained, paired});
}

// For t no bigger than b, the allowed probability of the larger
// length is in [max(0,(t-a)/(b-a)),1]. Keep the denominator fixed.
struct Weights { I first, second; };
Weights mix(int a, int b, int t, int side) {
    I sum = max(1,b-a);
    I last = side ? sum : max(0,t-a);
    return {sum-last,last};
}

bool verify(const State& s, int rate) {
    int x = s[0].length.high, y = s[2].length.high;
    int X = s[1].length.high, Y = s[3].length.high;
    I payoff[4];
    for (int i : {0,1}) for (int j : {2,3}) {
        int z = max(oriented(s[i],s[j]),oriented(s[j],s[i]));
        if (1000*z < 6*rate*min(s[i].length.high,s[j].length.high)) return false;
        payoff[2*i+j-2] = I(1000)*z;
    }

    int end = min(X,Y);
    array<int,4> knots = {0,min(x,end),min(y,end),end};
    if (knots[1] > knots[2]) swap(knots[1],knots[2]);
    for (int a : {0,1}) for (int b : {0,1}) {
        auto f = [&](int t) {
            Weights l = mix(x,X,t,a), r = mix(y,Y,t,b);
            I w = I(6)*rate*t;
            return l.first*(r.first*(payoff[0]-w) + r.second*(payoff[1]-w))
                 + l.second*(r.first*(payoff[2]-w) + r.second*(payoff[3]-w));
        };
        I p = f(0);
        for (int k = 1; k <= 3; ++k) {
            int left = knots[k-1], right = knots[k];
            if (left == right) continue;
            I q = f(right);
            if (q < 0) return false;
            // f(left+h) = p + d*h + c*h^2. Recover the two
            // coefficients from the values at h=0,1,right-left.
            I width = right-left;
            if (width > 1) {
                I z = f(left+1)-p;
                I c = (q-p-width*z) / (width*(width-1));
                I d = z-c;
                if (d < 0 && d + 2*c*width > 0 && W(d)*d > W(4)*p*c) return false;
            } else {
                // The input is real. At width one, evaluate the true
                // midpoint by averaging the endpoint probability vectors.
                auto mid = [&](int i, int j, int k) {
                    Weights l = mix(i,j,left,k), r = mix(i,j,right,k);
                    return Weights{l.first+r.first,l.second+r.second};
                };
                Weights l = mid(x,X,a), r = mid(y,Y,b);
                I w = I(3)*rate*(left+right);
                I t = l.first*(r.first*(payoff[0]-w) + r.second*(payoff[1]-w))
                    + l.second*(r.first*(payoff[2]-w) + r.second*(payoff[3]-w));
                I c = 2*(q+p)-t, d = q-p-c;
                if (d < 0 && d + 2*c > 0 && W(d)*d > W(4)*p*c) return false;
            }
            p = q;
        }
    }
    return true;
}

void run(int ratio, int rate) {
    const int scale = 4096;
    int upper = (scale/4)*ratio;
    State root;
    root.fill({{scale,upper},{0,upper}});
    root[0].length.high = scale;
    vector<State> pending{root};
    I count = 0;
    while (!pending.empty()) {
        State s = pending.back();
        pending.pop_back();
        ++count;
        for (auto& p : s) p.length.low = max(p.length.low,p.longs.low);
        for (int high : {1,3}) for (int low : {0,2}) {
            s[high].length.low = max(s[high].length.low,s[low].length.low);
            s[low].length.high = min(s[low].length.high,s[high].length.high);
        }
        bool empty = false;
        for (auto& p : s) {
            p.longs.high = min(p.longs.high,p.length.high);
            if (p.longs.low > p.longs.high || p.length.low > p.length.high) empty = true;
        }
        if (empty || verify(s,rate)) continue;
        int biggest = 0;
        Interval* split = nullptr;
        for (int i : {3,1,2,0}) for (int j : {0,1}) {
            Interval& z = j ? s[i].longs : s[i].length;
            int width = z.high-z.low;
            int priority = (j ? 1 : 3)*width;
            if (width > 1 && priority > biggest) {
                split = &z;
                biggest = priority;
            }
        }
        if (!split) {
            cerr << "Failed at unit precision" << endl;
            exit(1);
        }
        int top = split->high;
        split->high = (split->low+top)/2;
        pending.push_back(s);
        split->low = split->high;
        split->high = top;
        pending.push_back(s);
    }
    cout << ratio << "/4 " << rate << "/1000 " << count << " boxes" << endl;
}

int main() {
    run(17,750);
    run(16,765);
    run(15,780);
    run(14,800);
    run(12,840);
}
