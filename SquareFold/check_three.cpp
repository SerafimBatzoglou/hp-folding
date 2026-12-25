// Interval certificate for three parity runs per color. See THREE_RUNS.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <set>
#include <vector>
using namespace std;

struct Group { int a, b; }; // bit sets of runs on the two arms
using Schedule = vector<Group>;
vector<Schedule> schedules;
using Runs = array<int, 6>;
set<Runs> exceptions;

// Each of 2t arcs contains an odd number of runs. Divide 3-t
// extra pairs among the arcs, outward to inward, left then right.
void make(int left, int right, int more, int groups, Schedule s) {
    if (!groups) {
        if (more == 0) schedules.push_back(s);
        return;
    }
    for (int a = 0; a <= more; ++a) {
        for (int b = 0; a + b <= more; ++b) {
            int x = 0, y = 0;
            for (int i = 0; i <= a; ++i) x |= 1 << ((left + 2*i) % 6);
            for (int i = 0; i <= b; ++i) y |= 1 << ((right - 2*i + 6) % 6);
            s.push_back({x, y});
            make((left + 2*a + 1) % 6, (right - 2*b - 1 + 6) % 6,
                 more - a - b, groups - 1, s);
            s.pop_back();
        }
    }
}

// Coordinates 0..5 are lengths, 6..11 count long gaps internal to runs.
struct Box { array<int, 12> lo, hi; };
struct Sum { int low, high, few, many, count; };
long long nodes, unproved;
int m, goal;
bool continuous;

bool tighten(Box& b) {
    auto &lo = b.lo, &hi = b.hi;
    for (int pass = 0; pass < 3; ++pass) {
        // Rotate to a largest run, then orient so length 1 <= length 5.
        for (int i = 1; i < 6; ++i) {
            hi[i] = min(hi[i], hi[0]);
            lo[0] = max(lo[0], lo[i]);
        }
        hi[1] = min(hi[1], hi[5]);
        lo[5] = max(lo[1], lo[5]);
        for (int i = 0; i < 6; ++i) {
            int j = (i + 2) % 6, k = (i + 4) % 6;
            lo[i] = max(lo[i], m - hi[j] - hi[k]);
            hi[i] = min(hi[i], m - lo[j] - lo[k]);
            lo[i] = max(lo[i], lo[i+6] + int(!continuous));
            hi[i+6] = min(hi[i+6], hi[i] - int(!continuous));
            if (hi[i] < lo[i] || hi[i+6] < lo[i+6]) return false;
        }
    }
    return true;
}

Sum aggregate(const Box& b, int mask) {
    // The complementary set within the same color has known total as well.
    int lo = 0, hi = 0, few = 0, many = 0, count = 0, cl = 0, ch = 0;
    for (int i = (mask & 21) ? 0 : 1; i < 6; i += 2) {
        if (mask & (1 << i)) {
            ++count;
            lo += b.lo[i]; hi += b.hi[i];
            few += b.lo[i+6]; many += b.hi[i+6];
        } else {
            cl += b.lo[i]; ch += b.hi[i];
        }
    }
    hi = min(hi, m - cl);
    return {max(lo, m - ch), hi, few, min(many, hi), count};
}

bool sufficient(const Box& box) {
    Sum sum[64]{};
    for (int p : {1,2,4,8,16,32,5,10,17,34,20,40,21,42})
        sum[p] = aggregate(box, p);
    for (const auto& seq : schedules) {
        int value = 0, base = 0, loss = 0, maxq = 0, trim = 0;
        int t = seq.size();
        for (auto [a, b] : seq) {
            auto x = sum[a], y = sum[b];
            assert(x.count && y.count);
            int q = min(x.low, y.low);
            if (continuous) {
                // Twice the homogeneous payment, with all boundary costs stripped.
                value += max(min(2*x.low + x.few, 2*y.low + y.few),
                             4*q - 2*(x.many + y.many));
                continue;
            }

            int weighted = min(x.low - trim + (x.few + 1 - trim)/2,
                               y.low - trim + (y.few + 1 - trim)/2);
            int slides = 2*(q - trim) - 1 - (x.count + y.count - 2) - x.many - y.many;
            int one = q - trim + int(q >= trim + 2);
            value += max({0, one, weighted, slides});
            if (t == 1) {
                // Discard the two extreme sites of either arm to avoid unit caps.
                auto shortArm = [](Sum u) {
                    return u.low - 2 + max(0, u.few - 1)/2;
                };
                if (min(shortArm(x), y.low + (y.few+1)/2) >= goal ||
                    min(shortArm(y), x.low + (x.few+1)/2) >= goal) return true;
            }
            base += q;
            maxq = max(maxq, q);
            int difference = max({0, x.low - y.high, y.low - x.high});
            loss += max(0, (t == 1 ? 2 : 1) - difference);
            trim = 1;
        }
        if (continuous) {
            if (value >= goal) return true;
        } else {
            int fixed = base + (t <= 2 ? int(maxq >= 2) - loss : -2);
            if (max(value - 2, fixed) >= goal) return true;
        }
    }
    return false;
}

void visit(Box b) {
    ++nodes;
    if (!tighten(b) || sufficient(b)) return;
    int pos = -1, best = 0;
    for (int i = 0; i < 12; ++i) {
        int width = b.hi[i] - b.lo[i];
        if (continuous && width <= 1) continue;
        int priority = width * (i < 6 ? 4 : 1);
        if (priority > best) best = priority, pos = i;
    }
    if (pos < 0) {
        ++unproved;
        if (!continuous) {
            Runs r;
            copy_n(b.lo.begin(), 6, r.begin());
            exceptions.insert(r);
        }
        return;
    }
    int mid = (b.lo[pos] + b.hi[pos]) / 2;
    Box right = b;
    b.hi[pos] = mid;
    right.lo[pos] = mid + int(!continuous);
    visit(b);
    visit(right);
}

int main() {
    for (int t = 1; t <= 3; ++t)
        for (int s = 0; s < 6; ++s)
            make(s, (s+5)%6, 3-t, t, {});
    assert(schedules.size() == 48);

    continuous = true;
    m = 65536;
    goal = 2 * 51 * m / 64;
    Box box{};
    box.hi.fill(m);
    visit(box);
    cerr << "continuous " << nodes << " boxes, " << unproved << " unresolved\n";
    if (unproved) return 1;

    continuous = false;
    nodes = unproved = 0;
    for (m = 17; m < 208; ++m) {
        goal = (6*m + 13) / 8;
        box.hi.fill(m);
        fill_n(box.lo.begin(), 6, 1);
        visit(box);
    }
    cerr << "integer " << nodes << " boxes, " << unproved << " residual points, "
         << exceptions.size() << " projected orders\n";
    for (auto r : exceptions) {
        for (int a : r) cout << a << ' ';
        cout << '\n';
    }
}
