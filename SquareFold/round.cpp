// Lower bound on every short rounded necklace via explicit nested matches.
// Compile with a C++17 compiler. No floating point or bit-parallel tricks.
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <iostream>
using namespace std;

constexpr int limit = 10;
int r, x, y, target;
int runs[4*limit];
long long checked;

// l and h are run indices, a and b are their remaining lengths.
// If the colors differ, pair the two exposed ends. If they agree,
// try skipping an entire end run on one side or the other.
bool witness(int l, int h, int a, int b, int need) {
    while (l < h) {
        if ((h-l)%2) {
            int k = min(a,b);
            need -= k;
            if (need <= 0) return true;
            a -= k;
            b -= k;
            if (!a) a = runs[++l];
            if (!b) b = runs[--h];
        } else if (a <= b) {
            if (witness(l+1, h, runs[l+1], b, need)) return true;
            b = runs[--h];
        } else {
            if (witness(l, h-1, a, runs[h-1], need)) return true;
            a = runs[++l];
        }
    }
    return false;
}

void test() {
    ++checked;
    for (int i=0; i<2*r; ++i) runs[i+2*r]=runs[i];
    for (int i=0; i<2*r; ++i) {
        int j=i+2*r-1;
        if (witness(i, j, runs[i], runs[j], target)) return;
    }
    cerr << "No witness for";
    for (int i=0; i<2*r; ++i) cerr << " " << runs[i];
    cerr << endl;
    exit(1);
}

void placeY(int left, int j) {
    if (j==r-1) {
        runs[2*j+1]=left;
        test();
        return;
    }
    for (int z=1; z<=left-(r-1-j); ++z) {
        runs[2*j+1]=z;
        placeY(left-z,j+1);
    }
}

void placeX(int left, int j) {
    if (j==r-1) {
        runs[2*j]=left;
        // Any X composition can be rotated to a lexicographically largest one.
        for (int i=1; i<r; ++i) {
            for (int k=0; k<r; ++k) {
                if (runs[2*((i+k)%r)]>runs[2*k]) return;
                if (runs[2*((i+k)%r)]<runs[2*k]) break;
            }
        }
        placeY(y,0);
        return;
    }
    for (int z=1; z<=left-(r-1-j); ++z) {
        runs[2*j]=z;
        placeX(left-z,j+1);
    }
}

int main(int argc, char **argv) {
    if (argc!=5) return 2;
    x=atoi(argv[1]); y=atoi(argv[2]);
    int maxruns=atoi(argv[3]);
    target=y-atoi(argv[4]);
    if (maxruns<1 || maxruns>limit || maxruns>min(x,y) ||
        min(x,y)<target || target<1 || max(x,y)>60) return 2;
    for (r=1; r<=maxruns; ++r) {
        checked=0;
        placeX(x,0);
        cout<<x<<" "<<y<<" "<<r<<" "<<checked<<" score >= "<<target<<endl;
    }
}
