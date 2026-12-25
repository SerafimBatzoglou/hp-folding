// Exhaust the projected circular lists left by the switch table.
#define TWO_RUN_CHECK
#include "check_universal.cpp"

int r, large, small, bit[2][maxN];

bool robust(int k, int depth) {
    ++nodes;
    if (guaranteed(goal) >= goal) return true;
    while (k < n && mark[k] != -1) ++k;
    if (k == n || !depth) return false;
    for (int b = 0; b <= 1; ++b) {
        setmark(k, b);
        if (!robust(k + 1, depth - 1)) return false;
    }
    setmark(k, -1);
    return true;
}

void verify_order() {
    ++words;
    n = 0;
    for (int i = 0; i < r; ++i) {
        for (int j = 0; j < 2; ++j) {
            col[n++] = j;
            if (bit[j][i]) col[n++] = j;
        }
    }
    for (int i = 0; i < n; ++i) col[n + i] = col[i];
    for (int i = 0; i < n; ++i) setmark(i, col[i] == col[i+1] ? 0 : -1);
    if (!robust(0, 6)) {
        for (int i = 0; i < n; ++i) cerr << col[i];
        cerr << " missed target " << goal << endl;
        exit(1);
    }
}

void enumerate(int arm, int k, int left) {
    if (left < 0 || left > r-k) return;
    if (k < r) {
        for (int b = 0; b < 2; ++b) {
            bit[arm][k] = b;
            enumerate(arm, k + 1, left - b);
        }
    } else if (arm) {
        verify_order();
    } else {
        // The first list is a greatest cyclic rotation.
        for (int i = 1; i < r; ++i) {
            int j = 0;
            while (j < r && bit[0][j] == bit[0][(i+j) % r]) ++j;
            if (j < r && bit[0][j] < bit[0][(i+j) % r]) return;
        }
        enumerate(1, 0, small);
    }
}

int main() {
    while (cin >> r >> large >> small >> goal) {
        if (r < 1 || r > maxN / 2 || small < 0 || large < small ||
            large > r || 2*r + large + small > maxN || goal <= 0) return 2;
        words = nodes = 0;
        enumerate(0, 0, large);
        cout << r << " " << large << " " << small << " " << goal << " "
             << words << " " << nodes << endl;
    }
    return 0;
}
