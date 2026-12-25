// S110. Partition S101 at depth 16 by the final six bits of the prefix.
#define main prefix_original_main
#include "check_prefix.cpp"
#undef main

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    int shard = atoi(argv[2]);
    m = atoi(argv[1]);
    if (m < 17 || m > 30 || shard < 0 || shard >= 64) return 2;
    length = 2*m;
    goal = (6*m+13)/8;
    traceLeaves = true;
    words=nodes=bounds=failures=seen=lc=ac=refined=0;
    for (int prefix=shard; prefix<(1<<15); prefix+=64) {
        int ones=0;
        for (int i=0; i<16; ++i) {
            bits[i]=(prefix>>(15-i))&1;
            ones+=bits[i];
        }
        if (possible(14)) visit(16,m-16+ones,m-ones);
    }
    U total=0,passed=0;
    for (int i=16; i<=length; ++i) if (probed[i]) {
        cout<<"depth "<<m<<" "<<i<<" "<<probed[i]<<" "<<covered[i]<<"\n";
        total+=probed[i];
        passed+=covered[i];
    }
    cout<<"result "<<m<<" "<<goal<<" "<<total<<" "<<passed<<" "<<words
        <<" "<<nodes<<" "<<refined<<" "<<seen<<" "<<lc<<" "<<ac<<" "<<failures<<endl;
    return failures ? 1 : 0;
}
