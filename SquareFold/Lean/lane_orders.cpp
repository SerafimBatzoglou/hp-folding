// Untrusted producer of disjoint key intervals and spacing witnesses.
// All left endpoints are multiples of 2^k. The fixed bit at rank zero
// is used only in projections. A residual interval is marked explicitly.
#define SQUARE_FOLD_PATHS_ONLY
#include "paths.cpp"
#include <cstdint>
#include <cstdlib>
#include <fstream>
#ifdef USE_LANE_GATE
#include "lane_gate.h"
#endif

namespace {
using U = std::uint64_t;
int pop, length;
long long probes=0, drops=0, dead=0, singles=0, splits=0, missing=0, paths=0;
std::ostream *dest;

std::string sample(const std::string &word) {
    ++probes;
    n=static_cast<int>(word.size());
    if (n<2*(target/3+1)) return "";
    assert(n<=limit);
    for(int i=0;i<n;i++){
        color[i]=color[i+n]=word[i]-'0';
        unit[i]=word[i]==word[(i+1)%n] ? 0 : -1;
    }
    leaves=0;
#ifdef USE_LANE_GATE
    auto [j,k]=gate::table.find(n,target,color);
    if(j==-1)return "";
    if(j==-2){
        leaves=1;
        auto p=path();
        assert(!p.empty());
        return p;
    }
    assert(j!=k && unit[j]<0 && unit[k]<0);
    unit[j]=0;
    auto outer=path();
    unit[j]=-1; unit[k]=0;
    auto inner=path();
    unit[j]=unit[k]=1;
    auto both=path();
    assert(!outer.empty() && !inner.empty() && !both.empty());
    leaves=3;
    return "(.branch "+std::to_string(j)+" (.branch "+std::to_string(k)+" "+both+" "+
        inner+") "+outer+")";
#else
    return tree();
#endif
}

bool projection(int k,U base,const std::string &suffix,int a,int b) {
    // A reserved one precedes the a zeros and b ones.
    for (int pass=0;pass<2;++pass) {
        bool one=(a<b) ^ bool(pass);
        int i=one?0:a, j=one?b:0;
        auto z=sample("1"+std::string(i,'0')+std::string(j,'1')+suffix);
        if (!z.empty()){
            ++singles;paths+=leaves;
            *dest<<k<<' '<<base<<" P "<<i<<' '<<j<<'\t'<<z<<'\n';
            return true;
        }
    }
    if (a && b){
        auto attempt=[&](int i,int j) {
            auto left=sample("1"+std::string(i,'0')+std::string(j,'1')+suffix);
            if (left.empty()) return false;
            int first=leaves;
            auto right=sample(std::string(b-j+2,'1')+std::string(a-i+1,'0')+suffix);
            if (!right.empty()){
                ++splits;paths+=first+leaves;
                *dest<<k<<' '<<base<<" P "<<i<<' '<<j<<'\t'<<left<<'\t'<<right<<'\n';
                return true;
            }
            return false;
        };
        int i=(a+1)/2,j=b/2+1;
        if(attempt(i,j))return true;
#ifdef EXTRA_SPLITS
        for(int step=1;step<std::max(a,b);++step){
            for(int delta:{step,-step}){
                if(i+delta>=1 && i+delta<=a && j-delta>=1 && j-delta<=b &&
                    attempt(i+delta,j-delta))return true;
            }
        }
#endif
    }
    return false;
}

void visit(const std::string &suffix,U base,int r) {
    int k=length-static_cast<int>(suffix.size());
    if(k==10 && !(base&((U(1)<<17)-1))) dest->flush();
    if(k==length-10){
        std::cerr<<"prefix "<<(base>>k)<<" probes "<<probes<<" paths "<<paths
                 <<" residual "<<missing<<'\n';
        dest->flush();
    }
    if(r<1 || r>k){
        ++dead;*dest<<k<<' '<<base<<" D\n";return;
    }
    U mask=(U(1)<<length)-1;
    U hi=base+((U(1)<<k)-1);
    for(int shift=1;shift<length;++shift){
        for(int dual=0;dual<2;++dual) {
            U z=dual?mask-base:hi;
            if(((z>>shift)|((z<<(length-shift))&mask))<base){
                ++drops;
                *dest<<k<<' '<<base<<" R "<<shift<<' '<<dual<<'\n';return;
            }
        }
    }
    int a=k-r,b=r-1;
    if((!a || !b || k<=pop+1) && projection(k,base,suffix,a,b)) return;
    if(!a || !b){
        ++missing;*dest<<k<<' '<<base<<" X\n";return;
    }
    visit("0"+suffix,base,r);
    visit("1"+suffix,base+(U(1)<<(k-1)),r-1);
}
} // namespace

int main(int argc,char**argv){
    if(argc!=3)return 2;
    pop=std::atoi(argv[1]);target=std::atoi(argv[2]);
    if(pop<7 || pop>28 || target<2 || target>pop)return 2;
    length=2*pop;budget=3;
    std::ios::sync_with_stdio(false);
    dest=&std::cout;
    visit("",0,pop);
    dest->flush();
    std::cerr<<"m "<<pop<<" target "<<target<<" probes "<<probes<<" drops "<<drops
        <<" dead "<<dead<<" singles "<<singles<<" splits "<<splits
        <<" paths "<<paths<<" residual "<<missing<<'\n';
    return *dest?0:1;
}
