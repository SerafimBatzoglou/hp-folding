// Exercise all best-score entries, including incoming spent states.
// This differential test is independent of the proof checker.
#define SQUARE_FOLD_PATHS_ONLY
#include "paths.cpp"
#include "lane_tracer.h"
#include <random>

namespace {
std::uint64_t entries=0,draws=0,outside=0;
void compare(){
    target=100;
    assert(path().empty());
    auto& tracer=gate::tracer;
    tracer.fill(n,0,color,unit);
    int score=0;
    for(int d=1;d<n;d++)for(int i=0;i<n;i++){
        int j=i+d;
        for(int f=0;f<2;f++)for(int b=0;b<2;b++){
            int scalar=table[i][j].best[b][f].value;
            auto v=tracer.at(d).best[b][f][i];
            assert(scalar<0 ? v==0 : v==scalar+gate::bias);
            ++entries;
        }
        if(color[i]!=color[j]){
            int scalar=table[i][j].fixed[1].value;
            assert(tracer.at(d).fixed[i]==scalar+gate::bias);
            score=std::max(score,scalar-(d==n-1 && unit[j%n]!=0));
            ++entries;
        }
    }
    target=std::min(score,21);
    if(target>=2){
        auto root=tracer.fill(n,target,color,unit);
        std::uint64_t out[5];
        if(!tracer.trace(root,target,out)){
            // Two or more simultaneously known long odd gaps can
            // leave too few vacant low bits for the padding.
            int extra=0;
            for(int i=0;i<n;i++)extra+=color[i]!=color[i+1]&&unit[i]==0;
            assert(extra>=2);
            ++outside;
            return;
        }
        assert(out[1] || out[2]);
        assert(__builtin_popcountll(out[3])+__builtin_popcountll(out[4])==target+1);
        ++draws;
    }
}
}
int main(){
    // A swap across two unit gaps releases both rays even after a slide.
    std::string reg="111111111111111100111110100000000000000000";
    std::string tags="00000000000000010?0000??10000000000000000?";
    n=int(reg.size());
    for(int i=0;i<n;i++){
        color[i]=color[n+i]=reg[i]-'0';
        unit[i]=tags[i]=='?'?-1:tags[i]-'0';
    }
    compare();
    assert(target>=20);
    std::mt19937_64 random(411153);
    for(int rep=0;rep<10000;++rep){
        n=5+random()%52;
        for(int i=0;i<n;++i)color[i]=color[n+i]=int(random()&1);
        for(int i=0;i<n;++i)unit[i]=color[i]==color[i+1]?0:int(random()%3)-1;
        compare();
    }
    std::cout<<entries<<" entries compared, "<<draws<<" paths reconstructed, "
             <<outside<<" unencodable outside the single-long domain\n";
}
