// Propose two-ray plans for fixed odd lengths, splitting even gaps
// only if needed. Refine.pay checks every proposed leaf in Lean.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>

namespace {
constexpr int limit=56;
const char* name[]={"stop","low","swap","link","high","right","left"};
struct Step {
    int value,op,x,y,mask;
};
Step table[limit][limit][4];
int n,tick[2*limit+1],target,tests;
std::string plan(const std::string& s){
    ++tests;
    for(int i=0;i<2*n;i++)tick[i+1]=tick[i]+(s[i%n]=='0'?2:s[i%n]-'0');
    for(int span=1;span<n;span++)for(int i=0;i<n;i++){
        int j=i+span;
        if((tick[j]-tick[i])%2==0)continue;
        auto top=table[i][span];
        for(int m=0;m<4;m++)top[m]={int(tick[j]-tick[i]>1),0,0,0,0};
        for(int x=i+1;x+1<j;++x){
            int d=tick[x]-tick[i];
            for(int y=x+1;y<j;++y){
                int e=tick[j]-tick[y];
                if((d^e)&1)continue;
                auto child=table[x%n][y-x];
                for(int m=0;m<4;++m){
                    auto take=[&](int op,int add,int k){
                        int score=1+add+child[k].value;
                        if(score>top[m].value)top[m]={score,op,x%n,y%n,k};
                    };
                    if(d%2){
                        if(std::min(d,e)>=3)take(1,0,3);
                        if((d==1||(m&1))&&(e==1||(m&2)))
                            take(2,(d>1)+(e>1),(d==1)+2*(e==1));
                    }else{
                        int l=d==2&&s[i]!='0',r=e==2&&s[y%n]!='0';
                        take(3,0,m|l|(2*r));
                        if(std::min(d,e)>=4)take(4,0,3);
                        if((m&2)&&((m&1)||l))take(5,1,2*r);
                        if((m&1)&&((m&2)||r))take(6,1,l);
                    }
                }
            }
        }
        if(top[3].value-(tick[i+n]-tick[j]==1)<target)continue;
        Step z=top[3];
        std::string text="(.rich ⟨"+std::to_string(i)+","+std::to_string(j%n)+",";
        int count=0;
        while(z.op){
            if(count>1)text+=",";
            auto p=std::to_string(z.x)+","+std::to_string(z.y);
            text+="⟨."+std::string(name[z.op])+","+p+","+p+"⟩";
            if(!count++)text+=",[";
            z=table[z.x][(z.y+n-z.x)%n][z.mask];
        }
        assert(count);
        return text+"]⟩)";
    }
    return "";
}

std::string tree(std::string s){
    if(tests>=8000)return "";
    auto best=plan(s);
    if(!best.empty())return best;
    auto k=s.find('0');
    if(k==std::string::npos)return "";
    s[k]='2';
    auto a=tree(s);
    if(a.empty())return "";
    s[k]='4';
    auto b=tree(s);
    if(b.empty())return "";
    return "(.even "+std::to_string(k)+" "+a+" "+b+")";
}
}
int main(){
    std::string s;
    while(std::cin>>target>>s){
        n=int(s.size());
        assert(n>2&&n<=limit&&target>1);
        tests=0;
        auto a=tree(s);
        std::cout<<(a.empty()?"-":a)<<std::endl;
        std::cerr<<"ray trials "<<tests<<" bytes "<<a.size()<<"\n";
    }
}
