// S138. Standalone probe for the four-mask link and slide recursion.
#include <iostream>
#include <string>
#include "ray_halves.h"
int main(){
    std::string s;
    while(std::cin>>s){
        int n=s.size(),g[128],p[129]={};
        assert(n<=64 && n%2==0);
        int odd=0;
        for(int i=0;i<2*n;++i){
            g[i]=s[i%n]-'0';
            assert(0<=g[i] && g[i]<=4);
            p[i+1]=p[i]+(g[i]?g[i]:2);
            if(i<n)odd+=p[i]%2;
        }
        assert(odd==n/2 && p[n]%2==0);
        std::cout<<ray_halves::count(n,g,p,2*n)<<'\n';
    }
}
