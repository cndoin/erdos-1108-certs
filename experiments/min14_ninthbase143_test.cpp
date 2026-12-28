// Verify the classes by the direct equation and repeat with 19 and 27 exchanged.
#define NINTH143_CONTROL
#include "min14_ninthbase143.cpp"
using namespace ninth143;

int main(){
    const Split split{{2,27,37,127,163,181,271,379},{7,13,19,73,109,199,307,397},
                      50803200,50552832,433,487};
    const Job job{9,2,240000,split};
    Rules control(job),original(job9);
    check(control.period==original.period && control.limit==original.limit);
    for(int m=2;m<=bound;m++)if(!control.good[m].empty()){
        U d=959920164403200UL,f=1;
        for(U i=1;i<=143;i++){
            U g=std::gcd(i,d);
            f=f*(i/g)%m;
            d/=g;
        }
        check(d==1);
        int target=(f+646354171)%m;
        std::vector<unsigned char> valid(m);
        for(int y=1;y<m;y++){
            int a=1;
            for(int k=0;k<9;k++)a=a*y%m;
            for(int x=1;x<m;x++)if(a*x%m*x%m==target)valid[x]=1;
        }
        check(control.good[m]==valid && original.good[m]==valid);
    }
    auto a=control.build(split.left,control.c,control.t,split.na);
    auto b=control.build(split.right,control.t,control.c,split.nb);
    Counts x=run(control,a,b,0),y=run(control,a,b,control.period);
    check(x.pairs+y.pairs==2402427902UL && x.first+y.first==266290997UL &&
          x.second+y.second==29530018UL && x.hits==0 && y.hits==0);
    std::cout<<"Ninth-power equations and alternate CRT split passed\n";
}
