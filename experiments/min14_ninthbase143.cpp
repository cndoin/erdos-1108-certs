// Fixed d=143, Y = x^2 y^9. Test the ninth-power class of x.
// Use the signed sum of two CRT representatives from min14_cosets143.cpp.
#define COSETS143_CONTROL
#include "min14_cosets143.cpp"
namespace ninth143 {
using namespace fixed143;
// The two small cubic filters 7 and 13 supplement the ninth-power tests.
const Split split9{{2,19,37,127,163,181,271,379},{7,13,27,73,109,199,307,397},
                    50803200,50552832,433,487};
const Job job9{9,2,240000,split9};
}
#ifndef NINTH143_CONTROL
int main(){
    using namespace ninth143;
    Rules r(job9);
    auto a=r.build(split9.left,r.c,r.t,split9.na);
    auto b=r.build(split9.right,r.t,r.c,split9.nb);
    std::cout<<"d,e,limit_1e18,wrap,left_classes,right_classes,pairs,after_first,after_second,through599,first_survivor,divisors"<<std::endl;
    for(int j=0;j<=1;++j){
        Counts s=run(r,a,b,r.period*j);
        std::cout<<job9.d<<','<<job9.e<<','<<job9.units<<','<<j<<','<<a.size()<<','<<b.size()
                 <<','<<s.pairs<<','<<s.first<<','<<s.second<<','<<s.hits<<','<<s.example()<<','<<s.divisors<<std::endl;
        check(!s.divisors);
    }
}
#endif
