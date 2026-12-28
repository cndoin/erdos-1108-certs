// Fixed d=143. In Y=x^3 y^7, test x through 183000*10^18.
#define DOUBLE143_CONTROL
#include "min14_double143.cpp"
namespace seven143 {
using namespace double143;
// Move the unit test at 3 from right to left to halve the window width.
const Split split{{2,49,29,197,239,281,379,3},{43,71,113,127,211,337},
                  98703360,24883200,421,449};
const Job test{7,3,183000,split};
struct Result{
    U pairs=0,passed=0,hits=0,divisors=0;
    std::string example;
};
Result segment(const Rules& r,const std::vector<U>& a,const std::vector<U>& b,
               U lo,U hi,W offset){
    Batch batch(r,b,offset);
    // Decreasing left classes move both cutoffs monotonically to the right.
    auto cutoff=[&](W x,W top){
        if(x>top)return U(0);
        W stop=(top-x)/r.t;
        if(stop>=r.c)return b.size();
        return U(std::upper_bound(b.begin(),b.end(),U(stop))-b.begin());
    };
    U i=cutoff(W(r.c)*a[hi-1],offset);
    U j=cutoff(W(r.c)*a[hi-1],offset+r.limit);
    for(U k=hi;k>lo;--k){
        W x=W(r.c)*a[k-1];
        while(i<b.size() && x+W(r.t)*b[i]<=offset)++i;
        if(j<i)j=i;
        while(j<b.size() && x+W(r.t)*b[j]<=offset+r.limit)++j;
        if(i<j)batch.append(x,i,j);
    }
    batch.flush();
    return {batch.pairs,batch.passed,batch.hits,batch.divisors,batch.example()};
}
}
#ifndef SEVEN143_CONTROL
int main(){
    using namespace seven143;
    Rules r(test);
    auto a=r.build(split.left,r.c,r.t,split.na);
    auto b=r.build(split.right,r.t,r.c,split.nb);
    constexpr U pieces=64;
    check(a.size()%pieces==0);
    U step=a.size()/pieces;
    std::cout<<"wrap,first,stop,pairs,after_five,through599,first_survivor,divisors"<<std::endl;
    for(U j=0;j<=1;++j)for(U base=0;base<pieces;base+=8){
        std::array<Result,8> group;
        #pragma omp parallel for schedule(static)
        for(int i=0;i<8;++i){
            U lo=(base+i)*step;
            group[i]=segment(r,a,b,lo,lo+step,j*r.period);
        }
        for(U i=0;i<8;++i){
            U lo=(base+i)*step;
            auto& s=group[i];
            std::cout<<j<<','<<lo<<','<<lo+step<<','<<s.pairs<<','<<s.passed<<','
                     <<s.hits<<','<<s.example<<','<<s.divisors<<std::endl;
            check(!s.divisors);
        }
    }
}
#endif
