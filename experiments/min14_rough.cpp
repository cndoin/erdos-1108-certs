// Independent trial-divisor coverage, without using a primorial library call.
// g++ -std=c++17 -O3 min14_rough.cpp -lgmpxx -lgmp -o /tmp/min14-rough
#include <gmpxx.h>
#include <algorithm>
#include <iostream>
#include <vector>

using Z = mpz_class;
constexpr unsigned B = 1000000000;
constexpr unsigned indices[] = {89,117,129,132,142,143,149,172,173,181,185,200,210,230,232,261,272};

Z product(const std::vector<unsigned>& values, size_t i, size_t j) {
    if (j-i<=24) {
        Z v=1;
        for (;i<j;++i) v*=values[i];
        return v;
    }
    size_t mid=(i+j)/2;
    return product(values,i,mid)*product(values,mid,j);
}

int main(){
    Z D("959920164403200"), all=1;
    auto fac=[](unsigned n){Z x; mpz_fac_ui(x.get_mpz_t(),n); return x;};
    Z prefix=fac(14)+fac(17)+fac(24);
    for(unsigned d:indices){
        Z s=prefix+fac(d);
        if(s%D!=0)return 1;
        all*=s/D;
    }
    unsigned count=0;
    std::vector<unsigned> primes;
    for(unsigned lo=0;lo<=B;lo+=1000000){
        unsigned hi=std::min(B+1,lo+1000000);
        std::vector<bool> composite(hi-lo);
        for(unsigned p=2;p*p<hi;++p)
            for(unsigned j=std::max(p*p,((lo+p-1)/p)*p);j<hi;j+=p)
                composite[j-lo]=true;
        primes.clear();
        for(unsigned j=std::max(lo,2u);j<hi;++j)
            if(!composite[j-lo])primes.push_back(j);
        count+=primes.size();
        Z block=product(primes,0,primes.size());
        if(gcd(block,all)!=1){std::cerr<<"failed at "<<lo<<'\n';return 2;}
    }
    std::cout<<"primes "<<count<<" bound "<<B<<" gcd 1\n";
    return count==50847534?0:3;
}
