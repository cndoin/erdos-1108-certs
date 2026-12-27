// Independent trial-divisor coverage, without using a primorial library call.
// g++ -fopenmp -std=c++17 -O3 min14_rough40.cpp -lgmpxx -lgmp -o /tmp/min14-rough40
#include <gmpxx.h>
#include <algorithm>
#include <iostream>
#include <vector>

using Z = mpz_class;
constexpr unsigned long B = 10000000000UL;
constexpr unsigned long indices[] = {89,117,129,132,142,143,149,172,173,181,185,200,210,230,232,261,272};

Z product(const std::vector<unsigned long>& values, size_t i, size_t j) {
    if (j-i<=24) {
        Z v=1;
        for (;i<j;++i) v*=values[i];
        return v;
    }
    size_t mid=(i+j)/2;
    return product(values,i,mid)*product(values,mid,j);
}

int main(int argc,char** argv){
    const bool upper=argc==2 && std::string(argv[1])=="--upper";
    const bool final_range=argc==2 && std::string(argv[1])=="--final";
    if(argc!=1 && !upper && !final_range)return 4;
    const unsigned long start=final_range?2*B:(upper?B:0), end=final_range?4*B:start+B;
    Z D("959920164403200"), all=1;
    auto fac=[](unsigned long n){Z x; mpz_fac_ui(x.get_mpz_t(),n); return x;};
    Z prefix=fac(14)+fac(17)+fac(24);
    for(unsigned long d:indices){
        Z s=prefix+fac(d);
        if(s%D!=0)return 1;
        all*=s/D;
    }
    std::vector<unsigned long> base;
    for(unsigned long i=2;i*i<=end;++i){
        bool prime=true;
        for(auto p:base){
            if(p*p>i)break;
            if(i%p==0){prime=false;break;}
        }
        if(prime)base.push_back(i);
    }
    unsigned long count=0;
    static_assert(sizeof(unsigned long)>=8);
    unsigned long failures=0;
    #pragma omp parallel for schedule(dynamic) reduction(+:count,failures)
    for(unsigned long lo=start;lo<=end;lo+=1000000){
        unsigned long hi=std::min(end+1,lo+1000000);
        std::vector<bool> composite(hi-lo);
        for(unsigned long p:base)
            for(unsigned long j=std::max(p*p,((lo+p-1)/p)*p);j<hi;j+=p)
                composite[j-lo]=true;
        std::vector<unsigned long> primes;
        for(unsigned long j=std::max(lo,2ul);j<hi;++j)
            if(!composite[j-lo])primes.push_back(j);
        count+=primes.size();
        Z block=product(primes,0,primes.size());
        if(gcd(block,all)!=1){std::cerr<<"failed at "<<lo<<'\n';++failures;}
    }
    if(failures)return 2;
    std::cout<<"primes "<<count<<" bound "<<end<<" gcd 1\n";
    if(final_range)return count==1711955433UL-882206716UL?0:3;
    return count==(upper?882206716UL-455052511UL:455052511UL)?0:3;
}
