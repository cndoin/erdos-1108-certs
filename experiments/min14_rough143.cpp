// Fixed d=143 coverage with PrimeSieve 4.2 (pyprimesieve 0.1.6) and GMP.
#include <cstdint>
#include <iterator>
#include <PrimeSieve.h>
#include <gmpxx.h>
#include <algorithm>
#include <iostream>
using U=std::uint64_t;
static_assert(sizeof(unsigned long)>=8);

struct Check final : PrimeSieveCallback<U>{
    const mpz_class &r;
    U count=0,hits=0;
    explicit Check(const mpz_class &x):r(x){}
    void callback(U p) override{
        ++count;
        hits+=mpz_divisible_ui_p(r.get_mpz_t(),p)!=0;
    }
};

int main(int argc,char **argv){
    const bool upper=argc==2 && std::string(argv[1])=="--upper";
    const bool extend=argc==2 && std::string(argv[1])=="--extend";
    if(argc!=1 && !upper && !extend)return 3;
    constexpr U billion=1000000000UL;
    constexpr U bounds[]={0,40,150,500,800,1000,1800,3000,4500,5750,7000,8400};
    constexpr U pi[]={0,1711955433,6075437956,19308136142,30341383527,37607912018,66227858344,
                      108340298703,160161747327,202878502933,245277688804,292462199848};
    mpz_class sum=0, t, D("959920164403200");
    for(U n:{14,17,24,143}){
        mpz_fac_ui(t.get_mpz_t(),n);
        sum+=t;
    }
    if(sum%D!=0)return 1;
    const mpz_class r=sum/D;
    if(!upper)std::cout<<"lower_exclusive,upper_inclusive,primes,divisors\n";
    static_assert(std::size(bounds)==std::size(pi));
    const unsigned first=extend?7:(upper?6:1);
    const unsigned last=extend?std::size(bounds)-1:(upper?6:5);
    for(unsigned k=first;k<=last;k++){
        const U start=bounds[k-1]*billion,end=bounds[k]*billion;
        U count=0,hits=0;
        constexpr U width=100000000;
        #pragma omp parallel for schedule(dynamic) reduction(+:count,hits)
        for(U lo=start;lo<end;lo+=width){
            Check check(r);
            PrimeSieve sieve;
            sieve.generatePrimes(lo+1,std::min(end,lo+width),&check);
            count+=check.count;
            hits+=check.hits;
        }
        std::cout<<start<<','<<end<<','<<count<<','<<hits<<std::endl;
        if(count!=pi[k]-pi[k-1] || hits!=0)return 2;
    }
}
