// A necessary lower bound for the squarefree b in R = a^2 b^3.
// Compile with g++ -std=c++17 -O3 min14_kernel.cpp -lgmpxx -lgmp
#include <gmpxx.h>
#include <cstdint>
#include <iostream>
#include <vector>
using U = std::uint64_t;
constexpr U limit = 10000000000000ULL;
constexpr U c = 646354171;
constexpr int indices[] = {89,117,129,132,142,143,149,172,173,181,185,200,210,230,232,261,272};
struct Filter {
    int p;
    bool ok[90]{};
    explicit Filter(int prime):p(prime) {
        for(int i=1;i<p;++i) ok[(c*i*i)%p]=true;
    }
};
int main(){
    static_assert(sizeof(unsigned long)>=8);
    const mpz_class D("959920164403200");
    auto fac=[](int n){mpz_class x;mpz_fac_ui(x.get_mpz_t(),n);return x;};
    if(fac(14)+fac(17)+fac(24)!=D*c)return 1;
    std::vector<Filter> filters;
    for(int p=3;p<=89;p+=2){
        bool prime=true;
        for(int j=2;j*j<=p;++j)if(p%j==0)prime=false;
        if(prime)filters.emplace_back(p);
    }
    std::vector<mpz_class> values;
    for(int d:indices){
        mpz_class t=fac(d);
        if(t%D!=0)return 2;
        mpz_class R=t/D+c;
        if(R%8!=3 || gcd(R,D)!=1)return 3;
        for(auto &f:filters)if(R%f.p!=c%f.p || c%f.p==0)return 4;
        values.push_back(R);
    }
    // CRT expansion, keeping all unit square classes times c.
    U step=8;
    std::vector<U> bases{3};
    for(auto &f:filters){
        if(f.p>29)break;
        std::vector<U> next;
        for(U r:bases)for(int k=0;k<f.p;++k){
            U v=r+step*k;
            if(f.ok[v%f.p])next.push_back(v);
        }
        bases.swap(next);
        step*=f.p;
    }
    U tested=0, survivors=0;
    for(U start:bases)for(U b=start;b<=limit;b+=step){
        ++tested;
        bool ok=true;
        for(const auto &f:filters)if(f.p>29 && !f.ok[b%f.p]){ok=false;break;}
        if(!ok)continue;
        ++survivors;
        mpz_class cube=b;
        cube*=b;cube*=b;
        for(const auto &R:values)if(R%cube==0){
            std::cerr<<"unresolved b="<<b<<'\n';return 5;
        }
    }
    std::cout<<"limit "<<limit<<" classes "<<bases.size()<<" step "<<step
             <<" scanned "<<tested<<" cube checks per index "<<survivors<<'\n';
    return 0;
}
