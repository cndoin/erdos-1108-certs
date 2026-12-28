// The fifth exponent in the three radical comparisons at d = 143.
// Pure congruence check on a fixed polynomial, with no test of divisors of Y.
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
#include <gmpxx.h>
using U=unsigned long;
using Z=mpz_class;
static_assert(sizeof(U)==8);
void check(bool a){if(!a)throw std::logic_error("fifth exponent check");}
constexpr U K=27UL<<44,D=959920164403200UL;
constexpr int pre[]={2,9,5,7,13,19,31,37,43};
#ifdef RAD3_ALT
constexpr int lift=61,first=67;
constexpr bool down=true;
#else
constexpr int lift=67,first=61;
constexpr bool down=false;
#endif
constexpr int primes[]={first,73,79,97,103,109,127,139,151,157};
constexpr U step=2UL*9*5*7*13*19*31*37*43,T=step*lift;
constexpr U cap=416;
using Mask=std::array<U,cap>;
std::vector<Mask> tab[10];
std::vector<unsigned char> good[998];
std::vector<int> tail;
Z power(Z n,U e){Z r;mpz_pow_ui(r.get_mpz_t(),n.get_mpz_t(),e);return r;}
U root(Z n,U e){
    Z r;mpz_root(r.get_mpz_t(),n.get_mpz_t(),e);
    check(mpz_fits_ulong_p(r.get_mpz_t()) && power(r,e)<=n && power(r+1,e)>n);
    return r.get_ui();
}
const Z Y=[](){
    Z y=0,f;
    for(int j:{14,17,24,143}){mpz_fac_ui(f.get_mpz_t(),j);y+=f;}
    check(y%D==0);
    y/=D;
    return y;
}();

bool rules(U a,U b,int delta){
    tail.clear();
    for(int p=2;p<=997;p++){
        bool prime=true;
        for(int j=2;j*j<=p;j++)if(p%j==0)prime=false;
        if((!prime || (p>5 && p%3!=1)) && p!=9)continue;
        if(p==3)continue;
        int c=mpz_fdiv_ui(Y.get_mpz_t(),p);
        check(std::gcd(c,p)==1);
        std::vector<bool> cubes(p);
        for(int j=1;j<p;j++)if(std::gcd(j,p)==1)cubes[c*b*b%p*j%p*j%p*j%p]=true;
        good[p].assign(p,0);
        for(int j=1;j<p;j++)if(std::gcd(j,p)==1){
            U z=(a*j*j+U(p)*256-delta)%p;
            U x=U(j)*j%p;
            if(cubes[x*x%p*j%p*z%p*z%p])good[p][j]=1;
        }
        if(std::count(good[p].begin(),good[p].end(),1)==0)return false;
        if(p>157)tail.push_back(p);
        else check((T%p==0)+std::count(primes,primes+10,p)==1);
    }
    return true;
}

std::vector<U> classes(){
    U m=1;
    std::vector<U> v{0};
    for(int p:pre){
        std::vector<U> next;
        U n=v.size()*std::count(good[p].begin(),good[p].end(),1);
        next.reserve(n);
        for(int j=0;j<p;j++)for(U r:v)if(good[p][(r+m*j)%p])next.push_back(r+m*j);
        m*=p;
        check(next.size()==n);
        v.swap(next);
    }
    check(m==step && v.front()>0 && v.back()<step);
    return v;
}

void prepare(U words){
    for(int i=0;i<10;i++){
        U p=primes[i];
        tab[i].resize(p);
        for(U j=0;j<p;j++){
            auto &row=tab[i][j];
            row.fill(0);
            U add=down?p-T%p:T%p;
            for(U k=0;k<64*words;k++)
                if(good[p][(j+add*k)%p])row[k/64]|=1UL<<(k%64);
        }
    }
}

template<size_t... I>
inline void test(U v,U lo,U hi,U words,U& passed,U& hits,std::index_sequence<I...>){
    const U* m[]={tab[I][v%primes[I]].data()...};
    alignas(64) U keep[cap];
    U any=0;
    #pragma omp simd reduction(|:any)
    for(U j=0;j<words;j++){
        keep[j]=(m[I][j]&...);
        any|=keep[j];
    }
    if(!any)return;
    for(U j=0;j<words;j++)for(U bits=keep[j];bits;bits&=bits-1){
        U jump=T*(64*j+__builtin_ctzl(bits));
        U r=down?v-jump:v+jump;
        if(r<=lo || r>hi)continue;
        ++passed;
        bool ok=true;
        for(int p:tail)if(!good[p][r%p]){ok=false;break;}
        if(ok)++hits;
    }
}

void sweep(U c,U d,U gap){
    U t=std::gcd(c*c*c,d),a=d/t,b=c*c*c/t;
    Z M=d*Y,G=power(10,gap);
    U hi=root(Y*M*M*b*b/(power(M-G,2)*a*a*power(K,6)),9);
    Z bound=G*a*hi*hi/M;
    check(bound>0 && bound<256);
    int stop=bound.get_si();
    for(int delta=-stop;delta<=stop;delta++){
        if(!delta || !rules(a,b,delta))continue;
        U lo=std::max(K,root((M*std::abs(delta)-1)/(G*a),2));
        check(lo<hi && hi<30000000000000000UL);
        U shift=down?hi-hi%T:lo-lo%T;
        U words=(down?shift+T-lo:hi-shift)/(64*T)+1;
        check(words>0 && words<=cap);
        if(down)check(shift>=64*words*T && shift+T-64*words*T<=lo);
        else check(shift+64*words*T>hi);
        prepare(words);
        auto v=classes();
        std::vector<U> more[lift];
        for(int j=0;j<lift;j++)for(int k=0;k<lift;k++)
            if(good[lift][(j+k*step)%lift])more[j].push_back(k*step);
        U rows=0,passed=0,hits=0;
        #pragma omp parallel for schedule(static) reduction(+:rows,passed,hits)
        for(U i=0;i<v.size();i++){
            for(U off:more[v[i]%lift]){
                ++rows;
                test(shift+v[i]+off,lo,hi,words,passed,hits,std::make_index_sequence<10>{});
            }
        }
        check(rows==v.size()*std::count(good[lift].begin(),good[lift].end(),1));
        std::cout<<c<<','<<delta<<','<<lo<<','<<hi<<','<<passed<<','<<hits<<std::endl;
        check(!hits);
    }
}

int main(){
    std::cout<<"c,delta,lower_exclusive,upper_inclusive,through157,through997"<<std::endl;
    sweep(30030,D,215);
    sweep(5005,65UL*65*77*77*77,210);
    sweep(1,1,202);
}
