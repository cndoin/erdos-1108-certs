// In the remaining 357 case at 143 compare the primes of exponents 3 and 7.
// The two builds use different local equations, CRT periods and directions.
#include <gmpxx.h>
#include <array>
#include <algorithm>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <utility>
#include <vector>

using U=unsigned long;
using Z=mpz_class;
static_assert(sizeof(U)==8);
constexpr U K=27UL<<44, stop=8356608381580584UL;
constexpr int base[]={2,3,7,25,11,31,41,61,71};
constexpr U step=2UL*3*7*25*11*31*41*61*71;
#ifdef FIFTH_REVERSE
constexpr U lift=131, other=101;
constexpr bool reverse_run=true;
#else
constexpr U lift=101, other=131;
constexpr bool reverse_run=false;
#endif
constexpr int filters[]={other,151,181,191,211,241,251,271,281,311};
constexpr U T=step*lift,blocks=stop/T+1,words=(blocks+63)/64;
constexpr U last=997;
using Mask=std::array<U,words>;
using Grid=std::array<std::vector<unsigned char>,last+1>;
std::vector<Mask> masks[10];
Grid coset,ok;
std::vector<int> moduli,tail;
void check(bool b){if(!b)throw std::logic_error("357 comparison");}
U power(U a,int n,U m){
    U x=1;
    while(n--)x=x*a%m;
    return x;
}
Z big(U a,U n){
    Z t;
    mpz_ui_pow_ui(t.get_mpz_t(),a,n);
    return t;
}
void prepare(){
    Z y=0,f;
    for(int i:{14,17,24,143}){mpz_fac_ui(f.get_mpz_t(),i);y+=f;}
    check(y%959920164403200UL==0);
    y/=959920164403200UL;
    check(big(K,5)*big(stop,10)<y && big(K,5)*big(stop+1,10)>=y);
    for(U m=2;m<=last;m++){
        bool prime=true;
        for(U d=2;d*d<=m;d++)if(m%d==0)prime=false;
        if(m!=25 && m!=2 && m!=3 && m!=7 && (!prime || m%5!=1))continue;
        if(m>311)tail.push_back(m);
        else check((T%m==0)+std::count(filters,filters+10,m)==1);
        moduli.push_back(m);
        U z=mpz_fdiv_ui(y.get_mpz_t(),m);
        check(std::gcd(z,m)==1);
        coset[m].assign(m,0);
        ok[m].resize(m);
        for(U i=1;i<m;i++)if(std::gcd(i,m)==1)
            coset[m][power(z,reverse_run?1:2,m)*power(i,5,m)%m]=1;
    }
}

bool local(int delta){
    // x is the smaller prime. The signed difference is p-r.
    for(U m:moduli){
        std::fill(ok[m].begin(),ok[m].end(),0);
        for(U x=1;x<m;x++){
            U p=(x+std::max(0,delta))%m,r=(x+std::max(0,-delta))%m;
            if(std::gcd(p*r,m)!=1)continue;
            if(reverse_run){
                ok[m][x]=coset[m][power(p,3,m)*power(r,7,m)%m];
            }else{
                // Use p/r in Y^2 times the unit fifth powers.
                U inv=power(r,m==25?19:m-2,m);
                check(inv*r%m==1);
                ok[m][x]=coset[m][p*inv%m];
            }
        }
        if(!std::count(ok[m].begin(),ok[m].end(),1))return false;
    }
    return true;
}

void tables(){
    for(U j=0;j<10;j++){
        U m=filters[j];
        masks[j].assign(m,Mask{});
        for(U x=0;x<m;x++)for(U k=0;k<blocks;k++){
            U i=reverse_run?blocks-1-k:k;
            if(ok[m][(x+i*(T%m))%m])masks[j][x][k/64]|=1UL<<(k%64);
        }
    }
}

template<size_t... I>
inline void scan(U x,U& pass,U& hits,std::index_sequence<I...>){
    const U* b[]={masks[I][x%filters[I]].data()...};
    alignas(64) U keep[words];
    U any=0;
    #pragma omp simd reduction(|:any)
    for(U k=0;k<words;k++){
        keep[k]=(b[I][k]&...);
        any|=keep[k];
    }
    if(!any)return;
    for(U k=0;k<words;k++)for(U t=keep[k];t;t&=t-1){
        U j=k*64+__builtin_ctzl(t);
        check(j<blocks);
        U m=x+T*(reverse_run?blocks-1-j:j);
        if(m<=K || m>stop)continue;
        ++pass;
        bool good=true;
        for(U q:tail)if(!ok[q][m%q]){good=false;break;}
        if(good)++hits;
    }
}

void interval(int delta){
    if(!local(delta)){
        std::cout<<delta<<",0,0,0"<<std::endl;
        return;
    }
    U period=1;
    std::vector<U> v{0};
    for(U m:base){
        std::vector<U> next;
        U n=v.size()*std::count(ok[m].begin(),ok[m].end(),1);
        next.reserve(n);
        for(U j=0;j<m;j++)for(U x:v)if(ok[m][(x+period*j)%m])next.push_back(x+period*j);
        check(n==next.size());
        v.swap(next);
        period*=m;
    }
    check(period==step && v.front()>0 && v.back()<step);
    std::vector<U> more[lift];
    for(U x=0;x<lift;x++)for(U i=0;i<lift;i++)
        if(ok[lift][(x+i*step)%lift])more[x].push_back(i*step);
    tables();
    U rows=0,pass=0,hits=0;
    #pragma omp parallel for schedule(static) reduction(+:rows,pass,hits)
    for(U i=0;i<v.size();i++){
        for(U offset:more[v[i]%lift]){
            ++rows;
            scan(v[i]+offset,pass,hits,std::make_index_sequence<10>{});
        }
    }
    check(rows==v.size()*std::count(ok[lift].begin(),ok[lift].end(),1));
    std::cout<<delta<<','<<v.size()<<','<<pass<<','<<hits<<std::endl;
    check(hits==0);
}

int main(){
    prepare();
    std::cout<<"p_minus_r,base_classes,through311,through997"<<std::endl;
    for(int i=2;i<=120;i+=2)for(int sign:{-1,1})interval(sign*i);
}
