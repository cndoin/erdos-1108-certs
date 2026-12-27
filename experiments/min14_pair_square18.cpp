// Exact necessary-condition sieve for R=(ab)^2*b, blocks of length 10^18.
// g++ -std=c++17 -O3 -march=native -fopenmp min14_pair_square18.cpp -lgmpxx -lgmp
#include <gmpxx.h>
#include <array>
#include <string>
#include <vector>
#include <iostream>
#include <cstdint>
#include <algorithm>
#include <stdexcept>
using U=std::uint64_t;
using Z=mpz_class;
using Wide=unsigned __int128;
std::string endpoint(int i){
    return i ? std::to_string(i)+std::string(18,'0') : "0";
}
constexpr U D=959920164403200ULL, C=646354171, LIMIT=1000000000000000000ULL;
constexpr U S=25878772920ULL, T=S*31*37;
// An extra word covers the partial period before a shifted interval.
constexpr int W=(LIMIT/T)/64+2;
static_assert(U(64)*W*T>LIMIT+T && U(64)*W*T<2*LIMIT);
constexpr int indices[]={142,143};
constexpr int N=sizeof(indices)/sizeof(int);
void check(bool a){if(!a)throw std::runtime_error("invariant failed");}
bool prime(int p){for(int k=2;k*k<=p;k++)if(p%k==0)return false;return p>=2;}
struct Filter{
    int p;
    bool good[600]{};
    Filter(int q, U residue):p(q){
        check(q<600 && residue%p);
        for(int j=1;j<p;j++)good[(residue%p)*j*j%p]=true;
    }
};
using Mask=std::array<U,W>;
alignas(64) Mask bits[90][90];
std::vector<Filter> extra[N];
std::array<Z,N> values;
std::vector<U> extensions[31*37];

void prepare(){
    static_assert(sizeof(unsigned long)>=8);
    auto f=[](unsigned n){Z x;mpz_fac_ui(x.get_mpz_t(),n);return x;};
    check(f(14)+f(17)+f(24)==Z(D)*C);
    for(int i=0;i<N;i++){
        Z x=f(indices[i]);check(x%D==0);
        values[i]=x/D+C;
        check(values[i]%8==3);
        for(int p=3;p<=599;p+=2)if(prime(p)){
            U r=mpz_fdiv_ui(values[i].get_mpz_t(),p);
            check(r);
            if(p<=89)check(r==C%p);
            else {if(p<=139)check(r==C%p);extra[i].emplace_back(p,r);}
        }
    }
    Filter a(31,C),b(37,C);
    for(int r=0;r<31*37;r++){
        for(U j=0;j<31*37;j++){
            U v=r+S*j;
            if(a.good[v%31]&&b.good[v%37])extensions[r].push_back(S*j);
        }
        check(extensions[r].size()==270);
    }
    for(int p=41;p<=89;p++)if(prime(p)){
        Filter h(p,C);
        for(int j=0;j<p;j++)for(int k=0;k<W*64;k++)
            if(h.good[(j+k*T)%p])bits[p][j][k/64]|=U(1)<<(k%64);
    }
}
inline void tail(Wide v,Wide lower,U &common,U &hits,U &shared){
    const auto &a=bits[41][v%41], &b=bits[43][v%43], &c=bits[47][v%47],
               &d=bits[53][v%53], &e=bits[59][v%59], &f=bits[61][v%61],
               &g=bits[67][v%67], &h=bits[71][v%71], &i=bits[73][v%73],
               &j=bits[79][v%79], &k=bits[83][v%83], &l=bits[89][v%89];
    Mask m;
    U any=0;
    for(int u=0;u<W;u++){
        m[u]=a[u]&b[u]&c[u]&d[u]&e[u]&f[u]&g[u]&h[u]&i[u]&j[u]&k[u]&l[u];
        any|=m[u];
    }
    if(!any)return;
    for(int u=0;u<W;u++)for(U mask=m[u];mask;mask&=mask-1){
        Wide z=v+T*(64*u+__builtin_ctzll(mask));
        if(z<=lower || z>lower+LIMIT)continue;
        common++;
        bool same=true;
        for(const auto &q:extra[0]){if(q.p>139)break;if(!q.good[z%q.p]){same=false;break;}}
        if(!same)continue;
        shared++;
        for(int t=0;t<N;t++){
            bool ok=true;
            for(const auto &q:extra[t])if(!q.good[z%q.p]){ok=false;break;}
            if(ok){
                hits++;
            }
        }
    }
}
int main(int argc,char **argv){
    bool extend=argc==2 && std::string(argv[1])=="--extend";
    bool upper=argc==2 && std::string(argv[1])=="--upper";
    bool ninth=argc==2 && std::string(argv[1])=="--ninth";
    bool tail3=argc==2 && std::string(argv[1])=="--tail3";
    if(argc!=1 && !extend && !upper && !ninth && !tail3)return 3;
    prepare();
    U step=8;
    std::vector<U> bases{3};
    for(int p=3;p<=29;p++)if(prime(p)){
        Filter f(p,C);
        std::vector<U> next;
        for(U v:bases)for(int j=0;j<p;j++)
            if(f.good[(v+step*j)%p])next.push_back(v+step*j);
        step*=p;
        bases.swap(next);
    }
    check(step==S && bases.size()==1995840);
    if(extend || upper || ninth || tail3)std::cout<<"lower_exclusive,upper_inclusive,classes,period,through89,through139,pair_hits\n";
    for(int block=tail3?21:ninth?7:upper?3:(extend?1:0);block<=(tail3?23:ninth?20:upper?6:(extend?2:0));block++){
        const Wide lower=Wide(block)*LIMIT;
        // Translate by full periods, preserving the filters through 37.
        const Wide shift=lower-lower%T;
        U common=0,hits=0,shared=0;
        #pragma omp parallel for reduction(+:common,hits,shared) schedule(static)
        for(int t=0;t<int(bases.size());t++){
            U r=bases[t];
            for(U off:extensions[r%(31*37)])tail(r+off+shift,lower,common,hits,shared);
        }
        if(extend || upper || ninth || tail3){
            std::cout<<endpoint(block)<<','<<endpoint(block+1)<<','<<bases.size()*270<<','<<T
                     <<','<<common<<','<<shared<<','<<hits<<std::endl;
        }else{
            std::cout<<"limit "<<LIMIT<<" classes "<<bases.size()*270<<" period "<<T
                     <<" through89 "<<common<<" through139 "<<shared<<" through599 pairs "<<hits<<'\n';
        }
        if(hits)return 1;
    }
    return 0;
}
