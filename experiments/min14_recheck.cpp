// Independent quadratic-character replay. No multiprecision dependencies.
// g++ -O3 -march=native -std=c++17 -fopenmp min14_recheck.cpp -o /tmp/recheck
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using U=std::uint64_t;
constexpr U L=10000000000000000ULL;
constexpr U step=802241960520ULL; // 8 times the odd primes through 31
constexpr int words=1+L/step/64;
constexpr int idx[]={89,117,129,132,142,143,149,172,173,181,185,200,210,230,232,261,272};
constexpr U D=959920164403200ULL;
constexpr int C=646354171;
struct Mask {U w[words];};
Mask sieve[90][90];
unsigned accepts[600][600];
int power(int x,int n,int p){
    int a=1;
    while(n){if(n&1)a=a*x%p; x=x*x%p;n>>=1;}
    return a;
}
int fact(int n,int p){
    int a=1;for(int j=2;j<=n;++j)a=a*j%p;return a;
}
void require(bool b){if(!b)throw std::runtime_error("check failed");}
int main(){
    std::vector<int> ps;
    for(int n=3;n<600;n+=2){
        bool ok=true;
        for(int i=2;i<n;i++)if(n%i==0)ok=false;
        if(ok)ps.push_back(n);
    }
    // R = C + d!/D. At primes dividing D the factorial quotient vanishes
    // by Legendre's formula for d>=89. The same holds modulo eight.
    for(int p:ps){
        if(p<=89){
            int e=0;U v=D;
            while(v%p==0){v/=p;e++;}
            require(89/p>e && C%p);
        }
        if(p>31 && p<=89){
            for(int i=0;i<p;i++)for(int j=0;j<words*64;j++){
                U z=(i+j*step)%p;
                if(power(z*(C%p)%p,(p-1)/2,p)==1)
                    sieve[p][i].w[j/64]|=U(1)<<(j%64);
            }
        }
        if(p>89){
            for(int i=0;i<17;i++){
                int s=0;
                for(int n:{14,17,24,idx[i]})s+=fact(n,p);
                int r=s*power(D%p,p-2,p)%p;
                require(r!=0);
                for(int z=1;z<p;z++)if(power(z*r%p,(p-1)/2,p)==1)
                    accepts[p][z]|=1u<<i;
            }
        }
    }
    require(C%8==3 && D%(1u<<12)!=0 && 89/2>=11+3);
    std::vector<U> residues{3};
    U period=8;
    for(auto it=ps.rbegin();it!=ps.rend();it++){
        int p=*it;if(p>31)continue;
        std::vector<std::vector<U>> offset(p);
        for(int i=0;i<p;i++)for(int z=1;z<p;z++)
            if(power(z*(C%p)%p,(p-1)/2,p)==1)
                offset[i].push_back(period*((z+p-i)*power(period%p,p-2,p)%p));
        std::vector<U> next;
        next.reserve(residues.size()*(p-1)/2);
        for(U v:residues)for(U delta:offset[v%p])next.push_back(v+delta);
        period*=p;residues.swap(next);
    }
    require(period==step && residues.size()==29937600);
    std::vector<int> later;
    for(int p:ps)if(p>89)later.push_back(p);
    U common=0,matches=0;
    #pragma omp parallel for reduction(+:common,matches)
    for(int j=0;j<int(residues.size());j++){
        U v=residues[j];
        Mask keep=sieve[37][v%37];
        for(int p:{41,43,47,53,59,61,67,71,73,79,83,89}){
            const Mask& mask=sieve[p][v%p];
            for(int k=0;k<words;k++)keep.w[k]&=mask.w[k];
        }
        for(int k=0;k<words;k++)for(U x=keep.w[k];x;x&=x-1){
            U z=v+step*(64*k+__builtin_ctzll(x));
            if(z>L)continue;
            common++;
            unsigned possible=(1u<<17)-1;
            for(int p:later){
                possible&=accepts[p][z%p];
                if(!possible)break;
            }
            if(possible)matches++;
        }
    }
    std::cout<<"through89 "<<common<<" through599 "<<matches<<'\n';
    require(common==36225125 && !matches);
}
