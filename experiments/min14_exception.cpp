// For each residual R and q in {3,5,7}, test R = z^e * u^q locally
// for all odd 1<=z<=L, with q not dividing e. See min14_exception.md.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
#include <gmpxx.h>
using U=std::uint64_t;
using Z=mpz_class;
constexpr int ds[]={89,117,129,132,142,143,149,172,173,181,185,200,210,230,232,261,272};
constexpr int N=17;
constexpr U D=959920164403200ULL;
constexpr int C=646354171;
void require(bool ok){if(!ok)throw std::runtime_error("certificate invariant");}
bool prime(int n){for(int i=2;i*i<=n;i++)if(n%i==0)return false;return n>=2;}
int power(int a,int e,int m){
    int v=1;
    for(;e;e/=2,a=a*a%m)if(e%2)v=v*a%m;
    return v;
}
struct Table {
    int m;
    unsigned mask[1000]{};
};
using List=std::vector<Table>;
Table make_table(int q,int e,int m,bool euler){
    Table t{};
    t.m=m;
    const int phi=m==q*q?q*(q-1):m-1;
    int inv=1;
    while(inv*e%q!=1)++inv;
    for(int i=0;i<N;i++){
        int residue;
        if(euler){
            // Compute d!/D by removing the factors of D as we multiply.
            U rem=D;
            int x=1;
            for(int j=1;j<=ds[i];j++){
                U g=std::gcd(rem,U(j));
                rem/=g;
                x=x*(j/g)%m;
            }
            require(rem==1);
            residue=(x+C)%m;
        }else{
            Z f;
            mpz_fac_ui(f.get_mpz_t(),ds[i]);
            require(f%D==0);
            Z r=f/D+C;
            residue=mpz_fdiv_ui(r.get_mpz_t(),m);
        }
        require(std::gcd(m,residue)==1);
        if(m<=89) require(residue==C%m);
        if(euler){
            int target=power(residue,phi/q,m);
            for(int z=1;z<m;z++)
                if(power(z,e*(phi/q),m)==target)t.mask[z]|=1u<<i;
        }else{
            int base=power(residue,inv,m);
            for(int j=1;j<m;j++)if(std::gcd(j,m)==1)
                t.mask[base*power(j,q,m)%m]|=1u<<i;
        }
    }
    return t;
}
void test(int q,int e,U limit,bool euler){
    List common,other;
    common.push_back(make_table(q,e,q*q,euler));
    for(int p=3;p<=997;p+=2)if(prime(p)&&p%q==1)
        (p<=89?common:other).push_back(make_table(q,e,p,euler));
    if(euler)std::reverse(common.begin(),common.end());
    // Use residue lifting in opposite orders. The q=3 case has 44 billion
    // classes at the full period, so keep the final three moduli separate.
    List tail;
    if(q==3){
        for(auto it=common.begin();it!=common.end();){
            if(it->m>=67){tail.push_back(*it);it=common.erase(it);}
            else ++it;
        }
    }
    constexpr unsigned all=(1u<<N)-1;
    U step=2;
    std::vector<U> bases{1};
    for(auto &t:common){
        for(int z=0;z<t.m;z++)require(t.mask[z]==0||t.mask[z]==all);
        std::vector<U> next;
        if(euler){
            int inv=1;
            while(step*inv%t.m!=1)++inv;
            std::vector<std::vector<U>> lifts(t.m);
            for(int a=0;a<t.m;a++)for(int z=0;z<t.m;z++)if(t.mask[z])
                lifts[a].push_back(step*((z+t.m-a)*inv%t.m));
            for(U a:bases)for(U delta:lifts[a%t.m])next.push_back(a+delta);
        }else{
            for(U a:bases)for(int j=0;j<t.m;j++)
                if(t.mask[(a+j*step)%t.m])next.push_back(a+j*step);
        }
        step*=t.m;
        bases.swap(next);
    }
    require(!bases.empty() && step<=limit);
    U count=0,hits=0;
    #pragma omp parallel for reduction(+:count,hits)
    for(int i=0;i<int(bases.size());i++){
        for(U z=bases[i];z<=limit;z+=step){
            bool ok=true;
            for(const auto &t:tail)if(!t.mask[z%t.m]){ok=false;break;}
            if(!ok)continue;
            count++;
            unsigned mask=all;
            for(const auto &t:other){
                mask &= t.mask[z%t.m];
                if(!mask)break;
            }
            if(mask)hits++;
        }
    }
    std::cout<<q<<','<<e<<','<<limit<<','<<count<<','<<hits<<std::endl;
    require(hits==0 && count>0);
}
int main(int argc,char**argv){
    bool euler=argc==2 && std::string(argv[1])=="--euler";
    require(argc==1||euler);
    std::cout<<"q,e,limit,through89,through997\n";
    for(int q:{3,5,7})for(int e=1;e<q;e++)
        test(q,e,q==3?100000000000000ULL:q==5?10000000000000ULL:1000000000000ULL,euler);
}
