// Necessary tests on the least index of a nonempty sum of distinct positive
// factorials. See minimum_windows.md. All later terms are unrestricted.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace windows {
using I = std::int64_t;
constexpr int limit=1000000000, block=1000000, width=16, depth=10;
void check(bool ok){if(!ok)throw std::runtime_error("minimum window check failed");}

struct Rules {
    std::vector<int> small;
    std::array<std::vector<int>,width+1> bad;
    // The cofactor after the smallest prime has been removed is at most
    // (limit+depth)/2. Store only odd entries, with 0 for primes.
    std::vector<std::uint16_t> odd;
    explicit Rules(int n){
        check(n>=width && n<=limit);
        // The largest |D_t| used here is at most 3*15!, below 2000000^2.
        constexpr int cap=2000000;
        std::vector<bool> sieve(cap+1,true);
        for(int i=2;i<=cap;i++)if(sieve[i]){
            small.push_back(i);
            if(I(i)*i<=cap)for(int k=i*i;k<=cap;k+=i)sieve[k]=false;
        }
        int stop=(n+depth)/2;
        odd.resize(stop/2+1);
        constexpr int chunk=1<<19;
        #pragma omp parallel for schedule(static)
        for(int i=0;i<=stop/chunk;++i){
            int low=i*chunk, high=std::min(stop,low+chunk-1);
            for(int p:small){
                if(p*p>high)break;
                if(p==2)continue;
                int j=std::max(p*p,((low+p-1)/p)*p);
                if(!(j&1))j+=p;
                for(;j<=high;j+=2*p)if(!odd[j/2])odd[j/2]=p;
            }
        }
        for(int t=1;t<=width;t++){
            if(t==2)continue;
            std::vector<I> v{1};
            I w=1;
            for(int j=1;j<t;j++){
                w*=j-t;
                for(int i=int(v.size())-1;i>=0;i--){
                    I z=v[i]+w;
                    v.push_back(z);
                }
            }
            check(v.size()==(1u<<(t-1)));
            auto& b=bad[t];
            for(I& x:v){
                check(x!=0 && std::abs(x)<I(cap)*cap);
                x=std::abs(x);
            }
            std::sort(v.begin(),v.end());
            v.erase(std::unique(v.begin(),v.end()),v.end());
            for(I x:v){
                for(int p:small){
                    if(I(p)*p>x)break;
                    if(x%p)continue;
                    if(p>t)b.push_back(p);
                    do{x/=p;}while(x%p==0);
                }
                if(x>t && x<=limit)b.push_back(int(x));
            }
            std::sort(b.begin(),b.end());
            b.erase(std::unique(b.begin(),b.end()),b.end());
        }
    }
    bool locks(int t,int p)const{
        if(t==2 || p<=t)return false;
        const auto& b=bad[t];
        return b.empty() || p>b.back() || !std::binary_search(b.begin(),b.end(),p);
    }
    // A zero entry at n>=2 means prime. All composite indices here have a
    // prime factor below 31624. The caller never requests a factor of 1.
    std::vector<std::uint16_t> sieve(int lo,int hi)const{
        std::vector<std::uint16_t> v(hi-lo+1);
        for(int p:small){
            if(p*p>hi)break;
            int first=std::max(p*p,((lo+p-1)/p)*p);
            for(int k=first-lo;k<int(v.size());k+=p)if(!v[k])v[k]=p;
        }
        return v;
    }
};
int order(int n,int p){
    int e=0;
    while(n>=p){n/=p;e+=n;}
    return e;
}

struct Result{
    int lo,hi,one=0,unit=0;
    std::vector<std::pair<int,int>> left;
};
Result test(const Rules& r,int lo,int hi){
    Result out{lo,hi,0,0,{}};
    // Detect order one in the last width positions before 2p.
    std::vector<unsigned char> covered(hi-lo+1);
    int a=std::max(2,(lo+2)/2), b=(hi+width)/2;
    auto primes=r.sieve(a,b);
    for(int p=a;p<=b;p++)if(!primes[p-a]){
        for(int t=std::max(1,2*p-hi);t<=std::min(width,2*p-lo);t++)
            if(r.locks(t,p))covered[2*p-t-lo]=1;
    }
    // For other minima, find every distinct prime divisor of m+t using
    // a segmented sieve for the first factor and the odd table for
    // the cofactor.
    auto first=r.sieve(lo,hi+depth);
    for(int m=lo;m<=hi;m++){
        if(covered[m-lo]){++out.one;continue;}
        int g=0;
        for(int t=1;t<=depth && g!=1;t++){
            if(t==2)continue;
            int x=m+t,p=first[x-lo];
            if(!p)continue; // m+t prime, so this prime is above m
            auto take=[&](int q){
                if(r.locks(t,q))g=std::gcd(g,order(m,q));
            };
            take(p);
            do{x/=p;}while(x%p==0);
            while(g!=1 && x>1){
                int q=r.odd[x/2];
                if(!q){take(x);break;}
                take(q);
                do{x/=q;}while(x%q==0);
            }
        }
        if(g==1)++out.unit;
        else out.left.emplace_back(m,g);
    }
    check(out.one+out.unit+int(out.left.size())==hi-lo+1);
    return out;
}
}
#ifndef MINIMUM_WINDOWS_CONTROL
int main(int argc,char** argv){
    using namespace windows;
    check(argc<=2);
    int n=argc==1?limit:std::stoi(argv[1]);
    check(n>=width && n<=limit);
    Rules r(n);
    std::cout<<"first,last,order_one,gcd_one,remaining"<<std::endl;
    std::cerr<<"minimum,gcd"<<std::endl;
    for(int a=1;a<=n;a+=8*block){
        std::array<Result,8> group{};
        int count=std::min(8,1+(n-a)/block);
        #pragma omp parallel for schedule(static)
        for(int j=0;j<count;j++){
            int lo=a+j*block;
            group[j]=test(r,lo,std::min(n,lo+block-1));
        }
        for(int j=0;j<count;j++){
            auto& s=group[j];
            std::cout<<s.lo<<','<<s.hi<<','<<s.one<<','<<s.unit<<','<<s.left.size()<<std::endl;
            for(auto [m,g]:s.left)std::cerr<<m<<','<<g<<'\n';
        }
    }
}
#endif
