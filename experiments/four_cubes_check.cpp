// Independent: increasing c, least prime factors, direct Wilson inverse.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using U=uint64_t;
constexpr unsigned N=100000000, B=4096;
unsigned bits(unsigned n) {
    unsigned s=0;
    do { ++s; n>>=1; } while (n);
    return s;
}
unsigned expmod(U x,unsigned k,unsigned p) {
    // Left-to-right binary powering.
    U r=1;
    for (unsigned j=bits(k);j>0;--j) {
        r=r*r%p;
        if ((k>>(j-1))&1) r=r*x%p;
    }
    return r;
}
bool excludes(unsigned c, unsigned p) {
    U a=1;
    for (unsigned k=c+1;k<p;++k) a=a*k%p;
    U v=p-expmod(a,p-2,p);
    if (a*v%p!=p-1) throw logic_error("Wilson");
    U r=(8+v)%p;
    return r && expmod(r,(p-1)/3,p)!=1;
}

int main() {
    vector<uint16_t> least(N+B+1);
    vector<unsigned> primes;
    // Store the least factor for composites only. It is at most sqrt(N+B).
    for (unsigned i=2;i<=N+B;++i) if (least[i]==0) {
        if (i%3==1) primes.push_back(i);
        if (U(i)*i<=N+B)
            for (unsigned j=i*i;j<=N+B;j+=i) if (!least[j]) least[j]=i;
    }
    U w=0,sum=0,margin=UINT64_MAX;
    unsigned start=256,worst=0;
    size_t i=0;
    cout<<"first,last,sum_gap,max_gap,min_margin\n";
    for (unsigned c=2;c<=N;++c) {
        unsigned t=c;
        while (t>1) {
            unsigned p=least[t] ? least[t] : t;
            if (p%3!=1) w+=bits(p)-1;
            t/=p;
        }
        if (c<256) continue;
        while (primes.at(i)<=c) ++i;
        size_t j=i;
        while (!excludes(c,primes.at(j))) ++j;
        unsigned p=primes[j], h=p-c;
        U upper=U(p-1)*bits(p-1);
        if (h>B || w<=5 || 3*(w-5)<=upper) throw logic_error("margin");
        margin=min(margin,3*(w-5)-upper);
        sum+=h;
        worst=max(worst,h);
        if (c%1000000==0) {
            cout<<start<<','<<c<<','<<sum<<','<<worst<<','<<margin<<'\n';
            start=c+1;
            worst=0;
            sum=0;
            margin=UINT64_MAX;
        }
    }
}
