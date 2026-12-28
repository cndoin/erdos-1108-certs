// Verify the absence of 8+c!+d! = y^3 for 256 <= c <= 10^8, d > c.
// Increasing p, rolling Wilson products, integer lower weights.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using I=int64_t;
constexpr int N=100000000, B=4096, FIRST=256;
void require(bool b) { if (!b) throw logic_error("cube window"); }

int power(I a,int n,int p) {
    I r=1;
    while (n) {
        if (n&1) r=r*a%p;
        a=a*a%p;
        n>>=1;
    }
    return r;
}

int width(unsigned i) { return 32-__builtin_clz(i); }

int main() {
    vector<bool> composite(N+B+1);
    vector<unsigned char> weight(N+1);
    vector<unsigned short> gap(N+1);
    int low=FIRST;
    for (int p=2;p<=N+B;++p) if (!composite[p]) {
        if (I(p)*p<=N+B)
            for (int k=p*p;k<=N+B;k+=p) composite[k]=true;
        if (p%3!=1) {
            for (I f=p;f<=N;f*=p)
                for (I k=f;k<=N;k+=f) weight[k]+=width(p)-1;
        } else if (p>low && low<=N) {
            I fac=1;
            for (int c=p-1;c>=low && p-c<=B;--c) {
                int j=p-1-c;
                if (j) fac=fac*j%p;
                if (c>N || gap[c]) continue;
                // (8+c!)*(j!)^3 = (8*j! + (-1)^(j+1))*(j!)^2 mod p.
                I a=(8*fac+(j%2 ? 1 : -1))%p;
                I residue=a*fac%p*fac%p;
                if (residue && power(residue,(p-1)/3,p)!=1) gap[c]=p-c;
            }
            while (low<=N && gap[low]) ++low;
        }
    }
    require(low==N+1);
    cout<<"first,last,sum_gap,max_gap,min_margin\n";
    I W=0,total=0,margin=INT64_MAX;
    int start=FIRST,worst=0;
    for (int c=1;c<=N;++c) {
        W+=weight[c];
        if (c<FIRST) continue;
        require(gap[c]>0);
        int u=c+gap[c]-1;
        I delta=3*(W-5)-I(u)*width(u);
        require(delta>0);
        margin=min(margin,delta);
        total+=gap[c];
        worst=max(worst,int(gap[c]));
        if (c%1000000==0) {
            cout<<start<<','<<c<<','<<total<<','<<worst<<','<<margin<<'\n';
            start=c+1;
            total=worst=0;
            margin=INT64_MAX;
        }
    }
}
