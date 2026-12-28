// Alternate pass for the window certificate. Visit multiples of each
// prime instead of looking up the prime divisors of each m+t.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <unordered_set>
#include <vector>

using U=std::uint32_t;
using W=std::int64_t;
constexpr int N=1000000000, span=1000000;
constexpr U one=~U(0);
void check(bool ok){if(!ok)throw std::runtime_error("progression check failed");}

std::vector<int> primes;
std::array<std::unordered_set<int>,17> forbidden;
void prepare(){
    constexpr int cap=N/2+8;
    std::vector<bool> composite(cap+1);
    for(int p=2;p<=cap;p++)if(!composite[p]){
        primes.push_back(p);
        if(W(p)*p<=cap)for(int j=p*p;j<=cap;j+=p)composite[j]=true;
    }
    // Reverse the factorial window and evaluate each word by Horner's rule.
    for(int h=1;h<=16;h++){
        if(h==2)continue;
        for(int mask=0;mask<(1<<(h-1));mask++){
            W value=0;
            for(int j=h-1;j>=1;--j)value=((mask>>(j-1))&1)-(h-1-j)*value;
            W a=std::abs(1-(h-1)*value);
            check(a>0 && a<W(2000000)*2000000);
            for(int p:primes){
                if(W(p)*p>a)break;
                if(a%p)continue;
                forbidden[h].insert(p);
                while(a%p==0)a/=p;
            }
            if(a>1 && a<=cap)forbidden[h].insert(int(a));
        }
    }
}

struct Row{
    int hit=0,closed=0;
    std::vector<std::pair<int,U>> left;
};
std::array<Row,1000> rows;
void window(int a,int b){
    int low=a*span+1, high=b*span;
    std::vector<U> g(high-low+1,0);
    for(int p:primes){
        if(2*p>high+16)break;
        if(2*p<=low)continue;
        for(int t=1;t<=16 && t<p;t++){
            int m=2*p-t;
            if(t!=2 && low<=m && m<=high && !forbidden[t].count(p))g[m-low]=one;
        }
    }
    // For p>t and m=jp-t, v_p(m!) = j-1 + v_p((j-1)!).
    for(int p:primes){
        if(3*p>high+10)break;
        int start=std::max(3,low/p+1),last=(high+10)/p;
        if(start>last)continue;
        int offsets[10],len=0;
        for(int t=1;t<=10 && t<p;t++)
            if(t!=2 && (p>2000000 || !forbidden[t].count(p)))offsets[len++]=t;
        for(int j=start;j<=last;j++){
            U e=0;
            for(int i=j-1;i;i/=p)e+=i;
            int pos=j*p-low;
            for(int i=0;i<len;i++){
                int k=pos-offsets[i];
                if(k<0 || k>high-low)continue;
                U& v=g[k];
                if(v==one || v==1)continue;
                v=!v?e:std::gcd(v,e);
            }
        }
    }
    for(int m=low;m<=high;m++){
        Row& row=rows[(m-1)/span];
        U d=g[m-low];
        if(d==one)++row.hit;
        else if(d==1)++row.closed;
        else row.left.emplace_back(m,d);
    }
}
int main(){
    prepare();
    #pragma omp parallel for schedule(dynamic)
    for(int k=0;k<40;k++)window(25*k,25*(k+1));
    std::cout<<"first,last,order_one,gcd_one,remaining\n";
    std::cerr<<"minimum,gcd\n";
    for(int k=0;k<1000;k++){
        auto& r=rows[k];
        std::cout<<1+k*span<<','<<(k+1)*span<<','<<r.hit<<','<<r.closed<<','<<r.left.size()<<'\n';
        for(auto [m,g]:r.left)std::cerr<<m<<','<<g<<'\n';
    }
}
