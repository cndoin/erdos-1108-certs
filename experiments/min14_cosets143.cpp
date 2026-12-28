// Six fixed local tests for the factorial sum at d=143.
// See min14_cosets143.md. A count is emitted only after a full pass.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

namespace fixed143 {
using U=unsigned long;
using W=unsigned __int128;
static_assert(sizeof(U)==8);
constexpr int bound=599;
constexpr W unit=1000000000000000000UL;
void check(bool ok){if(!ok)throw std::runtime_error("local power check failed");}
bool prime(int p){
    for(int i=2;i*i<=p;i++)if(p%i==0)return false;
    return p>=2;
}
struct Split {
    std::vector<int> left,right;
    U na,nb;
    int first,second;
};
const Split s8{{32,3,5,13,137,193,233,241,257},{17,41,73,89,97,113,7,29,37},
               34076160,31434480,281,313};
const Split s6{{8,9,7,61,97,103,127,139,151},{13,19,5,31,37,43,67,73,79,109},
               32844000,77837760,157,163};
const Split s5{{2,25,41,151,191,211,241},{11,31,61,71,3,101,131,181},
               73543680,75479040,251,271};
const Split s7{{2,49,29,197,239,281,379},{43,71,113,127,3,211,337},
               49351680,49766400,421,449};
const Split s4{{16,3,5,37,61,97,101,109,113},{13,17,7,29,41,53,11,73,89},
               61236000,64864800,137,149};
U product(const std::vector<int>& ps){
    U n=1;
    for(int p:ps){
        check(p>=2 && p<=bound && std::gcd(n,U(p))==1 && n<(U(1)<<60)/p);
        n*=p;
    }
    return n;
}
struct Job { int d,e; U units; const Split& s; };
const Job jobs[]={{8,3,841000,s8},{6,5,1000000,s6},{5,2,10,s5},
                  {7,5,100,s7},{4,3,1800,s4},{7,4,1000,s7}};
struct Rules{
    const Job& job;
    U t,c;
    W period,limit;
    std::vector<unsigned char> good[bound+1];
    std::vector<int> tail;
    explicit Rules(const Job& w):job(w),t(product(w.s.left)),c(product(w.s.right)),
            period(W(t)*c),limit(unit*w.units){
        check(std::gcd(t,c)==1 && limit<period && std::gcd(w.d,w.e)==1);
        mpz_class y=0,f;
        for(int i:{14,17,24,143}){mpz_fac_ui(f.get_mpz_t(),i);y+=f;}
        check(y%959920164403200UL==0);
        y/=959920164403200UL;
        int inv=1;
        while((inv*w.e)%w.d!=1)++inv;
        for(int p=2;p<=bound;p++)if(prime(p) || period%p==0){
            int b=mpz_fdiv_ui(y.get_mpz_t(),p);
            check(std::gcd(b,p)==1);
            // Y = z^e * u^d implies z in Y^inv times the unit d-th powers.
            good[p].resize(p);
            for(int i=1;i<p;i++)if(std::gcd(i,p)==1){
                int x=1;
                for(int k=0;k<w.d;k++)x=x*i%p;
                for(int k=0;k<inv;k++)x=x*b%p;
                good[p][x]=1;
            }
            if(period%p && p!=w.s.first && p!=w.s.second)tail.push_back(p);
        }
        for(int p:{w.s.first,w.s.second})check(prime(p) && period%p);
        std::stable_sort(tail.begin(),tail.end(),[&](int a,int b){
            return std::gcd(w.d,a-1)>std::gcd(w.d,b-1);
        });
    }
    std::vector<U> build(const std::vector<int>& ps,U scale,U modulus,U expected)const{
        U m=1;
        std::vector<U> v{0};
        for(int p:ps){
            std::vector<U> next;
            U size=v.size()*std::count(good[p].begin(),good[p].end(),1);
            next.reserve(size);
            for(int j=0;j<p;j++)for(U z:v){
                U a=z+m*j;
                if(good[p][(scale%p)*(a%p)%p])next.push_back(a);
            }
            m*=p;
            check(next.size()==size && size>0 && next.back()<m);
            v.swap(next);
        }
        check(m==modulus && v.front()>0 && v.size()==expected);
        for(U i=1;i<v.size();++i)check(v[i-1]<v[i]);
        return v;
    }
};
// Local survivors still need to divide this particular Y.
struct Survivors {
    U hits=0,divisors=0;
    W first_hit=0;
    mpz_class y;
    Survivors(){
        mpz_class f;
        for(int i:{14,17,24,143}){mpz_fac_ui(f.get_mpz_t(),i);y+=f;}
        check(y%959920164403200UL==0);
        y/=959920164403200UL;
    }
    void record(W z){
        check(z>0);
        if(!hits)first_hit=z;
        ++hits;
        mpz_class n=U(z>>64);
        n<<=64;
        n+=U(z);
        if(y%n==0)++divisors;
    }
    std::string example()const{
        W x=first_hit;
        std::string s;
        do{s+=char('0'+x%10);x/=10;}while(x);
        std::reverse(s.begin(),s.end());
        return s;
    }
};
struct Counts : Survivors { U pairs=0,first=0,second=0; };
// Decreasing v makes both cutoffs on h nondecreasing.
template<class Emit>
void sweep(const std::vector<U>& a,const std::vector<U>& b,U t,U c,W offset,W cap,Emit emit){
    U i=0,j=0;
    for(auto it=a.rbegin();it!=a.rend();++it){
        W x=W(c)*(*it);
        while(i<b.size() && x+W(t)*b[i]<=offset)++i;
        if(j<i)j=i;
        while(j<b.size() && x+W(t)*b[j]<=offset+cap)++j;
        if(i<j)emit(x,i,j);
    }
}
Counts run(const Rules& r,const std::vector<U>& a,const std::vector<U>& b,W offset){
    Counts s;
    int p=r.job.s.first,q=r.job.s.second;
    std::vector<std::array<unsigned short,2>> rem(b.size());
    for(U i=0;i<b.size();++i){
        rem[i][0]=(r.t%p)*(b[i]%p)%p;
        rem[i][1]=(r.t%q)*(b[i]%q)%q;
    }
    std::vector<unsigned char> f(2*p),g(2*q);
    for(int i=0;i<2*p;i++)f[i]=r.good[p][i%p];
    for(int i=0;i<2*q;i++)g[i]=r.good[q][i%q];
    U fp=offset%p,gq=offset%q;
    sweep(a,b,r.t,r.c,offset,r.limit,[&](W x,U i,U j){
        s.pairs+=j-i;
        U u=(x%p+p-fp)%p,v=(x%q+q-gq)%q;
        for(U k=i;k<j;++k){
            if(!f[u+rem[k][0]])continue;
            ++s.first;
            if(!g[v+rem[k][1]])continue;
            ++s.second;
            W z=x+W(r.t)*b[k]-offset;
            bool pass=true;
            for(int h:r.tail)if(!r.good[h][z%h]){pass=false;break;}
            if(pass)s.record(z);
        }
    });
    return s;
}
}
#ifndef COSETS143_CONTROL
int main(int argc,char** argv){
    using namespace fixed143;
    if(argc!=1 && argc!=2)return 2;
    int i=argc==2?std::stoi(argv[1]):-1;
    check(i>=-1 && i<int(std::size(jobs)));
    std::cout<<"d,e,limit_1e18,wrap,left_classes,right_classes,pairs,after_first,after_second,through599,first_survivor,divisors"<<std::endl;
    for(int k=0;k<int(std::size(jobs));++k)if(i<0 || k==i){
        const Job& w=jobs[k];
        Rules r(w);
        auto a=r.build(w.s.left,r.c,r.t,w.s.na),b=r.build(w.s.right,r.t,r.c,w.s.nb);
        for(int j=0;j<=1;++j){
            Counts s=run(r,a,b,r.period*j);
            std::cout<<w.d<<','<<w.e<<','<<w.units<<','<<j<<','<<a.size()<<','<<b.size()
                     <<','<<s.pairs<<','<<s.first<<','<<s.second<<','<<s.hits<<','<<s.example()<<','<<s.divisors<<std::endl;
            check(!s.divisors);
        }
    }
}
#endif
