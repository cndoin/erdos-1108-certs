// Joint local power tests for d = 142,143. See min14_joint.md.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
#include <string>
#include <gmpxx.h>
using U=std::uint64_t;
using Z=mpz_class;
using Wide=unsigned __int128;
constexpr U D=959920164403200ULL,C=646354171;
void check(bool ok){if(!ok)throw std::runtime_error("invariant failed");}
bool prime(int p){for(int i=2;i*i<=p;i++)if(p%i==0)return false;return true;}
int power(int a,int n,int p){
    int r=1;
    while(n){if(n%2)r=r*a%p;a=a*a%p;n/=2;}
    return r;
}
struct Rule{int m; std::vector<unsigned> hit;};
struct Bits{int m;std::vector<std::vector<U>> masks;};
struct Test{int q,stop,exponent; U multiplier=1;};

bool only143=false;
Rule rule(int m,int q,int e,bool alt){
    Rule a{m,std::vector<unsigned>(m)};
    int phi=(q==9 && m==27)?18:(m==q*q?q*(q-1):m-1);
    int order=std::gcd(phi,q);
    for(int d:{142,143}){
        if(only143 && d==142)continue;
        const unsigned bit=only143?3u:(1u<<(d-142));
        U x=1;
        if(alt){
            U rem=D;
            for(int i=1;i<=d;i++){
                U g=std::gcd(rem,U(i)); rem/=g;
                x=x*(i/g)%m;
            }
            check(rem==1);
        }else{
            Z t;
            mpz_fac_ui(t.get_mpz_t(),d);
            check(t%D==0);
            t/=D;
            x=mpz_fdiv_ui(t.get_mpz_t(),m);
        }
        int r=(x+C)%m;
        check(std::gcd(r,m)==1);
        if(m<=139 || m==q*q)check(r==int(C%m));
        if(alt){
            int target=power(r,phi/order,m);
            for(int z=1;z<m;z++)if(power(z,e*(phi/order),m)==target)
                a.hit[z]|=bit;
        }else{
            int inv=1;
            while(inv*e%q!=1)inv++;
            for(int u=1;u<m;u++)if(std::gcd(u,m)==1)
                a.hit[power(r,inv,m)*power(u,q,m)%m]|=bit;
        }
    }
    return a;
}
void run(Test test,int e,bool alt){
    int q=test.q;
    check(std::gcd(q,e)==1);
    Wide limit=test.multiplier;
    for(int i=0;i<test.exponent;i++)limit*=10;
    std::vector<Rule> front{rule(q==9?27:q*q,q,e,alt)},tail;
    for(int p=3;p<=1200;p+=2)if(prime(p)&&std::gcd(p-1,q)>1)
        (p<=test.stop?front:tail).push_back(rule(p,q,e,alt));
    if(alt)std::reverse(front.begin(),front.end());
    std::vector<U> base{1};
    U step=2;
    for(const auto &a:front){
        int p=a.m;
        std::vector<U> next;
        for(unsigned mask:a.hit)check(mask==0||mask==3);
        if(alt){
            int inv=1;
            while(inv*step%p!=1)inv++;
            std::vector<std::vector<U>> offsets(p);
            for(int i=0;i<p;i++)for(int j=1;j<p;j++)if(a.hit[j])
                offsets[i].push_back(step*((j+p-i)*inv%p));
            for(U v:base)for(U r:offsets[v%p])next.push_back(v+r);
        }else{
            for(U v:base)for(int k=0;k<p;k++)
                if(a.hit[(v+k*step)%p])next.push_back(v+k*step);
        }
        step*=p;
        base.swap(next);
    }
    check(step<limit && base.size() && base.size()<100000000);
    // Retain offsets passing the union of the local classes of the two sums.
    // The scalar pass below rechecks a single consistent index across ALL moduli.
    check(limit/step/64<30000);
    int words=1+limit/step/64;
    std::vector<Bits> filters;
    for(const auto &a:tail){
        int p=a.m;
        int allowed=std::count_if(a.hit.begin(),a.hit.end(),[](auto t){return t!=0;});
        if(allowed*2>p)continue;
        Bits b{p,std::vector<std::vector<U>>(p,std::vector<U>(words))};
        // The masks repeat every p whole words.
        for(int r=0;r<p;r++){
            auto &v=b.masks[r];
            for(int k=0;k<64*std::min(p,words);k++)
                if(a.hit[(r+step*k)%p])v[k/64]|=U(1)<<(k%64);
            for(int k=p;k<words;k++)v[k]=v[k-p];
        }
        filters.push_back(std::move(b));
        if(filters.size()==9)break;
    }
    check(filters.size()==9);
    U count=0,hits=0;
    #pragma omp parallel reduction(+:count,hits)
    {
        std::vector<U> v(words);
        #pragma omp for schedule(static)
        for(int i=0;i<int(base.size());++i){
            U r=base[i];
            const U *m[9];
            for(int j=0;j<9;j++)m[j]=filters[j].masks[r%filters[j].m].data();
            U any=0;
            for(int k=0;k<words;k++){
                v[k]=m[0][k]&m[1][k]&m[2][k]&m[3][k]&m[4][k]&m[5][k]&m[6][k]&m[7][k]&m[8][k];
                any|=v[k];
            }
            if(!any)continue;
            for(int k=0;k<words;k++)for(U x=v[k];x;x&=x-1){
                Wide z=r+Wide(step)*(64*k+__builtin_ctzll(x));
                if(z>limit)continue;
                count++;
                unsigned pair=3;
                for(const auto &a:tail){
                    pair&=a.hit[z%a.m];
                    if(!pair)break;
                }
                if(pair)hits++;
            }
        }
    }
    std::string decimal=std::to_string(test.multiplier)+std::string(test.exponent,'0');
    std::cout<<q<<','<<e<<','<<decimal<<','<<base.size()<<','<<step<<','<<count<<','<<hits<<std::endl;
    check(!hits);
}
int main(int argc,char **argv){
    static_assert(sizeof(unsigned long)>=8);
    bool high=argc>1 && std::string(argv[1])=="--143-high";
    bool seventh=argc>1 && std::string(argv[1])=="--143-seventh";
    bool mixed=argc>1 && std::string(argv[1])=="--143-mixed";
    only143=mixed || seventh || high || (argc>1 && std::string(argv[1])=="--143");
    int pos=only143?2:1;
    bool alt=argc==pos+1 && std::string(argv[pos])=="--euler";
    check(alt||argc==pos);
    std::cout<<"q,e,limit,classes,step,union_survivors,hits\n";
    if(mixed){
        run({7,197,18,24},2,alt);
        run({3,67,18,5},2,alt);
        return 0;
    }
    if(seventh){
        run({7,197,17,2},3,alt);
        return 0;
    }
    if(high){
        run({11,353,18},2,alt);
        run({7,197,17},4,alt);
        run({5,131,17},2,alt);
        run({5,131,18,6},1,alt);
        return 0;
    }
    if(only143){
        run({7,197,18},6,alt);
        run({5,131,18},3,alt);
        run({3,67,18},1,alt);
        run({3,67,18},2,alt);
        return 0;
    }
    for(auto t:std::array<Test,5>{{{3,61,16},{5,101,15},{7,127,15},{11,89,13},{13,131,13}}})
        for(int e=1;e<t.q;e++)run(t,e,alt);
    for(int e=1;e<=4;e++)run({5,101,16},e,alt);
    run({9,67,18},4,alt);
    run({7,127,17},5,alt);
    run({5,131,17},4,alt);
}
