// d=143. Independent tenth-root interval pass using Euler's criterion.
#include <gmpxx.h>
#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <vector>

using U=unsigned long;
using Z=mpz_class;
static_assert(sizeof(U)==8);
void check(bool ok){if(!ok)throw std::runtime_error("tenth-root check");}

constexpr U length=200000000000000UL;
struct Rule {
    U q;
    std::vector<int> ok;
    std::vector<U> masks;
    Rule(U p,const Z& a,const Z& y):q(p),ok(q){
        U b=mpz_fdiv_ui(y.get_mpz_t(),q),s=mpz_fdiv_ui(a.get_mpz_t(),q);
        check(b>0);
        for(U j=0;j<q;j++){
            U x=(s+j)%q;
            if(q==8)ok[j]=(x==b);
            else{
                U v=1;
                for(U n=0;n<(p-1)/2;n++)v=v*x*b%q;
                ok[j]=(v==1);
            }
        }
        check(U(std::count(ok.begin(),ok.end(),1))==(p==8?1:(p-1)/2));
    }
    void prepare(U stride,U words){
        masks.resize(q*words);
        for(U r=0;r<q;r++)for(U i=0;i<64*words;i++)
            if(ok[(r+q-i*(stride%q)%q)%q])masks[r*words+i/64]|=1UL<<(i%64);
    }
};
int main(){
    Z y=0,t,center;
    for(U v:{14,17,24,143}){mpz_fac_ui(t.get_mpz_t(),v); y+=t;}
    check(y%959920164403200UL==0);
    y/=959920164403200UL;
    mpz_root(center.get_mpz_t(),y.get_mpz_t(),10);
    Z a=center-length/2,b=a+length;
    std::vector<Rule> initial,filters,tail;
    initial.emplace_back(8,a,y);
    for(U p=3;p<=599;p+=2){
        bool prime=true;
        for(U i=3;i*i<=p;i+=2)if(p%i==0)prime=false;
        if(prime)(p<=29?initial:p<=113?filters:tail).emplace_back(p,a,y);
    }
    U step=1;
    std::vector<U> v{0};
    for(auto& t:initial){
        std::vector<U> next;
        for(U j=0;j<t.q;j++)for(U r:v){
            U s=r+j*step;
            if(t.ok[s%t.q])next.push_back(s);
        }
        step*=t.q;
        v.swap(next);
    }
    check(step==25878772920UL && v.size()==1995840);
    U words=(length/step+64)/64;
    for(auto& t:filters)t.prepare(step,words);
    std::vector<U> bits(words);
    U n71=0,n113=0,n163=0,hits=0;
    for(U r:v){
        U top=r+(length-r)/step*step,n=top/step+(r!=0);
        check((n+63)/64==words && top-(n-1)*step>=1);
        std::fill(bits.begin(),bits.end(),~0UL);
        if(n%64)bits.back()=(1UL<<(n%64))-1;
        for(const auto& t:filters){
            auto src=t.masks.data()+(top%t.q)*words;
            for(U i=0;i<words;i++)bits[i]&=src[i];
            if(t.q==71)for(U x:bits)n71+=__builtin_popcountl(x);
        }
        for(U i=0;i<words;i++)for(U x=bits[i];x;x&=x-1){
            U h=top-step*(64*i+__builtin_ctzl(x));
            check(1<=h && h<=length);
            n113++;
            U p=600;
            for(auto& t:tail)if(!t.ok[h%t.q]){p=t.q;break;}
            n163+=p>163;
            hits+=p>599;
        }
    }
    std::cout<<"lower_exclusive,upper_inclusive,through71,through113,through163,through599\n"
             <<a<<','<<b<<','<<n71<<','<<n113<<','<<n163<<','<<hits<<std::endl;
    check(!hits);
}
