// Full d=143 sum. Independent check by pairs modulo q and descending 64-bit masks.
#include <algorithm>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using U = uint64_t;

void check(bool ok){
    if(!ok)throw std::logic_error("lift gap check failed");
}

struct Test {
    unsigned q;
    std::vector<unsigned char> ok;
    std::vector<U> mask;
    Test(unsigned p,unsigned a,unsigned b,const mpz_class& y,const mpz_class& z)
        :q(p),ok(p,0),mask(p,0){
        unsigned k=mpz_fdiv_ui(y.get_mpz_t(),p),t=mpz_fdiv_ui(z.get_mpz_t(),p);
        check(std::gcd(p,k)==1);
        for(U i=1;i<p;i++)for(U j=1;j<p;j++)
            if(i*i*j*j*j%p==k)ok[(a*i+b*j+p-t)%p]=1;
    }
    void prepare(U step){
        for(unsigned i=0;i<q;i++)for(unsigned j=0;j<64;j++)
            if(ok[(i+q-j*step%q)%q])mask[i]|=U(1)<<j;
    }
};

void scan(unsigned c,unsigned d,U limit){
    mpz_class S=0,f=1,D("959920164403200");
    for(unsigned i=1;i<=143;i++){
        f*=i;
        if(i==14||i==17||i==24||i==143)S+=f;
    }
    unsigned g=std::gcd(2*c,3*d),a=2*c/g,b=3*d/g;
    check(mpz_class(c)*c*d*d*d==D && S%D==0);
    mpz_class y=S/D,Z=3125*S,z;
    check(!mpz_root(z.get_mpz_t(),Z.get_mpz_t(),5));
    z/=g;
    std::vector<U> rows{0};
    U step=1,initial=0;
    for(unsigned p:{7,5,8,13,19,27,17,23,29}){
        Test test(p,a,b,y,z);
        std::vector<U> next;
        for(U r:rows)for(U s=r;s<step*p;s+=step)
            if(test.ok[s%p])next.push_back(s);
        rows.swap(next);
        step*=p;
        check(step<limit);
        if(p==23)for(U r:rows)initial+=(limit-r)/step+(r!=0);
    }
    std::vector<Test> head,mid,tail;
    for(unsigned p=11;p<=599;p++){
        if(p!=11 && p<=29)continue;
        bool prime=true;
        for(unsigned i=2;i*i<=p;i++)if(p%i==0)prime=false;
        if(prime)(p<=139?head:p<=211?mid:tail).emplace_back(p,a,b,y,z);
    }
    for(auto& t:head)t.prepare(step);
    auto good=[](const std::vector<Test>& tests,U h){
        for(const auto& t:tests)if(!t.ok[h%t.q])return false;
        return true;
    };
    U partial=0,passed=0,hits=0;
    for(U r:rows){
        U top=limit-(limit-r)%step,len=(limit-r)/step+(r!=0);
        while(len){
            U bits=len>=64?~U(0):(U(1)<<len)-1;
            for(const auto& t:head){
                bits&=t.mask[top%t.q];
                if(!bits)break;
            }
            partial+=__builtin_popcountll(bits);
            for(;bits;bits&=bits-1){
                U h=top-step*__builtin_ctzll(bits);
                check(h>=1 && h<=limit);
                if(!good(mid,h))continue;
                ++passed;
                hits+=good(tail,h);
            }
            if(len<=64)break;
            len-=64;
            top-=64*step;
        }
    }
    check(initial>partial && partial>passed && passed && !hits);
    std::cout<<c<<','<<d<<','<<g<<','<<z<<','<<limit<<','<<initial<<','
             <<partial<<','<<passed<<','<<hits<<std::endl;
}

int main(){
    std::cout<<"c,d,g,z,limit,initial,through139,through211,through599"<<std::endl;
    scan(3120,462,31000000000000ULL);
    scan(390,1848,16000000000000ULL);
}
