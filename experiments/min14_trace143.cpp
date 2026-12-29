// Direct local products and descending CRT lifts for the fourth-power gap.
#include <algorithm>
#include <gmpxx.h>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using U=unsigned long;
using Z=mpz_class;
using List=std::vector<int>;
static_assert(sizeof(U)==8);
void check(bool ok){if(!ok)throw std::runtime_error("trace check");}

struct Filter {
    int q;
    List good;
    std::vector<U> mask;
    Filter(int m,const Z& y,U a,U b,const Z& z):q(m),good(q,0),mask(q,0){
        int v=mpz_fdiv_ui(y.get_mpz_t(),q),w=mpz_fdiv_ui(z.get_mpz_t(),q);
        check(std::gcd(v,q)==1);
        for(int x=0;x<q;x++)for(int u=0;u<q;u++)
            if(x*x*u%q==v)good[(a*x*x+b*u+q-w)%q]=1;
    }
    void build(U T){
        int step=T%q;
        for(int r=0;r<q;r++)for(int j=0;j<64;j++)
            if(good[(r+(q-step)*j)%q])mask[r]|=1UL<<j;
    }
};

void run(U c,U d,U H,List base){
    Z f=1,S=0;
    for(int i=1;i<=143;i++){
        f*=i;
        if(i==14||i==17||i==24||i==143)S+=f;
    }
    Z y=S/959920164403200UL,M=d*y;
    check(y*959920164403200UL==S && d%(c*c)==0);
    U e=d/(c*c),g=std::gcd(c*c,e),a=c*c/g,b=e/g;
    Z z=sqrt(4*M)/g;
    check(g*z*g*z<4*M && g*(z+1)*g*(z+1)>4*M);
    std::vector<U> reps{0};
    U T=1;
    for(int q:base){
        Filter t(q,y,a,b,z);
        check(std::gcd(T,U(q))==1 && T<=H/q);
        std::vector<U> next;
        for(U r:reps)for(int i=0;i<q;i++){
            U s=r+T*i;
            if(t.good[s%q])next.push_back(s);
        }
        T*=q;
        reps.swap(next);
    }
    std::vector<Filter> first,rest;
    for(int p=2;p<=599;p++){
        bool prime=true;
        for(int j=2;j*j<=p;j++)if(p%j==0)prime=false;
        if(!prime || T%p==0)continue;
        if(p<=47){
            first.emplace_back(p,y,a,b,z);
            first.back().build(T);
        }else rest.emplace_back(p,y,a,b,z);
    }
    U n47=0,n103=0,n163=0,hits=0;
    #pragma omp parallel for reduction(+:n47,n103,n163,hits) schedule(static)
    for(U i=0;i<reps.size();i++){
        U r=reps[i],n=(H-r)/T+(r!=0);
        for(U count=n;count;){
            U top=r+(count-(r!=0))*T;
            U bits=count>=64?~0UL:(1UL<<count)-1;
            for(const auto& t:first){
                bits &= t.mask[top%t.q];
                if(!bits)break;
            }
            n47+=__builtin_popcountl(bits);
            for(;bits;bits&=bits-1){
                U h=top-__builtin_ctzl(bits)*T;
                check(h>=1 && h<=H && h%T==r);
                int fail=600;
                for(const auto& t:rest)if(!t.good[h%t.q]){fail=t.q;break;}
                n103+=fail>103;
                n163+=fail>163;
                hits+=fail>599;
            }
            count-=std::min(count,64UL);
        }
    }
    std::cout<<c<<','<<d<<','<<g<<','<<z<<','<<H<<','<<n47<<','<<n103<<','<<n163<<','<<hits<<std::endl;
    check(hits==0);
}

int main(){
    std::cout<<"c,d,g,z,H,through47,through103,through163,through599"<<std::endl;
    run(1,1,100000000000000000UL,{16,9,25,7,11,19,23,29,43});
    run(5005,1928851925UL,1000000000000000UL,{16,3,5,7,19,23,31,41,13});
    run(30030,959920164403200UL,1000000000000000UL,{8,3,5,7,17,19,23,37,13});
}
