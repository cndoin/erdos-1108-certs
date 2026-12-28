// The three scaled square divisors at d=143. Compare to min14_rad3.py.
#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using U=unsigned long;
using Z=mpz_class;
static_assert(sizeof(U)==8);
constexpr U H=5000000000000UL;
constexpr U D=959920164403200UL;
void check(bool b){if(!b)throw std::logic_error("radical check");}

struct Local {
    U q;
    std::vector<unsigned char> ok;
    std::vector<U> mask;
    Local(U m,U a,U b,const Z &Y,const Z &z):q(m),ok(m),mask(m) {
        U v=mpz_fdiv_ui(Y.get_mpz_t(),q),s=mpz_fdiv_ui(z.get_mpz_t(),q);
        check(std::gcd(q,v)==1);
        for(U i=1;i<q;i++)for(U j=1;j<q;j++)
            if(i*i*j%q==v)ok[(a*i+b*j+q-s)%q]=1;
    }
    void prepare(U step) {
        for(U r=0;r<q;r++)for(U k=0;k<64;k++)
            if(ok[(r+q-k*step%q)%q])mask[r]|=U(1)<<k;
    }
};

void run(U c,U d){
    Z y=0,f=1;
    for(int j=1;j<=143;j++){
        f*=j;
        if(j==14||j==17||j==24||j==143)y+=f;
    }
    check(y%D==0 && d%(c*c)==0);
    y/=D;
    U e=d/(c*c),g=std::gcd(2*c,e),a=2*c/g,b=e/g;
    Z n=27*y*d,z;
    check(!mpz_root(z.get_mpz_t(),n.get_mpz_t(),3));
    z/=g;
    Z l=z*g,h=l+g;
    check(l*l*l<n && h*h*h>n);

    std::vector<U> reps{0};
    std::vector<Local> masks,mid,last;
    U period=1;
    for(U p=2;p<=599;p++){
        bool prime=true;
        for(U i=2;i*i<=p;i++)if(p%i==0)prime=false;
        if(!prime)continue;
        U q=(p==2?32:p==3?9:p);
        Local t(q,a,b,y,z);
        if(p<=17){
            std::vector<U> next;
            for(U i=0;i<q;i++)for(U r:reps)
                if(t.ok[(r+period*i)%q])next.push_back(r+period*i);
            check(next.size()==reps.size()*std::count(t.ok.begin(),t.ok.end(),1));
            period*=q;
            reps.swap(next);
        }else if(p<=97){
            t.prepare(period);
            masks.push_back(std::move(t));
        }else if(p<=157)mid.push_back(std::move(t));
        else last.push_back(std::move(t));
    }
    check(period==24504480 && period<H);
    U through23=0,through97=0,through157=0,hits=0;
    #pragma omp parallel for schedule(static) reduction(+:through23,through97,through157,hits)
    for(U i=0;i<reps.size();i++){
        U r=reps[i],len=(H-r)/period+(r!=0),top=H-(H-r)%period;
        while(len){
            U bits=len>=64?~U(0):(U(1)<<len)-1;
            for(const auto& p:masks){
                bits&=p.mask[top%p.q];
                if(p.q==23)through23+=__builtin_popcountl(bits);
                if(!bits)break;
            }
            through97+=__builtin_popcountl(bits);
            for(;bits;bits&=bits-1){
                U x=top-period*__builtin_ctzl(bits);
                check(1<=x && x<=H);
                auto pass=[x](const Local& t){return t.ok[x%t.q]!=0;};
                if(!std::all_of(mid.begin(),mid.end(),pass))continue;
                ++through157;
                if(std::all_of(last.begin(),last.end(),pass))++hits;
            }
            if(len<=64)break;
            top-=64*period;
            len-=64;
        }
    }
    std::cout<<c<<','<<d<<','<<g<<','<<z<<','<<H<<','<<through23<<','<<through97<<','
             <<through157<<','<<hits<<std::endl;
    check(hits==0 && through157>0);
}

int main(){
    std::cout<<"c,d,g,z,limit,through23,through97,through157,through599"<<std::endl;
    run(1,1);
    run(5005,65UL*65*77*77*77);
    run(30030,D);
}
