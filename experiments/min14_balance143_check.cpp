// Independent sweep in z = y - A. This file does not include the old sieve.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
#include <gmpxx.h>
#ifdef __AVX512VBMI__
#include <immintrin.h>
#endif

using U=unsigned long;
using H=unsigned __int128;
using V=std::vector<U>;
static_assert(sizeof(U)==8);
constexpr U T=1614654342840UL,C=4763274217UL,D=1000000000000000000UL;
constexpr U leftmod=T/59;
constexpr int ps[]={61,67,71,73,79,83,89,97,101,103,107,109,113,127};
constexpr int N=std::size(ps);
void check(bool v){if(!v)throw std::logic_error("second sweep failed");}

struct Conditions {
    unsigned char pass[600][600]{};
    V tail;
    V left,right;
    V build(std::initializer_list<int> primes, U m, U init, U scale,U target) {
        V v{init};
        for(U p:primes){
            V w;
            w.reserve(v.size()*((p-1)/2));
            for(U j=0;j<p;j++)for(U r:v){
                U x=r+j*m;
                if(pass[p][(x%p)*(scale%p)%p])w.push_back(x);
            }
            check(w.size()==v.size()*((p-1)/2));
            v.swap(w);
            m*=p;
        }
        check(m==target && v.back()<m);
        for(U j=1;j<v.size();j++)check(v[j-1]<v[j]);
        return v;
    }
    Conditions() {
        mpz_class A("585175850142102398065664753880950505982");
        mpz_class g=A+D/2, y=0, f=1;
        for(int i=1;i<=143;i++){
            f*=i;
            if(i==14||i==17||i==24||i==143)y+=f;
        }
        check(y%959920164403200UL==0);
        y/=959920164403200UL;
        check(g*g*g*g*g*g<y);
        g++;
        check(g*g*g*g*g*g>y);
        check(y%8==3 && (A+5*C)%8==3 && T%8==0 && std::gcd(C,T)==1);
        for(int p=3;p<600;p+=2){
            bool prime=true;
            for(int i=2;i<p;i++)if(p%i==0)prime=false;
            if(!prime)continue;
            int a=mpz_fdiv_ui(A.get_mpz_t(),p), b=mpz_fdiv_ui(y.get_mpz_t(),p);
            check(b!=0);
            for(int t=1;t<p;t++)pass[p][(b*t%p*t+p-a)%p]=255;
            if(p>127)tail.push_back(p);
            else check((T%p==0)+(C%p==0)+std::count(ps,ps+N,p)==1);
        }
        left=build({3,5,7,11,29,41,47,53},8,5,C,leftmod);
        right=build({13,17,19,23,31,37,43},1,0,T,C);
        check(left.size()==5023200 && right.size()==26943840);
        // h can extend past C by at most D/T.
        U len=std::upper_bound(right.begin(),right.end(),D/T)-right.begin();
        for(U i=0;i<len;i++)right.push_back(right[i]+C);
    }
};

struct Part {
    const Conditions& t;
    std::array<V,N> masks;
    std::vector<unsigned char> residues;
    U start,stride;
    explicit Part(const Conditions& test):t(test){}
    void build(U lo,U hi) {
        start=lo/64;
        stride=(hi+63)/64-start;
        residues.resize(64*stride);
        for(int j=0;j<N;j++){
            U p=ps[j];
            V& tab=masks[j];
            tab.resize(p*stride);
            U n=hi-64*start;
            for(U i=0;i<n;i++)residues[i]=T%p*(t.right[64*start+i]%p)%p;
            unsigned char twice[256];
            for(U i=0;i<256;i++)twice[i]=t.pass[p][i%p];
            for(U r=0;r<p;r++){
                U offset=C%p*((r+p-T%p)%p)%p;
                U *out=tab.data()+r*stride;
#ifdef __AVX512VBMI__
                auto a=_mm512_loadu_si512(twice+offset);
                auto b=_mm512_loadu_si512(twice+offset+64);
                for(U k=0;k<stride;k++){
                    auto x=_mm512_loadu_si512(residues.data()+64*k);
                    out[k]=_mm512_movepi8_mask(_mm512_permutex2var_epi8(a,x,b));
                }
#else
                std::fill_n(out,stride,0);
                for(U i=0;i<n;i++)if(twice[offset+residues[i]])out[i/64]|=U(1)<<(i%64);
#endif
            }
        }
    }
    template<std::size_t... I>
    void visit(U v,U a,U b,U &s89,U &s139,U &s599,std::index_sequence<I...>)const{
        const U* q[]={masks[I].data()+(v%ps[I])*stride...};
        const U first=a/64,last=(b-1)/64;
        check(first>=start && last<start+stride);
        for(U k=first;k<=last;k++){
            U i=k-start;
            U x=q[0][i]&q[1][i]&q[2][i]&q[3][i]&q[4][i]&q[5][i]&q[6][i];
            if(k==first)x&=~U(0)<<(a%64);
            if(k==last)x&=~U(0)>>(63-(b-1)%64);
            s89+=__builtin_popcountl(x);
            x&=q[7][i]&q[8][i]&q[9][i]&q[10][i]&q[11][i]&q[12][i]&q[13][i];
            while(x){
                U h=t.right[64*k+__builtin_ctzl(x)];
                x&=x-1;
                H z=H(T)*h-H(C)*(T-v);
                check(z>=1 && z<=D);
                for(U p:t.tail){
                    if(!t.pass[p][U(z)%p])break;
                    if(p==139)++s139;
                    if(p==599)++s599;
                }
            }
        }
    }
};

int main(){
    Conditions t;
    U rows=0,s89=0,s139=0,s599=0;
    constexpr U pieces=120,step=5023200/pieces;
    static_assert(step*pieces==5023200);
    #pragma omp parallel reduction(+:rows,s89,s139,s599)
    {
        Part work(t);
        #pragma omp for schedule(dynamic)
        for(U piece=0;piece<59*pieces;piece++){
            U base=piece/pieces*leftmod;
            U lo=(piece%pieces)*step,hi=lo+step;
            auto upper=[&](H n){ return U(std::upper_bound(t.right.begin(),t.right.end(),U(n/T))-t.right.begin()); };
            U a=upper(H(C)*(T-base-t.left[hi-1]));
            U limit=upper(H(C)*(T-base-t.left[lo])+D);
            if(a<limit)work.build(a,limit);
            U b=a;
            for(U k=hi;k>lo;k--){
                U v=base+t.left[k-1];
                if(!t.pass[59][v%59*(C%59)%59])continue;
                rows++;
                H low=H(C)*(T-v);
                while(a<limit && H(T)*t.right[a]<=low)a++;
                if(b<a)b=a;
                while(b<limit && H(T)*t.right[b]<=low+D)b++;
                if(a<b)work.visit(v,a,b,s89,s139,s599,std::make_index_sequence<N>{});
            }
        }
    }
    check(rows==145672800);
    std::cout<<"rows,through89,through139,through599\n"<<rows<<','<<s89<<','<<s139<<','<<s599<<std::endl;
    return s599?1:0;
}
