// Independent sweep in z = y - A. This file does not include the old sieve.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
#include <string>
#include <gmpxx.h>
#if defined(__AVX512VBMI__) && !defined(SUM143_ALT)
#include <immintrin.h>
#endif

using U=unsigned long;
using H=unsigned __int128;
using V=std::vector<U>;
static_assert(sizeof(U)==8);
constexpr U unit=1000000000000000000UL;
#ifdef SUM143_ALT
constexpr U T=1774946392440UL,C=4333111937UL,nl=5987520,nr=22604400;
constexpr std::initializer_list<int> lp={3,5,13,17,23,31,37,43};
constexpr std::initializer_list<int> rp={7,11,19,29,41,47,53};
#else
constexpr U T=1614654342840UL,C=4763274217UL,nl=5023200,nr=26943840;
constexpr std::initializer_list<int> lp={3,5,7,11,29,41,47,53};
constexpr std::initializer_list<int> rp={13,17,19,23,31,37,43};
#endif
constexpr U leftmod=T/59;
constexpr int ps[]={61,67,71,73,79,83,89,97,101,103,107,109,113,127};
constexpr int N=std::size(ps);
void check(bool v){if(!v)throw std::logic_error("second sweep failed");}

struct Conditions {
    unsigned char pass[600][600]{};
    const U D;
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
    Conditions(const mpz_class& A,U length,U scale):D(length) {
        mpz_class g=(A+D/2)*scale, y=0, f=1;
        for(int i=1;i<=143;i++){
            f*=i;
            if(i==14||i==17||i==24||i==143)y+=f;
        }
        check(y%959920164403200UL==0);
        y/=959920164403200UL;
        mpz_class value=y;
        if(scale==77)value*=65UL*65*77*77*77;
        else if(scale>1)value*=959920164403200UL;
        check(g*g*g*g*g*g<value);
        g+=scale;
        check(g*g*g*g*g*g>value);
        U start=(11-mpz_fdiv_ui(A.get_mpz_t(),8))%8;
        check(y%8==3 && (A+start*C)%8==3 && T%8==0 && std::gcd(C,T)==1);
        check(D>0 && D/T<C);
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
        left=build(lp,8,start,C,leftmod);
        right=build(rp,1,0,T,C);
        check(left.size()==nl && right.size()==nr);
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
#if defined(__AVX512VBMI__) && !defined(SUM143_ALT)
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
                check(z>=1 && z<=t.D);
                for(U p:t.tail){
                    if(!t.pass[p][U(z)%p])break;
                    if(p==139)++s139;
                    if(p==599)++s599;
                }
            }
        }
    }
};

int sweep(const mpz_class& A,U D,U scale){
    Conditions t(A,D,scale);
    U rows=0,s89=0,s139=0,s599=0;
    constexpr U pieces=120,step=nl/pieces;
    static_assert(step*pieces==nl);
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
    check(rows==29*nl);
    if(scale>1)std::cout<<scale<<','<<A<<','<<A+D<<',';
    std::cout<<rows<<','<<s89<<','<<s139<<','<<s599<<std::endl;
    return s599?1:0;
}

int main(int argc,char** argv){
    if(argc==1){
        std::cout<<"rows,through89,through139,through599\n";
        return sweep(mpz_class("585175850142102398065664753880950505982"),unit,1);
    }
    if(argc!=2)return 2;
    const std::string mode=argv[1];
    if(mode!="--sum" && mode!="--core")return 2;
    std::cout<<"scale,lower_exclusive,upper_inclusive,rows,through89,through139,through599\n";
    if(mode=="--core")
        return sweep(mpz_class("268130047040550099454945017099921446894"),2*unit,77);
    if(sweep(mpz_class("397817244566891526990542929725508454835"),3*unit,462))return 1;
    return sweep(mpz_class("99454311141722881747510732431377113708"),unit,1848);
}
