// Fixed d=143. Original range through 446 units, or the disjoint
// continuation through 1400 units when compiled with -DSQUARE1400.
// Signed CRT windows as in min14_twocubes.cpp, here with quadratic rules.
#include <gmpxx.h>
#include <array>
#include <algorithm>
#include <numeric>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <string>
#ifdef __AVX512VBMI__
#include <immintrin.h>
#endif
namespace square446 {
using U=unsigned long;
using W=unsigned __int128;
static_assert(sizeof(U)==8);
constexpr U unit=1000000000000000000UL;
#ifdef SQUARE1400
constexpr int start=446,end=1400,words=64;
#else
constexpr int start=0,end=446,words=32;
#endif
constexpr W lower=W(start)*unit;
constexpr W limit=W(end)*unit;
constexpr U T=104637938632760UL,C=21328433545881UL;
constexpr U L=61*71,R=59*67,step=T/L,jump=C/R;
static_assert(T==step*L && C==jump*R);
constexpr int filters[]={73,79,83,89,97,101,103,107,109,113,127,131,137,139};
constexpr int nf=std::size(filters),last=599;
static_assert(T%8==0 && lower%8==0 && limit<W(T)*C);
void check(bool ok){if(!ok)throw std::runtime_error("square check failed");}
struct Test {
    std::array<std::vector<unsigned char>,last+1> pass;
    std::vector<int> tail;
    std::vector<U> left,right;
    std::array<unsigned char,L> lv;
    std::array<unsigned char,R> rh;
    Test(){
        mpz_class y=0,t;
        for(int i:{14,17,24,143}){mpz_fac_ui(t.get_mpz_t(),i); y+=t;}
        check(y%959920164403200UL==0);
        y/=959920164403200UL;
        check(y%8==3);
        for(int p=3;p<=last;p+=2){
            bool prime=true;
            for(int k=2;k*k<=p;k++)if(p%k==0)prime=false;
            if(!prime)continue;
            int a=mpz_fdiv_ui(y.get_mpz_t(),p);
            check(a!=0);
            pass[p].resize(p);
            for(int j=1;j<p;++j)pass[p][a*j%p*j%p]=1;
            if(p>139)tail.push_back(p);
            else check(T%p==0 || C%p==0 || std::count(filters,filters+nf,p)==1);
        }
        left=build({5,13,19,29,37,43,53},8,3,C,step);
        right=build({3,7,11,17,23,31,41,47},1,0,T,jump);
        check(left.size()==14859936 && right.size()==9108000 && C%8==1);
        for(U i=0;i<L;++i)lv[i]=pass[61][C*i%61] && pass[71][C*i%71];
        for(U i=0;i<R;++i)rh[i]=pass[59][T*i%59] && pass[67][T*i%67];
        check(std::gcd(T,C)==1);
    }
    std::vector<U> build(std::initializer_list<int> ps,U m,U start,U scale,U target)const{
        std::vector<U> v{start};
        for(int p:ps){
            check(std::gcd(m,U(p))==1 && std::gcd(scale,U(p))==1);
            std::vector<U> next;
            U n=v.size()*((p-1)/2);
            next.reserve(n);
            for(int k=0;k<p;k++)for(U x:v){
                U a=x+m*k;
                if(pass[p][(scale%p)*(a%p)%p])next.push_back(a);
            }
            m*=p;
            check(next.size()==n);
            v.swap(next);
        }
        check(m==target && v.back()<m);
        for(U i=1;i<v.size();++i)check(v[i-1]<v[i]);
        return v;
    }
};
struct Stats {
    U rows=0,extra=0,hits=0;
    std::array<U,end> bins{};
    void add(const Stats& s){
        rows+=s.rows;extra+=s.extra;hits+=s.hits;
        for(int i=0;i<end;i++)bins[i]+=s.bins[i];
    }
    U count()const{return std::accumulate(bins.begin(),bins.end(),U(0));}
};
// Per thread. Intervals in v are half open, intervals in h inclusive.
struct Slice {
    const Test& test;
    U lo,hi,stride,n;
    std::vector<U> h,threshold;
    std::array<std::vector<U>,nf> masks;
    std::vector<unsigned char> residues;
    explicit Slice(const Test& t):test(t){}
    void window(U a,U b){
        check(a<b && b<=T);
        lo=C+U(lower/T)-U(W(C)*b/T);
        hi=C+U((limit+T-1)/T)-U(W(C)*a/T);
        h.clear();
        for(U j=lo/jump;j<=hi/jump;++j){
            U off=j*jump;
            auto l=std::lower_bound(test.right.begin(),test.right.end(),std::max(lo,off)-off);
            auto r=std::upper_bound(l,test.right.end(),hi-off);
            U pos=h.size();
            h.resize(pos+(r-l));
            for(;l!=r;++l){
                U x=*l+off;
                h[pos]=x;
                pos+=test.rh[x%R];
            }
            h.resize(pos);
        }
        check(!h.empty());
        n=(h.size()+63)/64;
        stride=n+2*words;
        threshold.resize(n+1);
        for(U i=0;i<n;++i){
            U x=h[std::min(h.size(),64*(i+1))-1];
            threshold[i]=W(T)*x>=W(T)*C+lower?0:U((W(T)*C+lower-W(T)*x+C-1)/C);
            if(64*(i+2*words)<h.size())check(W(T)*(h[64*(i+2*words)]-x)>limit-lower);
        }
        threshold[n]=0;
    }
    template<int j> void mask(){
        constexpr int p=filters[j];
        // Index by v mod p. Byte u of the row lookup tests C*v+u mod p.
        alignas(64) unsigned char lookup[p+192];
        for(int i=0;i<p+192;i++)lookup[i]=test.pass[p][i%p]?255:0;
        residues.resize(64*n);
        for(U i=0;i<h.size();i++)residues[i]=(T%p)*((h[i]%p+p-C%p)%p)%p;
        auto& bits=masks[j];
        bits.resize(p*stride);
        for(U r=0;r<p;r++){
            U* out=bits.data()+r*stride;
            const auto* row=lookup+C%p*r%p;
#ifdef __AVX512VBMI__
            auto a=_mm512_loadu_si512(row),b=_mm512_loadu_si512(row+64);
            for(U k=0;k<n;k++){
                auto x=_mm512_loadu_si512(residues.data()+64*k);
                auto z=_mm512_permutex2var_epi8(a,x,b);
                if constexpr(p>128){
                    auto c=_mm512_loadu_si512(row+128);
                    z=_mm512_mask_permutexvar_epi8(z,_mm512_movepi8_mask(x),x,c);
                }
                out[k]=_mm512_movepi8_mask(z);
            }
#else
            std::fill_n(out,n,U(0));
            for(U i=0;i<h.size();++i)if(row[residues[i]])out[i/64]|=U(1)<<(i%64);
#endif
            if(h.size()%64)out[n-1]&=(U(1)<<(h.size()%64))-1;
            std::fill(out+n,out+stride,0);
        }
    }
    template<size_t... I> void tables(std::index_sequence<I...>){ (mask<I>(),...); }
    template<size_t... I>
    inline void scan(U v,U off,Stats& s,std::index_sequence<I...>)const{
        const U* rows[]={masks[I].data()+v%filters[I]*stride+off...};
        alignas(64) U keep[words];
        U any=0;
        #pragma omp simd reduction(|:any)
        for(int k=0;k<words;k++){
            keep[k]=(rows[I][k] & ...);
            any|=keep[k];
        }
        if(!any)return;
        for(int k=0;k<words;k++)for(U x=keep[k];x;x&=x-1){
            U i=64*(off+k)+__builtin_ctzl(x);
            W total=W(C)*v+W(T)*h[i];
            if(total<=W(C)*T+lower || total>W(C)*T+limit)continue;
            W z=total-W(C)*T;
            ++s.bins[(z-1)/unit];
            bool hit=true;
            for(int p:test.tail)if(!test.pass[p][z%p]){hit=false;break;}
            if(hit)++s.hits;
        }
    }
    inline void visit(U v,U& off,Stats& s)const{
        ++s.rows;
        while(v<threshold[off])++off;
        scan(v,off,s,std::make_index_sequence<nf>{});
        if(off+words<n && W(T)*(h[64*(off+words)]-h[64*off+63])<=limit-lower){
            ++s.extra;
            scan(v,off+words,s,std::make_index_sequence<nf>{});
        }
    }
    void block(U j,Stats& s){
        constexpr U parts=128;
        U base=j*step;
        auto it=test.left.begin();
        for(U k=0;k<parts;++k){
            U a=step*k/parts,b=step*(k+1)/parts;
            window(base+a,base+b);
            tables(std::make_index_sequence<nf>{});
            auto stop=std::lower_bound(it,test.left.end(),b);
            U off=0;
            for(auto t=stop;t!=it;){
                U v=base+*--t;
                if(test.lv[v%L])visit(v,off,s);
            }
            it=stop;
        }
        check(it==test.left.end());
    }
};
} // namespace square446
#ifndef SQUARE446_CONTROL
int main(int argc,char** argv){
    using namespace square446;
    if(argc!=1 && argc!=3)return 2;
    U lo=argc==3?std::stoul(argv[1]):0,hi=argc==3?std::stoul(argv[2]):L;
    check(lo<hi && hi<=L);
    Test test;
    std::cout<<"first,stop,rows,extra,through139,hits"<<std::endl;
    Stats total;
    for(U a=lo;a<hi;a+=61){
        U b=std::min(hi,a+61);
        Stats block;
        #pragma omp parallel
        {
            Slice s(test);
            Stats st;
            #pragma omp for schedule(static)
            for(U j=a;j<b;++j)s.block(j,st);
            #pragma omp critical
            block.add(st);
        }
        std::cout<<a<<','<<b<<','<<block.rows<<','<<block.extra<<','<<block.count()<<','<<block.hits<<std::endl;
        check(!block.hits);
        total.add(block);
    }
    if(lo==0 && hi==L)check(total.rows==15602932800UL);
    std::cerr<<"upper_in_1e18,through139\n";
    for(int i=0;i<end;++i)std::cerr<<i+1<<','<<total.bins[i]<<'\n';
}
#endif
