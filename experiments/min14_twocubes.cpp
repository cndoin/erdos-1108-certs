// Two local cube tests for the single residual Y at d=143.
// See min14_twocubes.md for the signed CRT decomposition and replay.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

namespace cube143 {
using U = unsigned long;
using W = unsigned __int128;
static_assert(sizeof(U)==8);
void check(bool ok){ if(!ok)throw std::runtime_error("cube invariant failed"); }
constexpr U C = 270056020639UL, T = 2575455647511474UL;
constexpr U lifts = 127*139, step = T/lifts, jump = C/109;
static_assert(step*lifts==T && jump*109==C && step*lifts%2==0);
constexpr W unit = 1000000000000000000UL;
constexpr int filters[] = {151,157,163,181,193,199,211,223,229};
constexpr int nf = sizeof(filters)/sizeof(int);
constexpr int last = 997;
struct Test {
    int e;
    W limit;
    std::array<std::vector<unsigned char>,last+1> pass;
    std::vector<int> tail;
    std::vector<U> left, right;
    explicit Test(int exponent):e(exponent),limit(unit*(e==1?4000:6500)){
        check(e==1 || e==2);
        mpz_class y=0,t;
        for(int n:{14,17,24,143}){ mpz_fac_ui(t.get_mpz_t(),n); y+=t; }
        check(y%959920164403200UL==0);
        y/=959920164403200UL;
        for(int p=7;p<=last;++p){
            if(p!=9){
                if(p%3!=1)continue;
                bool prime=true;
                for(int d=2;d*d<=p;++d)if(p%d==0)prime=false;
                if(!prime)continue;
            }
            int b=mpz_fdiv_ui(y.get_mpz_t(),p);
            check(std::gcd(b,p)==1);
            // For Y = z^e * w^3 the class of z is Y^e times the cubes.
            if(e==2)b=b*b%p;
            auto& a=pass[p];
            a.resize(p);
            for(int j=1;j<p;++j)if(std::gcd(j,p)==1)
                a[((b*j%p)*j%p)*j%p]=1;
            check(std::count(a.begin(),a.end(),1)==(p==9?2:(p-1)/3));
            if(p>filters[nf-1])tail.push_back(p);
        }
        left = residues({7,9,13,19,31,37,61,67},2,1,C,step);
        right = residues({43,73,79,97,103},1,0,T,jump);
        check(left.size()==5068800 && right.size()==9504768);
        std::reverse(left.begin(),left.end());
    }
    std::vector<U> residues(std::initializer_list<int> ps,U m,U first,U scale,U end)const{
        std::vector<U> v{first};
        for(int p:ps){
            std::vector<U> next;
            next.reserve(v.size()*((p-1)/3));
            for(int j=0;j<p;++j)for(U x:v){
                U y=x+j*m;
                if(pass[p][((scale%p)*(y%p))%p])next.push_back(y);
            }
            check(next.size()==v.size()*((p-1)/3));
            m*=p;
            v.swap(next);
        }
        check(m==end && v.back()<m && std::is_sorted(v.begin(),v.end()));
        return v;
    }
    // Return every valid h in [lo,hi], even when hi exceeds C.
    std::vector<U> window(U lo,U hi)const{
        std::vector<U> h;
        for(U j=lo/jump;j<=hi/jump;++j){
            U off=j*jump;
            auto a=std::lower_bound(right.begin(),right.end(),std::max(lo,off)-off);
            auto b=std::upper_bound(a,right.end(),hi-off);
            for(;a!=b;++a){
                U x=*a+off;
                if(pass[109][((T%109)*(x%109))%109])h.push_back(x);
            }
        }
        return h;
    }
};

struct Stats {
    U rows=0, through=0, hits=0;
    void add(Stats other){ rows+=other.rows; through+=other.through; hits+=other.hits; }
};

struct Slice {
    const Test& test;
    U lo,hi,stride;
    std::vector<U> h,threshold;
    std::array<std::vector<U>,nf> masks;
    explicit Slice(const Test& t,U block,U words):test(t){
        check(block<lifts);
        U a=block*step,b=a+step;
        lo=C-U(W(C)*b/T);
        hi=C+U((test.limit+T-1)/T)-U(W(C)*a/T);
        h=t.window(lo,hi);
        check(!h.empty());
        U n=(h.size()+63)/64;
        stride=n+words;
        // Minimum v for which the last h of each word gives C*v+T*h >= C*T.
        // Positive v<T are odd, so equality cannot occur.
        for(U i=0;i<n;++i){
            U x=h[std::min(h.size(),64*(i+1))-1];
            threshold.push_back(x>=C?0:U((W(T)*(C-x)+C-1)/C));
            // Every possible block of 'words' must contain the full interval.
            if(64*(i+words)<h.size()){
                U prev=x;
                check(W(T)*(h[64*(i+words)]-prev)>test.limit);
            }
        }
        threshold.push_back(0);
        for(int j=0;j<nf;++j){
            U p=filters[j];
            std::vector<U> pos(p*n);
            for(U k=0;k<h.size();++k){
                U r=(T%p)*((h[k]%p+p-C%p)%p)%p;
                pos[r*n+k/64]|=U(1)<<(k%64);
            }
            masks[j].resize(p*stride);
            for(U r=0;r<p;++r){
                U* dst=masks[j].data()+r*stride;
                for(U y=0;y<p;++y)if(test.pass[p][((C%p)*r+y)%p]){
                    const U* src=pos.data()+y*n;
                    #pragma omp simd
                    for(U i=0;i<n;++i)dst[i]|=src[i];
                }
            }
        }
    }
    template<int j> const U* row(U v,U off)const{
        return masks[j].data()+(v%filters[j])*stride+off;
    }
    template<int words> inline void scan(U v,U off,Stats& s)const{
        ++s.rows;
        const U *a=row<0>(v,off),*b=row<1>(v,off),*c=row<2>(v,off),
            *d=row<3>(v,off),*e=row<4>(v,off),*f=row<5>(v,off),
            *g=row<6>(v,off),*i=row<7>(v,off),*j=row<8>(v,off);
        alignas(64) U keep[words];
        U any=0;
        #pragma omp simd reduction(|:any)
        for(int k=0;k<words;++k){
            keep[k]=a[k]&b[k]&c[k]&d[k]&e[k]&f[k]&g[k]&i[k]&j[k];
            any|=keep[k];
        }
        if(!any)return;
        for(int k=0;k<words;++k)for(U x=keep[k];x;x&=x-1){
            U idx=64*(off+k)+__builtin_ctzl(x);
            W total=W(C)*v+W(T)*h[idx];
            if(total<=W(T)*C || total>W(T)*C+test.limit)continue;
            W z=total-W(T)*C;
            ++s.through;
            bool hit=true;
            for(int p:test.tail)if(!test.pass[p][z%p]){hit=false;break;}
            if(hit)++s.hits;
        }
    }
};

template<int words>
Stats segment(const Test& test,U block){
    Slice slice(test,block,words);
    U base=block*step,off=0;
    Stats s;
    std::array<unsigned char,lifts> ok;
    for(U i=0;i<lifts;++i)
        ok[i]=test.pass[127][(C%127)*(i%127)%127] && test.pass[139][(C%139)*(i%139)%139];
    for(U x:test.left){
        U v=x+base;
        if(!ok[v%lifts])continue;
        while(v<slice.threshold[off])++off;
        slice.scan<words>(v,off,s);
    }
    return s;
}
} // namespace cube143

#ifndef CUBE143_CONTROL
int main(int argc,char** argv){
    using namespace cube143;
    if(argc!=2 && argc!=4)return 2;
    Test t(std::stoi(argv[1]));
    U begin=argc==4?std::stoul(argv[2]):0,end=argc==4?std::stoul(argv[3]):lifts;
    check(begin<end && end<=lifts);
    std::cout<<"e,first,stop,rows,through229,hits"<<std::endl;
    Stats total;
    for(U a=begin;a<end;a+=139){
        U b=std::min(end,a+139);
        U rows=0,n=0,hits=0;
        #pragma omp parallel for schedule(static) reduction(+:rows,n,hits)
        for(U j=a;j<b;++j){
            Stats s=t.e==1?segment<40>(t,j):segment<56>(t,j);
            rows+=s.rows;
            n+=s.through;
            hits+=s.hits;
        }
        std::cout<<t.e<<','<<a<<','<<b<<','<<rows<<','<<n<<','<<hits<<std::endl;
        check(!hits);
        total.add({rows,n,hits});
    }
    if(begin==0 && end==lifts)check(total.rows==9792921600UL);
}
#endif
