// Extend the d=143 test Y = z u^3. Work in consecutive slices of the CRT coordinate v.
#define CUBE143_CONTROL
#include "min14_twocubes.cpp"
#if defined(__AVX512VBMI__) && !defined(CUBETAIL_SCALAR)
#include <immintrin.h>
#endif
namespace tail143 {
using cube143::U;
using cube143::W;
using cube143::check;
using cube143::Test;
constexpr U t=19361591722862298UL,c=851615350125649UL;
constexpr U bins=127*139,step=t/bins,jump=c/(151*157);
constexpr W lower=4000*cube143::unit,upper=182126*cube143::unit;
constexpr U len=(upper-lower)/t;
constexpr int mods[]={163,181,193,199,211,223,229,241};
constexpr U N=std::size(mods);
static_assert(t==step*bins && c==jump*151*157 && (t%2)==0 && upper<W(t)*c);
using V=std::vector<U>;
struct Data {
    Test test{1};
    V left,right;
    std::array<unsigned char,bins> lv;
    std::array<unsigned char,151*157> rh;
    Data(){
        left=test.residues({7,9,13,19,43,73,103,109},2,1,c,step);
        right=test.residues({31,37,61,67,79,97},1,0,t,jump);
        check(left.size()==39481344 && right.size()==43929600);
        std::reverse(left.begin(),left.end());
        for(U i=0;i<lv.size();++i)lv[i]=test.pass[127][W(c)*i%127]&&test.pass[139][W(c)*i%139];
        for(U i=0;i<rh.size();++i)rh[i]=test.pass[151][W(t)*i%151]&&test.pass[157][W(t)*i%157];
        check(test.tail.front()==241);
    }
    // h such that c*v + t*(h-c) <= bound
    static U cut(U v,W bound){return (W(c)*(t-v)+bound)/t;}
    void window(V& h,U a,U b)const{
        h.clear();
        for(U k=a/jump;k<=b/jump;k++){
            U off=k*jump;
            auto u=std::lower_bound(right.begin(),right.end(),std::max(a,off)-off);
            auto end=std::upper_bound(u,right.end(),b-off);
            while(u!=end){
                U x=off+*u++;
                if(rh[x%rh.size()])h.push_back(x);
            }
        }
    }
};
struct Counts {
    U rows=0,mid=0,last=0;
};
struct Worker {
    const Data& d;
    V h,mask[N];
    std::vector<unsigned char> residue;
    U stride;
    explicit Worker(const Data& data):d(data){}
    void prepare(){
        stride=(h.size()+63)/64;
        residue.resize(64*stride);
        for(U j=0;j<N;j++){
            U p=mods[j];
            for(U k=0;k<h.size();k++)residue[k]=t%p*((h[k]+p-c%p)%p)%p;
            unsigned char lut[512];
            for(U i=0;i<512;i++)lut[i]=d.test.pass[p][i%p]?255:0;
            mask[j].resize(p*stride);
            for(U r=0;r<p;r++){
                U* dst=mask[j].data()+r*stride;
                const unsigned char* q=lut+c%p*r%p;
#if defined(__AVX512VBMI__) && !defined(CUBETAIL_SCALAR)
                auto a=_mm512_loadu_si512(q),b=_mm512_loadu_si512(q+64);
                auto e=_mm512_loadu_si512(q+128),f=_mm512_loadu_si512(q+192);
                for(U k=0;k<stride;k++){
                    auto x=_mm512_loadu_si512(residue.data()+64*k);
                    auto u=_mm512_permutex2var_epi8(a,x,b);
                    auto v=_mm512_permutex2var_epi8(e,x,f);
                    dst[k]=_mm512_movepi8_mask(_mm512_ternarylogic_epi32(x,v,u,0xca));
                }
#else
                std::fill_n(dst,stride,0);
                for(U k=0;k<h.size();k++)if(q[residue[k]])dst[k/64]|=U(1)<<(k%64);
#endif
            }
        }
    }
    template<std::size_t... I>
    inline void visit(U v,U a,U b,Counts& stats,std::index_sequence<I...>){
        const U* q[]={mask[I].data()+stride*(v%mods[I])...};
        U start=a/64,last=(b-1)/64;
        for(U k=start;k<=last;k++){
            U keep=(q[I][k]&...);
            if(!keep)continue;
            if(k==start)keep&=~U(0)<<(a%64);
            if(k==last)keep&=~U(0)>>(63-(b-1)%64);
            for(;keep;keep&=keep-1){
                U i=64*k+__builtin_ctzl(keep);
                W z=W(c)*v+W(t)*h[i]-W(c)*t;
                check(lower<z && z<=upper);
                stats.mid++;
                bool ok=true;
                for(int p:d.test.tail)if(!d.test.pass[p][z%p]){ok=false;break;}
                stats.last+=ok;
            }
        }
    }
    Counts run(U block){
        Counts stats;
        U off=block*step;
        constexpr U batch=24576;
        V vs;
        vs.reserve(batch);
        for(U start=0;start<d.left.size();start+=batch){
            vs.clear();
            U stop=std::min(start+batch,d.left.size());
            for(U k=start;k<stop;k++){
                U v=off+d.left[k];
                if(d.lv[v%bins])vs.push_back(v);
            }
            if(vs.empty())continue;
            stats.rows+=vs.size();
            d.window(h,Data::cut(vs.front(),lower)+1,Data::cut(vs.back(),upper));
            if(h.empty())continue;
            prepare();
            U a=0,b=0;
            for(U v:vs){
                W base=W(c)*(t-v);
                while(a<h.size() && W(t)*h[a]<=base+lower)a++;
                if(b<a)b=a;
                while(b<h.size() && W(t)*h[b]<=base+upper)b++;
                if(a<b)visit(v,a,b,stats,std::make_index_sequence<N>{});
            }
        }
        return stats;
    }
};
}
#ifndef CUBETAIL_CHECK
int main(int argc,char** argv){
    using namespace tail143;
    if(argc!=3)return 2;
    U begin=std::stoul(argv[1]),end=std::stoul(argv[2]);
    check(begin<end && end<=bins);
    Data d;
    std::cout<<"block,rows,through241,through997"<<std::endl;
    #pragma omp parallel
    {
        Worker w(d);
        #pragma omp for schedule(dynamic)
        for(U j=begin;j<end;j++){
            auto s=w.run(j);
            #pragma omp critical
            std::cout<<j<<','<<s.rows<<','<<s.mid<<','<<s.last<<std::endl;
            check(s.last==0);
        }
    }
}
#endif
