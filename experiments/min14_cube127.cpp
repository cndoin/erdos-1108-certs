// Fixed d=143. Sieve z for which Y*z is a cube, 0 < z <= 127*10^18.
// Build and replay as documented in min14_cube127.md.
#include <gmpxx.h>
#include <cstdint>
#include <array>
#include <numeric>
#include <vector>
#include <iostream>
#include <stdexcept>
#include <algorithm>
using U=unsigned long;
using W=unsigned __int128;
static_assert(sizeof(U)==8);
constexpr U T=36178783601968098UL;
constexpr W limit=W(127)*1000000000000000000UL;
constexpr int words=56;
static_assert(W(words)*64*T>limit);
void check(bool ok){if(!ok)throw std::runtime_error("cube check failed");}
struct Rule{int p; std::vector<int> good;};
std::vector<Rule> rules;
void prepare(){
    mpz_class y=0,t;
    for(int n:{14,17,24,143}){mpz_fac_ui(t.get_mpz_t(),n);y+=t;}
    check(y%959920164403200UL==0);
    y/=959920164403200UL;
    for(int p=7;p<=997;p++){
        if(p!=9){
            if(p%3!=1) continue;
            bool prime=true;
            for(int j=2;j*j<=p;j++) if(p%j==0)prime=false;
            if(!prime)continue;
        }
        int a=mpz_fdiv_ui(y.get_mpz_t(),p);
        check(std::gcd(a,p)==1);
        std::vector<int> cubes(p),good(p);
        for(int j=1;j<p;j++) if(std::gcd(j,p)==1)cubes[j*j*j%p]=1;
        for(int j=0;j<p;j++)good[j]=cubes[a*j%p];
        check(std::count(good.begin(),good.end(),1)==(p==9?2:(p-1)/3));
        rules.push_back({p,good});
    }
}
constexpr int start=11;
constexpr int filters=10;
alignas(64) U mask[filters][200][words];
void tables(){
    for(int j=0;j<filters;j++){
        const auto &r=rules[start+j];
        check(r.p<=200);
        for(int a=0;a<r.p;a++)for(int k=0;k<64*words;k++)
            if(r.good[(a+(T%r.p)*k)%r.p])
                mask[j][a][k/64]|=U(1)<<(k%64);
    }
}
template<int J,int P> inline const U* row(U a){
    return mask[J][a%P];
}
struct Stats{U count=0,hits=0;};
inline void scan(U a,Stats& s){
    const U *b0=row<0,97>(a),*b1=row<1,103>(a),*b2=row<2,109>(a),
        *b3=row<3,127>(a),*b4=row<4,139>(a),*b5=row<5,151>(a),
        *b6=row<6,157>(a),*b7=row<7,163>(a),*b8=row<8,181>(a),*b9=row<9,193>(a);
    alignas(64) U v[words];
    U any=0;
    #pragma omp simd reduction(|:any)
    for(int k=0;k<words;k++){
        v[k]=b0[k]&b1[k]&b2[k]&b3[k]&b4[k]&b5[k]&b6[k]&b7[k]&b8[k]&b9[k];
        any|=v[k];
    }
    if(!any)return;
    for(int i=0;i<words;i++)for(U x=v[i];x;x&=x-1){
        W z=a+W(T)*(64*i+__builtin_ctzl(x));
        if(z>limit)continue;
        ++s.count;
        bool hit=true;
        for(unsigned j=start+filters;j<rules.size();j++){
            const auto &r=rules[j];
            if(!r.good[z%r.p]){hit=false;break;}
        }
        if(hit)++s.hits;
    }
}
int main(){
    prepare();
    tables();
    const int mods[]={7,9,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181,193};
    for(int i=0;i<start+filters;i++)check(rules.at(i).p==mods[i]);
    std::vector<U> base{1};
    U step=2;
    std::vector<std::vector<U>> lift[2];
    for(int j=0;j<start;j++){
        const auto &r=rules[j];
        int p=r.p;
        std::vector<std::vector<U>> offsets(p);
        for(int i=0;i<p;i++){
            for(int k=0;k<p;k++)if(r.good[(i+step*k)%p])offsets[i].push_back(step*k);
            check(offsets[i].size()==U(p==9?2:(p-1)/3));
        }
        if(j<start-2){
            std::vector<U> next;
            next.reserve(base.size()*offsets[0].size());
            for(U a:base)for(U b:offsets[a%p])next.push_back(a+b);
            base.swap(next);
        }else lift[j-start+2]=std::move(offsets);
        step*=p;
    }
    check(step==T && base.size()==70963200);
    std::cout<<"first,stop,through193,hits"<<std::endl;
    for(int lo=0;lo<int(base.size());lo+=1108800){
        int hi=lo+1108800;
        U count=0,hits=0;
        #pragma omp parallel reduction(+:count,hits)
        {
            Stats s;
            #pragma omp for schedule(static)
            for(int i=lo;i<hi;i++){
                U a=base[i];
                for(U b:lift[0][a%73])
                    for(U c:lift[1][(a+b)%79])scan(a+b+c,s);
            }
            count+=s.count;
            hits+=s.hits;
        }
        std::cout<<lo<<','<<hi<<','<<count<<','<<hits<<std::endl;
        check(!hits);
    }
    return 0;
}
