// Fixed reduced sum Y. If Y = z^e w^q then Y*z^(-e mod q) is a q-th power.
// All z in the stated interval are tested, subject to being local units.
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
#include <type_traits>
#include <utility>
using U = unsigned long;
using W = unsigned __int128;
static_assert(sizeof(U)==8);
void check(bool ok){if(!ok) throw std::runtime_error("two-base check failed");}
int power(int a,int e,int m){
    int b=1;
    while(e--) b=b*a%m;
    return b;
}
bool prime(int p){
    for(int i=2;i*i<=p;++i) if(p%i==0)return false;
    return p>1;
}
struct Rule { int m; std::vector<int> good; };
struct Stats { U count=0, hits=0; };

template<int Q,int E,W T,int Units,int Words,int... Mods>
struct Test {
    using Residue=std::conditional_t<(T<=~U(0)),U,W>;
    static constexpr W limit=W(Units)*1000000000000000000UL;
    static constexpr int filters=sizeof...(Mods);
    static_assert(W(T)*64*Words>limit && Words%8==0);
    static_assert(W(T)*64*(Words-8)<limit);
    struct alignas(64) Row { U bits[Words]; };
    std::vector<Rule> rules;
    std::array<std::vector<Row>,filters> masks;
    int start;
    void add(int m){
        check(m>1 && m<1000);
        // Independently compute the reduced sum modulo m by cancellation.
        U d=959920164403200UL,t=1;
        for(U i=1;i<=143;i++){
            U g=std::gcd(d,i);
            d/=g;
            t=t*(i/g)%m;
        }
        int y=(646354171+t)%m;
        check(d==1 && std::gcd(y,m)==1);
        std::vector<int> powers(m),good(m);
        for(int i=1;i<m;i++) if(std::gcd(i,m)==1)powers[power(i,Q,m)]=1;
        for(int z=0;z<m;z++)good[z]=powers[y*power(z,Q-E%Q,m)%m];
        rules.push_back({m,std::move(good)});
    }
    void prepare(std::vector<int> base){
        for(int m:base)add(m);
        start=rules.size();
        int j=0;
        for(int m:{Mods...}){
            add(m);
            masks[j].resize(m);
            for(int a=0;a<m;++a)for(int k=0;k<64*Words;++k)
                if(rules.back().good[(a+k*(T%m))%m])
                    masks[j][a].bits[k/64]|=U(1)<<(k%64);
            ++j;
        }
        for(int p=3;p<=997;++p)if(prime(p) && p%Q==1 && T%p &&
            ((p!=Mods) && ...))add(p);
    }
    template<size_t... I>
    inline void scan(Residue a,Stats& s,std::index_sequence<I...>) const {
        const U* b[]={masks[I][a%Mods].bits...};
        alignas(64) U v[Words];
        U any=0;
        #pragma omp simd reduction(|:any)
        for(int i=0;i<Words;++i){
            v[i]=(b[I][i] & ...);
            any|=v[i];
        }
        if(!any)return;
        for(int i=0;i<Words;++i)for(U x=v[i];x;x&=x-1){
            W z=a+W(T)*(64*i+__builtin_ctzl(x));
            if(z>limit)continue;
            ++s.count;
            bool hit=true;
            for(unsigned j=start+filters;j<rules.size();++j){
                const auto& r=rules[j];
                if(!r.good[z%r.m]){hit=false;break;}
            }
            s.hits+=hit;
        }
    }
    void run(U expected){
        std::vector<U> base{0};
        U step=1;
        for(int j=0;j<start;++j){
            auto& r=rules[j];
            int m=r.m;
            check(std::gcd(step,U(m))==1 && W(step)*m<=T);
            std::vector<std::vector<W>> offsets(m);
            for(int i=0;i<m;++i)for(int k=0;k<m;++k)
                if(r.good[(i+W(step)*k)%m])offsets[i].push_back(W(step)*k);
            U size=offsets[0].size();
            for(auto& row:offsets)check(size && row.size()==size);
            if(j+1<start){
                check(W(step)*m<=~U(0));
                std::vector<U> next;
                next.reserve(base.size()*size);
                for(U a:base)for(U b:offsets[a%m])next.push_back(a+b);
                base.swap(next);
                step*=m;
                continue;
            }
            check(W(step)*m==T && base.size()*size==expected && base.size()%16==0);
            U chunk=base.size()/16;
            for(U lo=0;lo<base.size();lo+=chunk){
                U count=0,hits=0;
                #pragma omp parallel reduction(+:count,hits)
                {
                    Stats s;
                    #pragma omp for schedule(static)
                    for(U i=lo;i<lo+chunk;++i){
                        U a=base[i];
                        for(Residue b:offsets[a%m])scan(a+b,s,std::make_index_sequence<filters>{});
                    }
                    count+=s.count;
                    hits+=s.hits;
                }
                std::cout<<Q<<','<<E<<','<<Units<<','<<lo*size<<','<<(lo+chunk)*size
                         <<','<<count<<','<<hits<<std::endl;
                check(!hits);
            }
        }
    }
};
template<class Action> void cases(Action action){
    action(Test<9,2,1576592511998596722UL,1400,16,271,307,379,397,433,487>{},
           std::vector<int>{2,7,19,27,37,73,109,127,163,181,199},340623360UL);
    action(Test<8,3,W(629962845708772320UL)*13*29,841000,56,233,241,257,281,313,337>{},
           std::vector<int>{32,3,5,13,17,29,41,73,89,97,113,137,193},1425029760UL);
    action(Test<6,5,14037368037563622024UL,100000,112,103,109,127,139,151,157,163>{},
           std::vector<int>{8,7,9,13,19,31,37,43,61,67,73,79,97},345945600UL);
    action(Test<5,6,6048755646219550UL,40,104,181,191,211,241,251,271,281,311>{},
           std::vector<int>{2,11,25,31,41,61,71,101,131,151},1006387200UL);
}
#ifndef CONTROL
int main(){
    std::cout<<"q,e,limit_e18,first,stop,after_masks,hits"<<std::endl;
    cases([](auto test,auto base,U n){test.prepare(base);test.run(n);});
}
#endif
