// Two further tests for Y = P^4 Q^5 at d=143. Reuse the exact CRT sweep.
#define COSETS143_CONTROL
#include "min14_cosets143.cpp"
namespace double143 {
using namespace fixed143;
const Job cases[]={{4,1,110000,s4},{5,4,2900,s5}};
using Filters=std::array<int,5>;
constexpr Filters four{137,149,157,173,181},five{251,271,281,311,331};
constexpr Filters seven{421,449,463,491,547};
struct Row{W x; U i,j;};
struct Batch : Survivors{
    const Rules& r;
    const std::vector<U>& b;
    W offset;
    Filters primes;
    std::vector<int> tail;
    std::vector<Row> rows;
    std::array<std::vector<U>,5> masks;
    U pairs=0,passed=0;
    static constexpr U cap=65536;
    Batch(const Rules& rules,const std::vector<U>& right,W m):
        r(rules),b(right),offset(m),primes(r.job.d==7?seven:(r.job.d==4?four:five)){
        check(primes[0]==r.job.s.first && primes[1]==r.job.s.second);
        for(int p:primes)check(prime(p) && r.period%p && (p-1)%r.job.d==0);
        for(int p:r.tail)if(std::find(primes.begin(),primes.end(),p)==primes.end())
            tail.push_back(p);
    }
    void tables(U left,U size,U words){
        for(int j=0;j<5;j++){
            U p=primes[j],a=r.t%p,z=offset%p;
            std::vector<U> pos(p*words);
            for(U k=0;k<size;k++){
                U y=(a*(b[left+k]%p)+p-z)%p;
                pos[y*words+k/64]|=U(1)<<(k%64);
            }
            masks[j].assign(p*words,0);
            for(U u=0;u<p;u++){
                U* dst=masks[j].data()+u*words;
                for(U y=0;y<p;y++)if(r.good[p][(u+y)%p]){
                    const U* src=pos.data()+y*words;
                    #pragma omp simd
                    for(U k=0;k<words;k++)dst[k]|=src[k];
                }
            }
        }
    }
    void flush(){
        if(rows.empty())return;
        U left=rows.front().i,size=rows.back().j-left,words=(size+63)/64;
        check(size>0 && size<=cap);
        tables(left,size,words);
        std::vector<U> keep(words);
        for(const Row& row:rows){
            U a=row.i-left,beyond=row.j-left;
            U first=a/64,stop=(beyond+63)/64;
            const U* m[5];
            for(int j=0;j<5;j++)m[j]=masks[j].data()+words*(row.x%primes[j]);
            #pragma omp simd
            for(U k=first;k<stop;k++)
                keep[k]=m[0][k]&m[1][k]&m[2][k]&m[3][k]&m[4][k];
            keep[first]&=~U(0)<<(a%64);
            if(beyond%64)keep[stop-1]&=(U(1)<<(beyond%64))-1;
            for(U k=first;k<stop;k++)for(U bits=keep[k];bits;bits&=bits-1){
                U idx=left+64*k+__builtin_ctzl(bits);
                W z=row.x+W(r.t)*b[idx]-offset;
                check(idx>=row.i && idx<row.j && z>0 && z<=r.limit);
                ++passed;
                bool ok=true;
                for(int p:tail)if(!r.good[p][z%p]){ok=false;break;}
                if(ok)record(z);
            }
        }
        rows.clear();
    }
    void append(W x,U i,U j){
        check(i<j && j<=b.size() && j-i<=cap);
        if(!rows.empty()){
            check(i>=rows.back().i && j>=rows.back().j);
            if(j-rows.front().i>cap)flush();
        }
        rows.push_back({x,i,j});
        pairs+=j-i;
    }
};
}
#ifndef DOUBLE143_CONTROL
int main(int argc,char** argv){
    using namespace double143;
    std::cout<<"d,e,limit_1e18,wrap,left_classes,right_classes,pairs,after_five,through599,first_survivor,divisors"<<std::endl;
    if(argc!=1 && argc!=2)return 2;
    for(const auto& w:cases){
        if(argc==2 && std::stoi(argv[1])!=w.d)continue;
        Rules r(w);
        auto a=r.build(w.s.left,r.c,r.t,w.s.na),b=r.build(w.s.right,r.t,r.c,w.s.nb);
        for(int j=0;j<=1;j++){
            Batch batch(r,b,r.period*j);
            sweep(a,b,r.t,r.c,r.period*j,r.limit,[&](W x,U i,U k){batch.append(x,i,k);});
            batch.flush();
            std::cout<<w.d<<','<<w.e<<','<<w.units<<','<<j<<','<<a.size()<<','<<b.size()
                     <<','<<batch.pairs<<','<<batch.passed<<','<<batch.hits<<','<<batch.example()<<','<<batch.divisors<<std::endl;
            check(!batch.divisors);
        }
    }
}
#endif
