// Arithmetic, congruence and endpoint controls for min14_cosets143.cpp.
#define DOUBLE143_CONTROL
#include "min14_double143.cpp"
using namespace fixed143;

int power(int a,int k,int m){
    int r=1;
    for(int i=0;i<k;i++)r=r*a%m;
    return r;
}
int residual(int m){
    U d=959920164403200UL,t=1;
    for(U i=1;i<=143;i++){
        U g=std::gcd(i,d);
        d/=g;
        t=t*(i/g)%m;
    }
    check(d==1);
    return (t+646354171)%m;
}
void local(const Rules& r){
    for(int m=2;m<=bound;m++)if(!r.good[m].empty()){
        // Directly test z^e u^d = Y. This also covers 8,9,16,25,32,49.
        int y=residual(m);
        check(std::gcd(y,m)==1);
        std::vector<int> powers;
        for(int u=1;u<m;u++)if(std::gcd(u,m)==1)
            powers.push_back(power(u,r.job.d,m));
        std::sort(powers.begin(),powers.end());
        powers.erase(std::unique(powers.begin(),powers.end()),powers.end());
        for(int z=0;z<m;z++){
            int a=power(z,r.job.e,m);
            bool possible=false;
            for(int x:powers)if(a*x%m==y){possible=true;break;}
            check(bool(r.good[m][z])==possible);
        }
    }
}
void lifts(const Rules& r){
    // Independent brute force on every individual lift, using actual moduli.
    for(auto& ps:{r.job.s.left,r.job.s.right})for(int m:ps){
        U scale=(r.c%m==0?r.t:r.c);
        auto v=r.build({m},scale,m,std::count(r.good[m].begin(),r.good[m].end(),1));
        for(int i=0;i<m;i++)
            check(std::binary_search(v.begin(),v.end(),U(i))==bool(r.good[m][scale*i%m]));
    }
}
void endpoints(Rules& r){
    // Exercise both wraps of the production loop at known inclusive endpoints.
    r.c=103;
    r.t=101;
    r.period=W(r.c)*r.t;
    std::vector<U> a,b;
    for(U i=1;i<r.t;i++)if(i%7!=4)a.push_back(i);
    for(U i=1;i<r.c;i++)if(i%13!=0)b.push_back(i);
    int p=r.job.s.first,q=r.job.s.second;
    r.tail={17,23};
    // Nonempty synthetic hit sets make an always-reject implementation fail.
    for(int m:{p,q,17,23})for(int i=0;i<m;i++)r.good[m][i]=(i%5!=3);
    for(int w:{0,1})for(U cap:{1,2,101,203,204,205,701,10402}){
        r.limit=cap;
        Counts got=run(r,a,b,r.period*w),want;
        for(U x:a)for(U y:b){
            long z=long(r.c*x+r.t*y)-long(r.period*w);
            if(z<=0 || U(z)>cap)continue;
            ++want.pairs;
            if(!r.good[p][z%p])continue;
            ++want.first;
            if(!r.good[q][z%q])continue;
            ++want.second;
            if(r.good[17][z%17] && r.good[23][z%23])want.record(z);
        }
        check(got.pairs==want.pairs && got.first==want.first &&
              got.second==want.second && got.hits==want.hits && got.divisors==want.divisors);
        if(cap==10402)check(got.hits>0);
    }
}
void bit_rows(Rules& r){
    using double143::Batch;
    r.c=557; r.t=131; r.period=W(r.c)*r.t;
    std::vector<U> a,b;
    for(U i=1;i<r.t;i++)a.push_back(i);
    for(U i=1;i<r.c;i++)b.push_back(i);
    // Make every position a hit, then test patterned masks across word edges.
    for(int mode:{0,1}){
        r.tail={19};
        for(auto& v:r.good)for(U i=0;i<v.size();++i)v[i]=(!mode || i%11!=3);
        for(int w:{0,1})for(U cap:{1,131,557,8253,8384,8515,27674,72966}){
            r.limit=cap;
            W offset=w*r.period;
            Batch batch(r,b,offset);
            sweep(a,b,r.t,r.c,offset,cap,[&](W x,U i,U j){batch.append(x,i,j);});
            batch.flush();
            U pairs=0,passing=0,hits=0;
            for(U x:a)for(U y:b){
                long z=long(x*r.c+y*r.t)-long(offset);
                if(z<=0 || U(z)>cap)continue;
                ++pairs;
                bool yes=true;
                for(int p:batch.primes)if(!r.good[p][z%p])yes=false;
                if(yes){
                    ++passing;
                    if(r.good[19][z%19])++hits;
                }
            }
            check(pairs==batch.pairs && passing==batch.passed && hits==batch.hits);
        }
    }
}
int main(){
    for(const auto& w:jobs){
        Rules r(w);
        local(r);
        lifts(r);
        endpoints(r);
    }
    for(const auto& w:double143::cases){
        Rules r(w);
        local(r);
        lifts(r);
        bit_rows(r);
    }
    Survivors test;
    W big=W(3)<<70;
    test.record(big+1);
    check(test.example()=="3541774862152233910273" && test.divisors==0);
    test.y=mpz_class(test.example())*5;
    test.record(big+1);
    check(test.divisors==1);
    std::cout<<"All eight congruences, lifts, wraps, bit masks and divisibility controls passed\n";
}
