// Controls for the fixed d=143 seventh-power search.
#define SEVEN143_CONTROL
#include "min14_seven143.cpp"
using namespace seven143;
void check_classes(const Rules& r){
    for(int m=2;m<=bound;++m)if(!r.good[m].empty()){
        U d=959920164403200UL,f=1;
        for(U i=1;i<=143;++i){
            U g=std::gcd(i,d);
            d/=g;
            f=f*(i/g)%m;
        }
        int y=(646354171+f)%m;
        check(d==1 && std::gcd(y,m)==1);
        std::vector<unsigned char> pass(m);
        for(int t=1;t<m;t++){
            int v=1;
            for(int j=0;j<7;j++)v=v*t%m;
            for(int x=1;x<m;x++){
                int z=v;
                for(int j=0;j<r.job.e;j++)z=z*x%m;
                if(z==y)pass[x]=1;
            }
        }
        check(r.good[m]==pass);
    }
}
void compare(const Rules& r,const std::vector<U>& a,const std::vector<U>& b,U off){
    W offset=off*r.period;
    for(U i=0;i<a.size();i+=17){
        U stop=std::min(i+17,a.size());
        auto s=segment(r,a,b,i,stop,offset);
        Survivors expected;
        U pairs=0,passed=0;
        for(U k=stop;k>i;k--)for(U h:b){
            W sum=W(r.c)*a[k-1]+W(r.t)*h;
            if(sum<=offset || sum>offset+r.limit)continue;
            W z=sum-offset;
            ++pairs;
            bool ok=true;
            for(int p:seven)if(!r.good[p][z%p])ok=false;
            if(!ok)continue;
            ++passed;
            for(int p:r.tail)if(!r.good[p][z%p]){ok=false;break;}
            if(ok)expected.record(z);
        }
        check(s.pairs==pairs && s.passed==passed && s.hits==expected.hits &&
              s.divisors==expected.divisors && s.example==expected.example());
    }
}
void synthetic(){
    Rules r(test);
    r.t=193;r.c=557;r.period=W(r.t)*r.c;
    std::vector<U> a,b;
    for(U v=1;v<r.t;v++)a.push_back(v);
    for(U h=1;h<r.c;h++)b.push_back(h);
    for(int mode:{0,1}){
        for(auto& row:r.good)for(U i=0;i<row.size();i++)row[i]=!mode || i%5!=2;
        r.tail={17};
        for(int j:{0,1})for(U n:{1,2,193,557,12159,12352,12545,107500}){
            r.limit=n;
            compare(r,a,b,j);
        }
    }
}
int main(){
    synthetic();
    Rules r(test);
    check_classes(r);
    auto a=r.build(split.left,r.c,r.t,split.na);
    auto b=r.build(split.right,r.t,r.c,split.nb);
    // Full pair counts with the two lists exchanged. Sample complete
    // production windows at both ends and in the middle by scalar checks.
    for(U j:{0,1}){
        U n=0;
        sweep(b,a,r.c,r.t,r.period*j,r.limit,[&](W,U i,U k){n+=k-i;});
        check(n==(j?3372215526603UL:2311424517UL));
        for(U lo:{0UL,a.size()/2,a.size()-2}){
            W x=W(r.c)*a[lo];
            auto idx=b.begin();
            if(x<j*r.period){
                U target=U((j*r.period-x)/r.t);
                idx=std::lower_bound(b.begin(),b.end(),target);
            }
            auto first=idx-std::min<long>(idx-b.begin(),256);
            auto last=idx+std::min<long>(b.end()-idx,80000);
            compare(r,{a[lo],a[lo+1]},std::vector<U>(first,last),j);
        }
    }
    // Independent direct pass for the smaller (7,2) bound used with (2,7).
    const Job old{7,2,353,s7};
    Rules q(old);
    check_classes(q);
    auto l=q.build(s7.left,q.c,q.t,s7.na),h=q.build(s7.right,q.t,q.c,s7.nb);
    auto u=run(q,l,h,0),v=run(q,l,h,q.period);
    check(!u.divisors && !v.divisors);
    // Recompute with the other CRT split and batched bit sets.
    const Job other{7,2,353,split};
    Rules f(other);
    auto x=f.build(split.left,f.c,f.t,split.na),z=f.build(split.right,f.t,f.c,split.nb);
    auto g=segment(f,x,z,0,x.size(),0),w=segment(f,x,z,0,x.size(),f.period);
    check(g.pairs+w.pairs==u.pairs+v.pairs && g.hits+w.hits==u.hits+v.hits);
    check(!g.divisors && !w.divisors);
    std::cout<<"e,limit_e18,wrap,pairs,after_first,after_second,through599,first_survivor,divisors\n";
    for(int j:{0,1}){
        auto& s=j?v:u;
        std::cout<<2<<','<<old.units<<','<<j<<','<<s.pairs<<','<<s.first<<','<<s.second
                 <<','<<s.hits<<','<<s.example()<<','<<s.divisors<<std::endl;
    }
}
