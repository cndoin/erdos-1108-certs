// Independent sign convention, direct congruences and scalar fifth-power pass.
#define COSETS143_CONTROL
#include "min14_cosets143.cpp"
using namespace fixed143;
using Pair=std::array<unsigned short,2>;

void local(const Rules& r){
    for(int m=2;m<=599;m++)if(!r.good[m].empty()){
        U d=959920164403200UL,rem=1;
        for(U j=1;j<=143;j++){
            U h=std::gcd(d,j);
            rem=rem*(j/h)%m;
            d/=h;
        }
        check(d==1);
        U y=(rem+646354171)%m;
        for(int x=0;x<m;x++){
            bool found=false;
            for(int w=0;w<m;w++)
                if(U(x)*x%m*w%m*w%m*w%m*w%m*w%m==y){found=true;break;}
            check(found==bool(r.good[m][x]));
        }
    }
}

int main(){
#ifdef FIFTH_CONTINUE
    const Job task{5,2,220,s5};
#else
    const Job task{5,2,100,s5};
#endif
    Rules r(task);
    local(r);
    auto a=r.build(s5.left,r.t-r.c%r.t,r.t,s5.na);
    auto b=r.build(s5.right,r.t,r.c,s5.nb);
    // x = T h - C v. Extend the sorted h list beyond C just far enough.
    U count=b.size();
    for(U i=0;i<count && W(r.t)*b[i]<=r.limit;i++)b.push_back(b[i]+r.c);
    std::vector<Pair> rem(b.size());
    for(U i=0;i<b.size();i++){
        rem[i][0]=(r.t%251)*(b[i]%251)%251;
        rem[i][1]=(r.t%271)*(b[i]%271)%271;
    }
    U pairs=0,passed=0;
    std::vector<W> found;
    constexpr U pieces=64;
    #pragma omp parallel for reduction(+:pairs,passed) schedule(static)
    for(U piece=0;piece<pieces;piece++){
        U lo=a.size()*piece/pieces,hi=a.size()*(piece+1)/pieces;
        U i=std::upper_bound(b.begin(),b.end(),U(W(r.c)*a[lo]/r.t))-b.begin(),j=i;
        for(U k=lo;k<hi;k++){
            W base=W(r.c)*a[k];
#ifdef FIFTH_CONTINUE
            while(i<b.size() && W(r.t)*b[i]<=base+100*unit)++i;
#else
            while(i<b.size() && W(r.t)*b[i]<=base)++i;
#endif
            if(j<i)j=i;
            while(j<b.size() && W(r.t)*b[j]<=base+r.limit)++j;
            pairs+=j-i;
            U u=251-base%251,v=271-base%271;
            for(U h=i;h<j;h++){
                if(!r.good[251][(rem[h][0]+u)%251] || !r.good[271][(rem[h][1]+v)%271])continue;
                W x=W(r.t)*b[h]-base;
                check(x>0 && x<=r.limit);
                if(!r.good[281][x%281] || !r.good[311][x%311] || !r.good[331][x%331])continue;
                ++passed;
                bool ok=true;
                for(int p=2;p<=599;p++)if(!r.good[p].empty() && !r.good[p][x%p]){ok=false;break;}
                if(ok){
                    #pragma omp critical
                    found.push_back(x);
                }
            }
        }
    }
    std::sort(found.begin(),found.end());
    std::cout<<"pairs,after_five,through599\n"<<pairs<<','<<passed<<','<<found.size()<<"\n";
    for(W x:found){
        Survivors s;
        s.record(x);
        std::cout<<s.example()<<"\n";
    }
}
