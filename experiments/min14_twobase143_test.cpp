// Direct local equations, scalar rows, and boundary controls.
#define CONTROL
#include <gmpxx.h>
#include "min14_twobase143.cpp"

template<int Q,int E,W T,int Units,int Words,int... Mods>
void control(Test<Q,E,T,Units,Words,Mods...> a,std::vector<int> base,U n){
    a.prepare(base);
    mpz_class y=0,t;
    for(int i:{14,17,24,143}){mpz_fac_ui(t.get_mpz_t(),i);y+=t;}
    check(y%959920164403200UL==0);
    y/=959920164403200UL;
    W step=1;
    U classes=1;
    for(int j=0;j<int(a.rules.size());++j){
        auto& r=a.rules[j];
        int m=r.m;
        int target=mpz_fdiv_ui(y.get_mpz_t(),m);
        std::vector<int> good(m);
        for(int w=1;w<m;++w){
            int u=1;
            for(int k=0;k<Q;++k)u=u*w%m;
            for(int z=1;z<m;++z){
                int v=u;
                for(int k=0;k<E;++k)v=v*z%m;
                if(v==target)good[z]=1;
            }
        }
        check(r.good==good);
        if(j<a.start){
            step*=m;
            classes*=std::count(good.begin(),good.end(),1);
        }
    }
    check(step==T && classes==n);
    for(int j=0;j<a.filters;++j){
        auto& r=a.rules.at(a.start+j);
        for(int i=0;i<r.m;++i)for(int k=0;k<Words*64;++k){
            int bit=a.masks[j][i].bits[k/64]>>(k%64)&1;
            check(bit==r.good[(i+T*k)%r.m]);
        }
    }
    auto index=std::make_index_sequence<sizeof...(Mods)>{};
    for(int i=1;i<=2048;++i){
        W b=T*i/2049;
        Stats s,d;
        a.scan(b,s,index);
        for(W z=b;z<=a.limit;z+=T){
            for(int j=a.start;j<int(a.rules.size());++j){
                auto& r=a.rules[j];
                if(!r.good[z%r.m])break;
                d.count+=j+1==a.start+a.filters;
                d.hits+=j+1==int(a.rules.size());
            }
        }
        check(s.count==d.count && s.hits==d.hits);
    }
    for(auto& table:a.masks)for(auto& row:table)std::fill_n(row.bits,Words,~U(0));
    for(auto& r:a.rules)std::fill(r.good.begin(),r.good.end(),1);
    W edge=a.limit%T;
    check(1<edge && edge<T-1);
    for(W b:{W(1),edge-1,edge,edge+1,T-1}){
        Stats s;
        a.scan(b,s,index);
        check(s.hits==s.count && s.hits==a.limit/T+(b<=edge));
    }
    std::cout<<"Checked "<<Q<<" "<<E<<" "<<n<<std::endl;
}
int main(){
    cases([](auto a,auto base,U n){control(a,base,n);});
}
