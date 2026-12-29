// Independent checks for the square windows. These also run in the scalar build.
#define SQUARE446_CONTROL
#include "min14_square446.cpp"
#include <fstream>
#include <sstream>
using namespace square446;

int modular_y(int m){
    U d=959920164403200UL,x=1;
    for(U i=1;i<=143;i++){
        U g=std::gcd(d,i);
        d/=g;
        x=x*(i/g)%m;
    }
    check(d==1);
    return (646354171+x)%m;
}
void rules(const Test& t){
    check(modular_y(8)==3);
    for(int p=3;p<=last;++p){
        bool prime=true;
        for(int j=2;j<p;++j)if(p%j==0)prime=false;
        check(prime==!t.pass[p].empty());
        if(!prime)continue;
        for(int i=0;i<p;++i){
            int a=modular_y(p)*i%p,b=1;
            for(int k=0;k<(p-1)/2;++k)b=b*a%p;
            check((b==1)==bool(t.pass[p][i]));
        }
        int times=(T%p==0)+(C%p==0)+std::count(filters,filters+nf,p)
                  +std::count(t.tail.begin(),t.tail.end(),p);
        check(times==1);
    }
}
void crt(const Test& t){
    // Membership, strict order and the full class count imply completeness.
    U u=8,m=1;
    for(int p:{5,13,19,29,37,43,53}){
        u*=p;
        m*=(p-1)/2;
        for(U v:t.left)check(t.pass[p][(W(v)*C)%p]);
    }
    check(u==step && m==t.left.size() && t.left.back()<step);
    for(U i=0;i<m;++i)check(W(t.left[i])*C%8==3 && (!i || t.left[i]>t.left[i-1]));
    u=m=1;
    for(int p:{3,7,11,17,23,31,41,47}){
        u*=p;
        m*=(p-1)/2;
        for(U x:t.right)check(t.pass[p][(W(x)*T)%p]);
    }
    check(u==jump && m==t.right.size() && t.right.back()<jump);
    for(U i=1;i<m;++i)check(t.right[i]>t.right[i-1]);
    for(U i=0;i<L;++i)check(t.lv[i]==(t.pass[61][W(C)*i%61] && t.pass[71][W(C)*i%71]));
    for(U i=0;i<R;++i)check(t.rh[i]==(t.pass[59][W(T)*i%59] && t.pass[67][W(T)*i%67]));
}
void sample(const Test& t,U j,U k){
    U a=j*step+step*k/128,b=j*step+step*(k+1)/128;
    Slice s(t);
    s.window(a,b);
    // Enumerate every integer h in a slightly larger interval than necessary.
    U lo=U((W(C)*(T-b)+lower)/T)+1,hi=U((limit+W(C)*(T-a))/T);
    U idx=0;
    for(U x=lo;x<=hi;++x){
        bool valid=true;
        for(int p:{3,7,11,17,23,31,41,47,59,67})
            if(!t.pass[p][W(T)*x%p]){valid=false;break;}
        if(valid)check(std::binary_search(s.h.begin(),s.h.end(),x));
    }
    for(U x:s.h){
        check(!idx || s.h[idx-1]<x);
        for(int p:{3,7,11,17,23,31,41,47,59,67})check(t.pass[p][W(T)*x%p]);
        ++idx;
    }
    s.tables(std::make_index_sequence<nf>{});
    for(int f=0;f<nf;++f){
        int p=filters[f];
        for(int r=0;r<p;++r)for(U i=0;i<s.stride*64;i++){
            U bit=s.masks[f][r*s.stride+i/64]>>(i%64)&1;
            bool valid=i<s.h.size() && t.pass[p][(W(C)*r+W(T)*s.h[i]+p-W(C)*T%p)%p];
            check(valid==bool(bit));
        }
    }
    std::vector<U> rows;
    auto it=std::lower_bound(t.left.begin(),t.left.end(),a-j*step);
    for(;it!=t.left.end() && *it+j*step<b;++it){
        U v=*it+j*step;
        if(t.lv[v%L])rows.push_back(v);
    }
    check(rows.size()>128);
    Stats got,ref;
    U off=0;
    for(int i=128;i>=0;--i){
        U v=rows[i*(rows.size()-1)/128];
        s.visit(v,off,got);
        W base=W(C)*(T-v);
        for(U x:s.h){
            W high=W(T)*x;
            if(high<=base+lower || high-base>limit)continue;
            W z=high-base;
            bool accept=true;
            for(int p:filters)if(!t.pass[p][z%p]){accept=false;break;}
            if(!accept)continue;
            ++ref.bins[(z-1)/unit];
            for(int p:t.tail)if(!t.pass[p][z%p]){accept=false;break;}
            ref.hits+=accept;
        }
    }
    check(got.rows==129 && got.bins==ref.bins && got.hits==ref.hits);
}
void synthetic(Test& t){
    // A dense list forces a second read, including the exact upper bound.
    // The lower endpoint is always excluded, even with all bits set.
    mpz_class inv;
    mpz_class c=C,mod=T;
    check(mpz_invert(inv.get_mpz_t(),c.get_mpz_t(),mod.get_mpz_t())!=0);
    t.tail.clear();
    for(W edge:{lower,lower+1,lower+unit,lower+unit+1,limit-1,limit,limit+1}){
        mpz_class residue=(U(edge%T)*inv)%mod;
        U v=residue.get_ui();
        W base=W(C)*(T-v);
        check((base+edge)%T==0);
        U target=U((base+edge)/T);
        Slice s(t);
        U begin=U((base+lower)/T);
        for(U i=0;i<=64*words+52;++i)s.h.push_back(begin+i);
        if(target>s.h.back())s.h.push_back(target);
        s.h.push_back(U((base+limit)/T)+2);
        s.n=(s.h.size()+63)/64;
        s.stride=s.n+2*words;
        s.threshold.assign(s.n+1,0);
        for(int i=0;i<nf;++i){
            auto& mask=s.masks[i];
            mask.resize(s.stride*filters[i]);
            for(U j=0;j<s.h.size();j++)mask[v%filters[i]*s.stride+j/64]|=U(1)<<(j%64);
        }
        Stats got,want;
        U off=0;
        s.visit(v,off,got);
        for(U x:s.h){
            W hi=W(T)*x;
            if(hi<=base+lower || hi>base+limit)continue;
            ++want.bins[(hi-base-1)/unit];
            ++want.hits;
        }
        check(got.extra==1 && got.hits==want.hits && got.bins==want.bins);
        if(edge>=limit-1)check(got.bins.back()==(edge<=limit));
    }
}
// Count starts by v modulo 61*71 before translation. This has no dependency
// on the production partition of each translate into 128 subintervals.
void check_rows(const Test& t,const char* path){
    std::ifstream in(path);
    std::string line;
    check(std::getline(in,line) && line=="first,stop,rows,extra,through139,hits");
    std::array<U,L> hist{};
    for(U x:t.left)++hist[x%L];
    for(U a=0;a<L;a+=61){
        U rows=0;
        for(U j=a;j<a+61;j++)for(U r=0;r<L;r++)
            if(t.lv[(r+j*step)%L])rows+=hist[r];
        check(bool(std::getline(in,line)));
        std::replace(line.begin(),line.end(),',',' ');
        std::istringstream input(line);
        U first,b,n;
        check((input>>first>>b>>n) && first==a && b==a+61 && n==rows);
    }
    check(!std::getline(in,line));
}
int main(int argc,char** argv){
    if(argc>2)return 2;
    Test t;
    rules(t);
    crt(t);
    if(argc==2)check_rows(t,argv[1]);
    sample(t,0,0);
    sample(t,L/2,64);
    sample(t,L-1,127);
    synthetic(t);
    std::cout<<"Square classes, CRT, masks, 387 rows and injected endpoints passed\n";
}
