// Independent checks for the e=1 computation. See min14_twocubes.md.
#define CUBE143_CONTROL
#include "min14_twocubes.cpp"
using namespace cube143;

int residual(int m){
    U d=959920164403200UL,x=1;
    for(U i=1;i<=143;i++){
        U g=std::gcd(d,i);
        d/=g;
        x=x*(i/g)%m;
    }
    check(d==1);
    return (x+646354171)%m;
}
int power(int x,int k,int m){
    int a=1;
    for(int i=0;i<k;i++)a=a*x%m;
    return a;
}
void classes(const Test& t){
    for(int p=2;p<=last;p++)if(!t.pass[p].empty()){
        int k=p==9?2:(p-1)/3;
        int target=power(residual(p),k,p);
        check(target!=0);
        for(int x=0;x<p;x++)check(t.pass[p][x]==(power(x,k,p)==target));
    }
    // Exact counts, strict order and membership suffice for the CRT lists.
    U n=1,m=2;
    for(int p:{7,9,13,19,31,37,61,67}){
        for(U v:t.left)check(t.pass[p][W(C)*v%p]);
        n*=(p==9?2:(p-1)/3);
        m*=p;
    }
    check(m==step && t.left.size()==n && t.left.front()<m);
    for(U i=0;i<t.left.size();i++)
        check((t.left[i]&1) && (i==0 || t.left[i]<t.left[i-1]));
    n=m=1;
    for(int p:{43,73,79,97,103}){
        for(U h:t.right)check(t.pass[p][W(T)*h%p]);
        n*=(p-1)/3;
        m*=p;
    }
    check(m==jump && t.right.size()==n && t.right.back()<m);
    for(U i=1;i<t.right.size();++i)check(t.right[i-1]<t.right[i]);
}
void sample(Test& t,U j){
    Slice s(t,j,40);
    // Directly enumerate all integers in the interval, without lifting by jump.
    U at=0;
    for(U h=s.lo;h<=s.hi;h++){
        bool yes=true;
        for(int p:{43,73,79,97,103,109})
            if(!t.pass[p][W(T)*h%p]){yes=false;break;}
        if(yes){check(s.h.at(at)==h);++at;}
    }
    check(at==s.h.size());
    // Sample the full set of lifts at both ends and in the interior.
    std::vector<U> vs;
    for(U x:t.left){
        U v=j*step+x;
        if(t.pass[127][W(C)*v%127] && t.pass[139][W(C)*v%139])vs.push_back(v);
    }
    check(!vs.empty());
    for(int synthetic=0;synthetic<=1;synthetic++){
        W old=t.limit;
        if(synthetic){
            for(auto& mask:s.masks)std::fill(mask.begin(),mask.end(),~U(0));
            // Restore zeros in all padding words and bits.
            for(int k=0;k<nf;k++)for(int a=0;a<filters[k];a++)
                for(U i=s.h.size();i<s.stride*64;i++)
                    s.masks[k][a*s.stride+i/64]&=~(U(1)<<(i%64));
        }
        for(U rep=0;rep<=64;rep++){
            U v=vs[rep*(vs.size()-1)/64];
            U off=0;
            while(v<s.threshold.at(off))off++;
            W base=W(C)*(T-v);
            auto idx=std::upper_bound(s.h.begin(),s.h.end(),U(base/T));
            check(idx!=s.h.end());
            if(synthetic){
                // Put a known hit on the inclusive edge, then just outside it.
                W z=W(T)*idx[13]-base;
                check(z>1 && z<=old);
                t.limit=z;
                Stats hit,miss;
                s.scan<40>(v,off,hit);
                t.limit=z-1;
                s.scan<40>(v,off,miss);
                check(hit.through==14 && miss.through==13);
                t.limit=old;
            }
            Stats ref,got;
            for(U h:s.h){
                W w=W(T)*h;
                if(w<=base || w-base>old)continue;
                W z=w-base;
                bool yes=true;
                if(!synthetic)for(int p:filters)
                    if(!t.pass[p][z%p]){yes=false;break;}
                if(!yes)continue;
                ++ref.through;
                for(int p:t.tail)if(!t.pass[p][z%p]){yes=false;break;}
                if(yes)++ref.hits;
            }
            s.scan<40>(v,off,got);
            check(got.rows==1 && ref.through==got.through && ref.hits==got.hits);
        }
    }
}
int main(){
    Test test(1);
    classes(test);
    for(U j:{0UL,1UL,lifts/2,lifts-2,lifts-1})sample(test,j);
    std::cout<<"Cube characters, both CRT lists, five slices and injected endpoints passed\n";
}
