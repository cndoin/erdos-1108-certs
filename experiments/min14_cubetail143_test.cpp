// Check the two CRT lists and every block population. Independently sample masks and endpoints.
#define CUBETAIL_CHECK
#include "min14_cubetail143.cpp"
#include <fstream>
#include <sstream>
using namespace tail143;

int main(int argc,char** argv){
    Data d;
    mpz_class y=0,f=1;
    for(U i=1;i<=143;i++){
        f*=i;
        if(i==14 || i==17 || i==24 || i==143)y+=f;
    }
    check(y%959920164403200UL==0);
    y/=959920164403200UL;
    auto good=[&](U x,U p){
        U b=mpz_fdiv_ui(y.get_mpz_t(),p);
        U e=(p-1)/3;
        U r=1,s=1;
        for(U k=0;k<e;k++){r=r*(x%p)%p;s=s*b%p;}
        return r==s && s!=0;
    };
    V remaining;
    for(U p=2;p<=997;p++){
        bool prime=true;
        for(U k=2;k*k<=p;k++)if(p%k==0)prime=false;
        if(!(p==9 || (p%3==1 && prime)))continue;
        check(d.test.pass[p].size()==p);
        for(U r=0;r<p;r++)check(good(r,p)==bool(d.test.pass[p][r]));
        if(p>=241)remaining.push_back(p);
    }
    check(remaining==V(d.test.tail.begin(),d.test.tail.end()));
    check(std::gcd(c,t)==1);
    check(V(mods,mods+N)==V{163,181,193,199,211,223,229,241});
    auto verify=[&](const V& list,U base,U scale,U final,std::initializer_list<U> ps){
        U n=1;
        for(U p:ps){
            n*=(p-1)/3;
            base*=p;
            std::array<bool,256> valid{};
            for(U j=0;j<p;j++)valid[j]=good(j*(scale%p),p);
            for(U x:list)check(valid[x%p]);
        }
        check(list.size()==n && base==final);
        for(U i=0;i<n;i++){
            check(list[i]<base);
            if(scale==c)check(list[i]%2==1);
            if(i)check(scale==c?list[i]<list[i-1]:list[i]>list[i-1]);
        }
    };
    verify(d.left,2,c,step,{7,9,13,19,43,73,103,109});
    verify(d.right,1,t,jump,{31,37,61,67,79,97});
    V freq(bins),pop(bins);
    for(U v:d.left)freq[v%bins]++;
    for(U i=0;i<bins;i++)check(d.lv[i]==(good(W(c)*i%127,127)&&good(W(c)*i%139,139)));
    for(U i=0;i<d.rh.size();i++)check(d.rh[i]==(good(W(t)*i%151,151)&&good(W(t)*i%157,157)));
    for(U j=0;j<bins;j++){
        U shift=(j*step)%bins;
        for(U k=0;k<bins;k++)pop[j]+=freq[k]*d.lv[(k+shift)%bins];
    }
    check(std::accumulate(pop.begin(),pop.end(),U(0))==76277956608UL);
    Worker w(d);
    for(U block:{0UL,1UL,bins/2,bins-2,bins-1}){
        for(U idx:{0UL,d.left.size()/2,d.left.size()-1}){
            U v=block*step+d.left[idx];
            W b=W(c)*(t-v);
            U a=Data::cut(v,lower),e=Data::cut(v,upper);
            check(W(t)*a<=b+lower && W(t)*(a+1)>b+lower);
            check(W(t)*e<=b+upper && W(t)*(e+1)>b+upper);
            d.window(w.h,a+1,e);
            V actual;
            for(U x=a+1;x<=e;x++){
                bool ok=true;
                for(U p:{31,37,61,67,79,97,151,157}){
                    if(!d.test.pass[p][W(t)*x%p]){ok=false;break;}
                }
                if(ok)actual.push_back(x);
            }
            check(actual==w.h && !actual.empty());
            w.prepare();
            for(U j=0;j<N;j++){
                U p=mods[j];
                for(U r=0;r<p;r++)for(U k=0;k<actual.size();k++){
                    W z=W(c)*r+W(t)*actual[k]+W(c)*t*(p-1);
                    check(((w.mask[j][r*w.stride+k/64]>>(k%64))&1)==d.test.pass[p][z%p]);
                }
            }
            Counts result;
            w.visit(v,0,w.h.size(),result,std::make_index_sequence<N>{});
            U n=0,hits=0;
            for(U x:actual){
                W z=W(t)*x-b;
                bool ok=true;
                for(U p:mods)if(!good(z%p,p))ok=false;
                if(ok){
                    n++;
                    for(U p:remaining)if(!good(z%p,p))ok=false;
                    hits+=ok;
                }
            }
            check(n==result.mid && hits==result.last);
        }
    }
    std::vector<bool> seen(bins);
    U count=0;
    for(int k=1;k<argc;k++){
        std::ifstream in(argv[k]);
        std::string line;
        check(std::getline(in,line) && line=="block,rows,through241,through997");
        while(std::getline(in,line)){
            std::replace(line.begin(),line.end(),',',' ');
            std::istringstream s(line);
            U j,n,r,z;
            check((s>>j>>n>>r>>z) && s.eof() && j<bins && !seen[j]);
            check(n==pop[j] && n>r && r>0 && z==0);
            seen[j]=true;
            count++;
        }
    }
    std::cout<<"Checked CRT populations, sampled masks and "<<count<<" supplied rows of "<<bins<<"."<<std::endl;
}
