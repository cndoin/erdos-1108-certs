// Check each residue against Euler's criterion and inject boundary hits.
#define main sum143_driver
#include "min14_balance143_check.cpp"
#undef main

void rules(const Conditions& t,const mpz_class& A){
    for(U p=3;p<=599;p+=2){
        bool prime=true;
        for(U d=2;d<p;d++)if(p%d==0)prime=false;
        if(!prime)continue;
        // Compute S mod pD before exact division, even for p dividing D.
        U den=959920164403200UL,m=p*den,fac=1,s=0;
        for(U j=1;j<=143;j++){
            fac=H(fac)*j%m;
            if(j==14||j==17||j==24||j==143)s=(s+fac)%m;
        }
        check(s%den==0 && s/den!=0);
        U y=s/den,a=mpz_fdiv_ui(A.get_mpz_t(),p);
        for(U i=0;i<p;i++){
            U x=(i+a)*y%p,b=1;
            for(U k=0;k<(p-1)/2;k++)b=b*x%p;
            check((b==1)==bool(t.pass[p][i]));
        }
    }
}

void edges(Conditions& t){
    mpz_class inv;
    mpz_class c=C,m=T;
    check(mpz_invert(inv.get_mpz_t(),c.get_mpz_t(),m.get_mpz_t())!=0);
    for(U z:{0UL,1UL,2UL,t.D-1,t.D,t.D+1}){
        mpz_class vr=(inv*z)%m;
        U v=vr.get_ui();
        H base=H(C)*(T-v);
        check((base+z)%T==0);
        U target=(base+z)/T;
        for(U pos:{0UL,1UL,62UL,63UL,64UL,65UL,127UL,128UL}){
            check(target>=pos);
            t.right.resize(161);
            std::iota(t.right.begin(),t.right.end(),target-pos);
            // No two indices in this artificial row have the same
            // simultaneous residues at 61 and 67.
            for(U p=61;p<=599;p++){
                std::fill_n(t.pass[p],p,0);
                t.pass[p][z%p]=255;
            }
            auto ub=[&](H x){
                return U(std::upper_bound(t.right.begin(),t.right.end(),U(x/T))-t.right.begin());
            };
            U a=ub(base),b=ub(base+t.D),s=0,r=0,f=0;
            Part w(t);
            if(a<b){
                w.build(a,b);
                w.visit(v,a,b,s,r,f,std::make_index_sequence<N>{});
            }
            check(s==U(1<=z && z<=t.D) && r==s && f==s);
        }
    }
}

int main(){
    mpz_class sum=0,p;
    for(U n:{14,17,24,143}){
        mpz_fac_ui(p.get_mpz_t(),n);
        sum+=p;
    }
    for(U scale:{462,1848,77}){
        mpz_class value=sum;
        if(scale==77)value/=2*1024*243;
        mpz_class g;
        check(!mpz_root(g.get_mpz_t(),value.get_mpz_t(),6));
        U d=unit*(scale==462?3:scale==77?2:1);
        mpz_class A=g/scale-d/2;
        Conditions t(A,d,scale);
        rules(t,A);
        edges(t);
    }
    std::cout<<"Three translated residue tables and 144 synthetic boundary cases passed\n";
}
