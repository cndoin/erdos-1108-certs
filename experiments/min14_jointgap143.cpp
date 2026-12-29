// Six translated products for the single 143 residual, both directions.
#define main original143_main
#include "min14_factorial143.cpp"
#undef main

struct Target { U d, num, den, width; };
constexpr U S0=959920164403200UL,F0=1928851925UL;
constexpr U w=65536;
constexpr Target targets[]={
    {F0,1,1,2*w},{F0,65,1,w},{S0,48,1,w},{S0,24,1,w},{S0,65,1,w},{S0,65,4,w}
};
Z direct_at(const Z& a,U d,U i){
    Z p=1,base=a+d*i;
    for(U j=1;j<=d;j++)p=p*(base+j)%Y;
    return p;
}
void run(Target t,bool reverse){
    Z value=Y*t.d,center;
    for(int j=0;j<12;j++)value*=t.den;
    mpz_root(center.get_mpz_t(),value.get_mpz_t(),12);
    center/=t.num;
    U length=t.width*t.width;
    Z lo=center-length/2,hi=center+length/2;
    check(0<lo && hi<Y);
    Z a=lo;
    if(reverse)a=Y-hi-1;
    Samples f{a+1,a+2};
    for(U d=1;d<t.width;d*=2){
        Samples next(2*d+1);
        Z even;
        interpolate(f,4*d+1,reverse?32771:d+1,[&](U i,const Z& z){
            if(d<=32 || i==d+1 || i==4*d+1)check(z==direct_at(a,d,i));
            if(i%2==0)even=z;
            else next[i/2]=even*z%Y;
        });
        check(next.front()==f[0]*f[1]%Y);
        f.swap(next);
        U m=2*d;
        if(m==256 || m==4096 || m>=65536){
            Z left=lo,right=hi;
            if(reverse)left=hi-m*m;
            else right=lo+m*m;
            Z p=1;
            for(U i=0;i<m;i++)p=p*f[i]%Y;
            check(p>0 && p<Y && gcd(p,Y)==1);
            std::cout<<t.d<<','<<t.num<<','<<t.den<<','<<reverse<<','<<left<<','<<right<<','<<p<<','<<inverse(p)<<std::endl;
        }
    }
}
int main(){
    std::cout<<"d,numerator,denominator,reverse,lower_exclusive,upper_inclusive,product_mod_Y,inverse_mod_Y"<<std::endl;
    for(auto t:targets)for(bool reverse:{false,true})run(t,reverse);
}
