// Fixed 143 sum, the fourteen integer centers floor(Y^(1/n)) for 2 <= n <= 15.
// Use the existing factorial interpolation unchanged on translated intervals.
#define main original_factorial143_main
#include "min14_factorial143.cpp"
#undef main
#include <sstream>

#ifdef CENTER_EDGES
constexpr U size143=1UL<<17, span143=size143*size143;
#else
constexpr U size143=1UL<<18, span143=size143*size143;
#endif

Z sample143(const Z& a,U d,U i){
    Z r=1,t=a+d*i;
    for(U j=1;j<=d;++j)r=r*(t+j)%Y;
    return r;
}

#ifdef CENTER_EDGES
std::string center143(U n,bool backward,bool right_edge){
#else
std::string center143(U n,bool backward){
#endif
    Z center;
    check(n>=2 && n<=15 && !mpz_root(center.get_mpz_t(),Y.get_mpz_t(),n));
#ifdef CENTER_EDGES
    Z lo=center-3*span143;
    if(right_edge)lo=center+2*span143;
    Z hi=lo+span143;
#else
    Z lo=center-span143/2,hi=center+span143/2;
#endif
    check(lo>0 && hi<Y);
    Z a=lo;
    if(backward)a=Y-hi-1;
    std::ostringstream out;
    Samples f{a+1,a+2};
    for(U d=1;d<size143;d*=2){
        Samples next(2*d+1);
        Z even;
        U tile=backward?(1UL<<17)+53:2*d+1;
        interpolate(f,4*d+1,tile,[&](U i,const Z& z){
            if(d<=32 || i==d+1 || i==4*d+1)check(z==sample143(a,d,i));
            if(i%2==0)even=z;
            else next[i/2]=even*z%Y;
        });
        check(next.front()==f[0]*f[1]%Y);
        f.swap(next);
        U m=2*d;
        if(m==256 || m==4096 || m>=65536){
            Z left=lo,right=hi;
            if(backward)left=hi-m*m;
            else right=lo+m*m;
            Z r=1;
            for(U i=0;i<m;i++)r=r*f[i]%Y;
            check(r>0 && r<Y && gcd(r,Y)==1);
            out<<n<<','<<backward<<','<<left<<','<<right<<','<<r<<','<<inverse(r)<<'\n';
        }
    }
    return out.str();
}

int main(int argc,char** argv){
#ifdef CENTER_EDGES
    if(argc!=1)return 2;
    (void)argv;
    std::cout<<"n,reverse,lower_exclusive,upper_inclusive,product_mod_Y,inverse_mod_Y"<<std::endl;
    #pragma omp parallel for ordered schedule(static,1)
    for(U j=0;j<20;j++){
        auto output=center143(15-j/4,j%2,(j/2)%2);
        #pragma omp ordered
        std::cout<<output<<std::flush;
    }
#else
    if(argc!=1 && argc!=3)return 2;
    U low=argc==1?2:std::stoul(argv[1]), high=argc==1?15:std::stoul(argv[2]);
    check(2<=low && low<=high && high<=15);
    std::cout<<"n,reverse,lower_exclusive,upper_inclusive,product_mod_Y,inverse_mod_Y"<<std::endl;
    #pragma omp parallel for ordered schedule(static,1)
    for(U j=0;j<2*(high-low+1);j++){
        auto output=center143(high-j/2,j%2);
        #pragma omp ordered
        std::cout<<output<<std::flush;
    }
#endif
}
