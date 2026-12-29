// Fixed d=143. Two residue classes in (24 H, 30 H], H=2^44.
// Use the repository's unmodified factorial interpolation.
#define main old143_main
#include "min14_factorial143.cpp"
#undef main

constexpr U H=1UL<<44;
constexpr U width=1UL<<20;
constexpr U tile=width/2+1;
constexpr U piece=width*width;
static_assert(16*piece==H);

Z local(U base,U d,U i){
    Z z=1;
    for(U j=0;j<d;j++)z=z*(base+6*(i*d+j))%Y;
    return z;
}

void progression(U start,U steps,U residue,bool control){
    check(start>=64 && steps>=2 && start+steps<=80 && (residue==1 || residue==5));
    U base=6*start*piece+residue;
    U w=control?512:width;
    U t=control?73:tile;
    auto save=[&](U len,const Z& p){
        Z u=inverse(p);
        check(gcd(p,Y)==1 && p*u%Y==1);
        std::cout<<start<<','<<residue<<','<<len<<','<<p<<','<<u<<std::endl;
    };
    Samples f{base,base+6};
    for(U d=1;d<w;d*=2){
        Samples next(2*d+1);
        Z even;
        interpolate(f,4*d+1,t,[&](U i,const Z& z){
            if(control || d<=32 || i==d+1 || i==4*d+1)check(z==local(base,d,i));
            if(i%2==0)even=z;
            else next[i/2]=even*z%Y;
        });
        check(next.front()==f[0]*f[1]%Y);
        f.swap(next);
        if(2*d==256 || 2*d==4096 || 2*d==65536){
            Z p=1;
            for(U j=0;j<2*d;j++)p=p*f[j]%Y;
            save(4*d*d,p);
        }
    }
    Z p=1;
    interpolate(f,steps*w-1,t,[&](U i,const Z& z){
        if(control || (i+1)%w==0 || i==w+1)check(z==local(base,w,i));
        p=p*z%Y;
        if((i+1)%w==0)save((i+1)*w,p);
    });
}

int main(int argc,char** argv){
    if(argc!=4 && argc!=5)return 2;
    bool small=argc==5 && std::string(argv[4])=="--test";
    if(argc==5 && !small)return 2;
    std::cout<<"start,residue,count,product_mod_Y,inverse_mod_Y"<<std::endl;
    progression(std::stoul(argv[1]),std::stoul(argv[2]),std::stoul(argv[3]),small);
    return 0;
}
