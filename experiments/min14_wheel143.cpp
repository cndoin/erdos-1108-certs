// Products for the fixed d=143 sum. Reuse the archived GMP interpolator.
#define main archived_factorial_main
#include "min14_factorial143.cpp"
#undef main

namespace wheel143 {
Z exact(U a,U m,U d,U i){
    Z z=1;
    for(U j=0;j<d;j++)z=z*(a+m*(d*i+j))%Y;
    return z;
}

void run(U m,U r,U start,U stop,bool small){
    check((m==6 && (r==1 || r==5) && 5<=start && stop<=32) ||
          (m==2 && r==1 && ((start==15 && stop==16)||(start==30 && stop==32))));
    check(start<stop);
    // In the two odd-product jobs the effective step count is one or two.
    const U w=small?512:1UL<<22,per=w*w,tile=small?73:w/2+1;
    const U a=m*(start*per)+r;
    auto save=[&](U count,const Z& z){
        Z u=inverse(z);
        check(0<z && z<Y && gcd(z,Y)==1 && z*u%Y==1);
        std::cout<<m<<','<<r<<','<<start<<','<<count<<','<<z<<','<<u<<std::endl;
    };
    auto verify=[&](U d,U i,const Z& z){
        if(small || d<=32 || i==d+1 || i==4*d+1)
            check(z==exact(a,m,d,i));
    };
    Samples f{a,a+m};
    for(U d=1;d<w;d*=2){
        Samples next(2*d+1);
        Z even;
        interpolate(f,4*d+1,tile,[&](U i,const Z& z){
            verify(d,i,z);
            if(i%2==0)even=z;
            else next[i/2]=even*z%Y;
        });
        check(next.front()==f[0]*f[1]%Y);
        f.swap(next);
        if(2*d==256 || 2*d==4096 || 2*d==65536 || 2*d==1048576 || 2*d==2097152 || 2*d==w){
            Z z=1;
            for(U i=0;i<2*d;i++)z=z*f[i]%Y;
            save(4*d*d,z);
        }
    }
    if(stop-start==1)return;
    Z z=1;
    interpolate(f,(stop-start)*w-1,tile,[&](U i,const Z& v){
        if(small || i==w+1 || (i+1)%w==0)check(v==exact(a,m,w,i));
        z=z*v%Y;
        if((i+1)%w==0 && i+1>w)save((i+1)*w,z);
    });
}
}
int main(int argc,char** argv){
    if(argc!=5 && argc!=6)return 2;
    bool small=argc==6 && std::string(argv[5])=="--small";
    if(argc==6 && !small)return 2;
    std::cout<<"stride,residue,start,count,product_mod_Y,inverse_mod_Y"<<std::endl;
    wheel143::run(std::stoul(argv[1]),std::stoul(argv[2]),std::stoul(argv[3]),std::stoul(argv[4]),small);
    return 0;
}
