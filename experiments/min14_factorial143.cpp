// Fixed factorial congruences for the reduced sum at d = 143.
// Consecutive Lagrange interpolation as in the 2019 fast-factorial note
// cited in min14_factorial143.md. Only unit denominators are used.
#include <gmpxx.h>
#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Z = mpz_class;
using U = unsigned long;
using Samples = std::vector<Z>;
static_assert(GMP_NUMB_BITS == 64 && sizeof(U) == 8);

void check(bool ok) {
    if (!ok) throw std::runtime_error("factorial identity failed");
}
Z reduced_sum() {
    Z sum=0, t, D("959920164403200");
    for (U m : {14,17,24,143}) {
        mpz_fac_ui(t.get_mpz_t(),m);
        sum+=t;
    }
    check(sum%D==0);
    return sum/D;
}
const Z Y=reduced_sum();

Z inverse(const Z& a) {
    Z z;
    check(mpz_invert(z.get_mpz_t(),a.get_mpz_t(),Y.get_mpz_t()) != 0);
    check(z*a%Y==1);
    return z;
}

Z direct(U d, U i) {
    Z r=1;
    for (U j=1;j<=d;++j) r=r*(i*d+j)%Y;
    return r;
}

// Kronecker substitution for ordinary polynomial multiplication in GMP.
// Slots are 1600 bits. All coefficients are canonical residues modulo Y.
constexpr U limbs=25;
struct Packed {
    Z value;
    mp_limb_t *data;
    explicit Packed(U n) {
        data=mpz_limbs_write(value.get_mpz_t(),limbs*n);
        std::fill_n(data,limbs*n,0);
    }
    void put(U i,const Z &z) {
        check(z>=0 && z<Y);
        std::copy_n(mpz_limbs_read(z.get_mpz_t()),mpz_size(z.get_mpz_t()),data+i*limbs);
    }
    Z finish(U n) {
        mpz_limbs_finish(value.get_mpz_t(),limbs*n);
        return std::move(value);
    }
};

Z slot(const Z& pack,U i) {
    U pos=i*limbs, size=mpz_size(pack.get_mpz_t());
    if (pos>=size) return 0;
    Z z;
    mpz_import(z.get_mpz_t(),std::min(limbs,size-pos),-1,sizeof(mp_limb_t),0,0,
               mpz_limbs_read(pack.get_mpz_t())+pos);
    z%=Y;
    return z;
}

// For F_d(x) = product_{j=1}^d (d*x+j), stream F_d(0),...,F_d(last).
// f contains the first d+1 samples. Use ordinary tiled convolution of
// F_d(i)*(-1)^(d-i)/(i! (d-i)!) with the sequence 0,1,1/2,1/3,...
template<class Emit>
void interpolate(const Samples& f,U last,U tile,Emit emit) {
    const U d=f.size()-1;
    check(last>d && (d+1)*Y*Y < (Z(1)<<(64*limbs)));
    tile=std::min(d+1,tile);
    for (U i=0;i<=d;++i) emit(i,f[i]);
    Z fact=1;
    for (U i=1;i<=d;++i) fact=fact*i%Y;
    Z weight=inverse(fact);
    if (d%2) weight=Y-weight;
    const U parts=d/tile+1;
    Samples a(parts),b(parts);
    for (U j=0;j<parts;++j) {
        U len=std::min(tile,d+1-j*tile);
        Packed block(len);
        for (U k=0;k<len;++k) {
            U i=j*tile+k;
            if (i) weight=(Y-weight)*(d+1-i)*inverse(i)%Y;
            block.put(k,f[i]*weight%Y);
        }
        a[j]=block.finish(len);
    }
    check(weight*fact%Y==1);

    Z acc=0, falling=fact;
    for (U j=0;j<=last/tile;++j) {
        U len=std::min(tile,last+1-j*tile);
        Packed block(len);
        for (U k=0;k<len;++k) {
            U i=j*tile+k;
            if (i) block.put(k,inverse(i));
        }
        b[j%parts]=block.finish(len);
        for (U k=0;k<parts && k<=j;++k)
            acc+=a[k]*b[(j-k)%parts];
        for (U k=0;k<len;++k) {
            U i=j*tile+k;
            if (i<=d) continue;
            // At i=d+1 this is (d+1)!, then update by i/(i-d-1).
            falling=falling*i%Y;
            if (i>d+1) falling=falling*inverse(i-d-1)%Y;
            Z z=falling*slot(acc,k)%Y;
            emit(i,z);
        }
        acc >>= 64*limbs*tile;
    }
}

void record(U k,const Z& r) {
    check(r>0 && r<Y && gcd(r,Y)==1);
    std::cout<<k<<','<<r<<','<<inverse(r)<<std::endl;
}

int main(int argc,char** argv) {
    bool small=argc==2 && std::string(argv[1])=="--test";
    const bool longer=argc==2 && std::string(argv[1])=="--long";
    if (!small && !longer && argc!=1) return 2;
    const U width=small?512:1UL<<22;
    const U tile=small?73:1UL<<20;
    std::cout<<"K,factorial_mod_Y,inverse_mod_Y\n";
    Samples f{1,2};
    for (U d=1;d<width;d*=2) {
        Samples next(2*d+1);
        Z even;
        interpolate(f,4*d+1,tile,[&](U i,const Z& z){
            if (small) check(direct(d,i)==z);
            if (i%2==0) even=z;
            else next[i/2]=even*z%Y;
        });
        check(next.front()==f[0]*f[1]%Y);
        f.swap(next);
        if (d<=512 || 2*d==width) {
            Z r=1;
            for (U i=0;i<2*d;++i) r=r*f[i]%Y;
            record(4*d*d,r);
        }
    }
    Z r=1;
    const U blocks=longer?27:4;
    interpolate(f,blocks*width-1,tile,[&](U i,const Z& z){
        if (small || i==width+1 || i==2*width || i==4*width-1 || i==blocks*width-1)
            check(z==direct(width,i));
        r=r*z%Y;
        if ((i+1)%width==0 && i+1>width)
            record(width*(i+1),r);
    });
    return 0;
}
