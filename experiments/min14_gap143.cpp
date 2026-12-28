// Independent verification of all seven weighted-sum intervals at d=143.
// Direct (x,y) enumeration, translated CRT lists and 64-bit masks.
#include <algorithm>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>
using namespace std;
using U = uint64_t;
constexpr U H = 21000000000000ULL;

mpz_class residual() {
    mpz_class s = 0, f = 1, c("959920164403200");
    for (int i=1;i<=143;++i) {
        f *= i;
        if (i==14 || i==17 || i==24 || i==143) s += f;
    }
    if (s%c!=0) throw logic_error("division");
    return s/c;
}

struct Local {
    unsigned p;
    vector<unsigned char> ok;
    vector<U> mask;

    Local(unsigned q, unsigned m, unsigned n, const mpz_class& y, const mpz_class& z)
        : p(q),ok(p,0) {
        unsigned a = mpz_fdiv_ui(y.get_mpz_t(),p);
        unsigned b = mpz_fdiv_ui(z.get_mpz_t(),p);
        vector<unsigned> xs(p,1),ys(p,1);
        for (unsigned i=0;i<p;++i) {
            for (unsigned j=0;j<m;++j) xs[i]=xs[i]*i%p;
            for (unsigned j=0;j<n;++j) ys[i]=ys[i]*i%p;
        }
        for (unsigned i=0;i<p;++i)
            for (unsigned j=0;j<p;++j)
                if (xs[i]*ys[j]%p==a) ok[(m*i+n*j+p-b)%p]=1;
    }

    // The low bit means the *largest* offset in the block.
    void prepare(U step) {
        mask.resize(p);
        for (unsigned i=0;i<p;++i)
            for (unsigned j=0;j<64;++j)
                if (ok[(i+p-j*step%p)%p]) mask[i] |= U(1)<<j;
    }
};

void scan(unsigned m, unsigned n, const mpz_class& y) {
    mpz_class target=y,z;
    for (unsigned i=0;i<m+n;++i) target *= m+n;
    if (mpz_root(z.get_mpz_t(),target.get_mpz_t(),m+n))
        throw logic_error("exact root");

    // Representatives in [0,b). Build by translations in a different order.
    vector<U> reps{0};
    U b=1,initial=0;
    for (unsigned p: {49,125,81,256,11,13}) {
        Local q(p,m,n,y,z);
        vector<U> next;
        next.reserve(reps.size()*count(q.ok.begin(),q.ok.end(),1));
        for (U shift=0;shift<b*p;shift+=b)
            for (U r:reps) if (q.ok[(r+shift)%p]) next.push_back(r+shift);
        reps.swap(next);
        b*=p;
        if (p==11)
            for (U r:reps) initial+=(H-r)/b+(r!=0);
    }
    if (b!=18162144000ULL || b>H) throw logic_error("period");

    vector<Local> batch,middle,last;
    for (unsigned p=17;p<=599;++p) {
        bool prime=true;
        for (unsigned i=2;i*i<=p;++i) if (p%i==0) prime=false;
        if (!prime) continue;
        auto& group = p<=97 ? batch : p<=157 ? middle : last;
        group.emplace_back(p,m,n,y,z);
    }
    for (auto& q:batch) q.prepare(b);
    U partial=0,passed=0,hits=0;
    for (U r:reps) {
        U len=(H-r)/b+(r!=0);
        U top=H-(H-r)%b;
        while (len) {
            U bits=len>=64 ? ~U(0) : (U(1)<<len)-1;
            for (auto& q:batch) {
                bits&=q.mask[top%q.p];
                if (!bits) break;
            }
            partial+=__builtin_popcountll(bits);
            for (;bits;bits&=bits-1) {
                U h=top-__builtin_ctzll(bits)*b;
                if (h<1 || h>H) throw logic_error("offset");
                if (!all_of(middle.begin(),middle.end(),
                            [&](const Local& q){return q.ok[h%q.p];})) continue;
                ++passed;
                if (all_of(last.begin(),last.end(),
                           [&](const Local& q){return q.ok[h%q.p];})) ++hits;
            }
            if (len<=64) break;
            top-=64*b;
            len-=64;
        }
    }
    cout << m << ',' << n << ',' << z << ',' << initial << ',' << partial << ','
         << passed << ',' << hits << endl;
    if (hits || !partial) throw logic_error("survivor or no controls");
}

int main() {
    auto y=residual();
    cout << "m,n,z,through11,through97,through157,through599" << endl;
    for (auto [m,n]: vector<pair<unsigned,unsigned>>{
            {2,3},{2,5},{2,7},{3,4},{3,5},{3,7},{4,5}})
        scan(m,n,y);
}
