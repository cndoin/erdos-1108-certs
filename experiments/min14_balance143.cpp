// Shift the original square-class sieve to one interval near Y^(1/6).
#define main pair_square18_main
#include "min14_pair_square18.cpp"
#undef main

static bool square_test(int p, U j) {
    U v = mpz_fdiv_ui(values[1].get_mpz_t(),p)*(j%p)%p;
    U ans=1;
    for(int n=(p-1)/2;n;n>>=1,v=v*v%p)if(n&1)ans=ans*v%p;
    return ans==1;
}

static void translate(const Z &shift) {
    check(shift>0 && shift%T==0);
    for(int p=41;p<=89;p++)if(prime(p)) {
        U h=mpz_fdiv_ui(shift.get_mpz_t(),p);
        std::rotate(bits[p],bits[p]+h,bits[p]+p);
        bool ok[90]{};
        for(int j=0;j<p;j++)ok[j]=square_test(p,j+h);
        for(int j=0;j<p;j++)for(int k=0;k<64*W;k++)
            check(((bits[p][j][k/64]>>(k%64))&1)==ok[(j+T*k)%p]);
    }
    unsigned idx=0;
    for(int p=97;p<=599;p++)if(prime(p)) {
        auto &f=extra[1].at(idx++);
        check(f.p==p);
        U h=mpz_fdiv_ui(shift.get_mpz_t(),p);
        std::rotate(f.good,f.good+h,f.good+p);
        for(int j=0;j<p;j++)check(f.good[j]==square_test(p,j+h));
    }
    check(idx==extra[1].size());
    // Both slots of the existing two-value driver now test the same Y.
    extra[0]=extra[1];
}

static std::vector<U> classes() {
    U step=8;
    std::vector<U> bases{3};
    for(int p=3;p<=29;p++)if(prime(p)) {
        std::vector<U> next;
        for(U v:bases)for(int j=0;j<p;j++)
            if(square_test(p,v+step*j))next.push_back(v+step*j);
        check(next.size()==bases.size()*((p-1)/2));
        bases.swap(next);
        step*=p;
    }
    check(step==S && bases.size()==1995840);
    for(int r=0;r<31*37;r++) {
        std::vector<U> want;
        for(U j=0;j<T;j+=S)
            if(square_test(31,r+j) && square_test(37,r+j))want.push_back(j);
        check(want==extensions[r]);
    }
    return bases;
}

int main() {
    prepare();
    Z root;
    check(!mpz_root(root.get_mpz_t(),values[1].get_mpz_t(),6));
    Z lo=root-LIMIT/2, hi=lo+LIMIT;
    U lower=mpz_fdiv_ui(lo.get_mpz_t(),T);
    Z shift=lo-lower;
    check(lower<T && shift+lower==lo && shift+lower+LIMIT==hi);
    translate(shift);
    const auto bases=classes();
    U common=0,hits=0,shared=0;
    #pragma omp parallel for reduction(+:common,hits,shared) schedule(static)
    for(int t=0;t<int(bases.size());t++) {
        U r=bases[t];
        for(U off:extensions[r%(31*37)])tail(r+off,lower,common,hits,shared);
    }
    check(hits%2==0 && common>=shared && shared>=hits/2);
    std::cout<<"lower_exclusive,upper_inclusive,classes,period,through89,through139,through599\n"
             <<lo<<','<<hi<<','<<bases.size()*270<<','<<T<<','<<common<<','
             <<shared<<','<<hits/2<<std::endl;
    return hits?1:0;
}
