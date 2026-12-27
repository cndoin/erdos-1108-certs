// Independent controls on the large square-class scan, without replaying
// its 538,876,800 individual bases.
#define main min14_original_main
#include "min14_pair_square18.cpp"
#undef main

int legendre(U a, int p) {
    U y=1;
    for(int i=0;i<(p-1)/2;i++) y=y*(a%p)%p;
    return int(y);
}

int main(){
    prepare();
    check(T==29682952539240ULL && W==528 && U(W)*64*T>LIMIT+T);
    // Check both endpoints, and every possible residue modulo T by
    // interval arithmetic. The first omitted offset exceeds the upper bound.
    for(U i=0;i<=23;++i){
        Wide low=Wide(i)*LIMIT, shift=low-low%T;
        const Z reference=Z(i)*LIMIT;
        check(Z(endpoint(i))==reference && Z(endpoint(i+1))==reference+LIMIT);
        check(U(low%T)==reference%T);
        check(shift%T==0 && shift<=low && shift+T>low);
        check(shift+64*U(W)*T>low+LIMIT);
        for(Wide z:{low+1,low+LIMIT}){
            Z ref=reference+U(z-low);
            for(int p=3;p<=599;p+=2)if(prime(p))check(U(z%p)==ref%p);
            U j=(z-shift)/T, r=(z-shift)%T;
            check(j<64*U(W) && r<T && z==shift+j*T+r);
        }
    }
    for(int p=3;p<=599;p+=2)if(prime(p)){
        if(p<=89){
            Filter ref(p,C);
            for(int i=0;i<p;i++)check(ref.good[i]==(legendre(i*C,p)==1));
        }
        if(p>=41 && p<=89){
            std::vector<bool> ok(p);
            for(int r=0;r<p;r++)ok[r]=legendre(r*C,p)==1;
            for(int r=0;r<p;r++){
                U residue=r;
                for(int j=0;j<64*W;j++){
                    check(((bits[p][r][j/64]>>(j%64))&1)==ok[residue]);
                    residue=(residue+T%p)%p;
                }
            }
        }
    }
    for(int r=0;r<31*37;r++){
        U last=0;
        bool first=true;
        for(auto delta:extensions[r]){
            check(delta<T && delta%S==0 && (first || delta>last));
            for(int p:{31,37})check(legendre(((r+delta)%p)*C,p)==1);
            last=delta;first=false;
        }
        check(extensions[r].size()==15*18);
    }
    for(int j=0;j<N;j++){
        size_t k=0;
        for(int p=91;p<=599;p+=2)if(prime(p)){
            const auto &f=extra[j].at(k++);
            check(f.p==p);
            U s=0;
            for(int n:{14,17,24,indices[j]}){
                U v=1;
                for(int b=1;b<=n;b++)v=v*b%p;
                s+=v;
            }
            // R*z and S*D*z have the same square character.
            for(int a=0;a<p;a++)check(f.good[a]==(legendre(s*(D%p)*a,p)==1));
        }
        check(k==extra[j].size());
    }
    std::cout<<"All masks, CRT lift sets and final filters passed.\n";
}
