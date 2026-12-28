// Independent character, mask, row and endpoint checks for the d=143 scan.
#define main unused_scan
#include "min14_cube127.cpp"
#undef main

int main(){
    prepare();
    tables();
    // Recompute Y mod m from 143! / D by cancelling D incrementally.
    for(const auto& r:rules){
        int m=r.p;
        U d=959920164403200UL,t=1;
        for(U i=1;i<=143;i++){
            U g=std::gcd(d,i);
            d/=g;
            t=t*(i/g)%m;
        }
        check(d==1);
        int y=(646354171+t)%m;
        for(int i=0;i<m;i++){
            int a=i*y%m,b=1;
            for(int j=0;j<(m==9?2:(m-1)/3);j++) b=b*a%m;
            check(r.good[i]==(b==1));
        }
    }
    for(int j=0;j<filters;j++){
        auto& r=rules.at(start+j);
        for(int a=0;a<r.p;a++)for(int k=0;k<words*64;k++){
            int bit=(mask[j][a][k/64]>>(k%64))&1;
            check(bit==r.good[(a+W(T)*k)%r.p]);
        }
    }
    // Compare entire vectorized rows to scalar checks, including partial rows.
    for(U n=1;n<=4096;n++){
        U a=W(n)*T/4097;
        Stats s;
        scan(a,s);
        U count=0,hits=0;
        for(W z=a;z<=limit;z+=T){
            for(unsigned j=start;j<rules.size();j++){
                const auto& r=rules[j];
                if(!r.good[z%r.p])break;
                count+=(j+1==start+filters);
                hits+=(j+1==rules.size());
            }
        }
        check(s.count==count && s.hits==hits);
    }
    // Synthetic all-pass rows force hits at the endpoint and in padding.
    for(auto& filter:mask) for(auto& r:filter)std::fill_n(r,words,~U(0));
    for(auto& r:rules)std::fill(r.good.begin(),r.good.end(),1);
    U edge=limit%T;
    check(1<edge && edge<T-1);
    for(U a:{1UL,edge-1,edge,edge+1,T-1}){
        Stats s;
        scan(a,s);
        check(s.hits==s.count && s.count==limit/T+(a<=edge));
    }
    std::cout<<"Characters, masks, 4096 scalar rows and injected hits passed\n";
}
