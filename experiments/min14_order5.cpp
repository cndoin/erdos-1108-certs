// Y = x^2 w^5 at d=143. Repeat the fifth-power sweep with the CRT sides exchanged.
#define DOUBLE143_CONTROL
#include "min14_double143.cpp"

int main(){
    using namespace double143;
    std::cout<<"swap,wrap,left_classes,right_classes,pairs,after_five,through599,first_survivor,divisors"<<std::endl;
    for(int swap=0;swap<=1;swap++){
        Split split=s5;
        if(swap){
            std::swap(split.left,split.right);
            std::swap(split.na,split.nb);
        }
#ifdef FIFTH_CONTINUE
        const Job job{5,2,220,split};
#else
        const Job job{5,2,100,split};
#endif
        Rules r(job);
        auto a=r.build(split.left,r.c,r.t,split.na);
        auto b=r.build(split.right,r.t,r.c,split.nb);
        for(int wrap=0;wrap<=1;wrap++){
            W shift=wrap*r.period;
            Batch batch(r,b,shift);
#ifdef FIFTH_CONTINUE
            // Shift the interval endpoints only. Batch still tests the original x.
            sweep(a,b,r.t,r.c,shift+100*unit,120*unit,[&](W x,U i,U j){batch.append(x,i,j);});
#else
            sweep(a,b,r.t,r.c,shift,r.limit,[&](W x,U i,U j){batch.append(x,i,j);});
#endif
            batch.flush();
            std::cout<<swap<<','<<wrap<<','<<a.size()<<','<<b.size()<<','<<batch.pairs<<','
                     <<batch.passed<<','<<batch.hits<<','<<batch.example()<<','<<batch.divisors<<std::endl;
            check(!batch.divisors);
        }
    }
}
