// At most four selected terms in [m,2m), m from 11 through 10^9.
// Build prime intervals, bound the number of prefix prime divisors,
// then meet in the middle at the first prime of every unresolved block.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using I = int64_t;
constexpr int N=1000000000, END=650000000;
using Word = vector<int>;
vector<int> primes;
vector<Word> leaves;
struct Counts {
    I blocks=0,covered=0,direct=0,last=0,pairs=0,triples=0,quads=0,passed=0;
} bands[10];

void check(bool ok) {
    if (!ok) throw logic_error("coverage");
}

void sieve() {
    vector<bool> composite(END/2);
    primes.reserve(35000000);
    primes.push_back(2);
    for (int i=3;i<END;i+=2) if (!composite[i/2]) {
        primes.push_back(i);
        if (I(i)*i<END)
            for (int j=i*i;j<END;j+=2*i) composite[j/2]=true;
    }
}

// m lies in [2*p[i], 2*p[i+1]). Three updates give an upper
// bound for the index of the first prime not covered by four prefixes.
bool closed(size_t i) {
    const int a=2*primes[i];
    if (a<2048) return false;
    size_t k=i+1;
    for (int j=2;j<=4;++j) {
        I h=2*I(primes.at(k))-1-a;
        check(h>0);
        k+=6*h/5+1;
    }
    return primes.at(k)<=a;
}

// All indices < low have been decided. A nonzero prefix forces
// the next selected term to occur strictly before twice that prime.
void visit(const Word& w, int low, size_t first, Counts& c) {
    int m=w.front();
    for (size_t j=first;primes.at(j)<=m;++j) {
        int q=primes[j];
        I f=1, sum=1;
        for (size_t k=1;k<w.size();++k) {
            for (int n=w[k-1]+1;n<=w[k];++n) f=f*n%q;
            sum+=f;
        }
        if (sum%q) {
            if (w.size()<4)
                for (int n=low;n<2*q;++n) {
                    Word v=w;
                    v.push_back(n);
                    visit(v,n+1,first,c);
                }
            return;
        }
    }
    leaves.push_back(w);
    ++c.passed;
}

struct Entry {int a,b,prev;};
void direct(size_t i,int start,Counts& c) {
    int p=primes[i+1],stop=2*p;
    check(p<start && stop<=N && p<10000000);
    c.direct+=stop-start;
    c.last=stop-1;
    vector<int> v(stop-start,1);
    for (int a=start+1;a<stop;++a) v[a-start]=I(v[a-1-start])*a%p;
    static vector<int> head(10000000,-1);
    vector<Entry> list;
    vector<int> used;
    auto add=[&](int key,int a,int b) {
        used.push_back(key);
        list.push_back({a,b,head[key]});
        head[key]=int(list.size())-1;
    };
    for (int k=start;k<stop;++k) {
        int u=v[k-start];
        check(u!=0);
        for (int l=k+1;l<stop;++l) {
            int key=(2*p-u-v[l-start])%p;
            if (key==0) {
                ++c.pairs;
                visit({k,l},stop,i+2,c);
            }
            for (int pos=head[key];pos!=-1;pos=list[pos].prev) {
                auto e=list[pos];
                if (e.b==0) {
                    ++c.triples;
                    visit({e.a,k,l},stop,i+2,c);
                } else {
                    ++c.quads;
                    visit({e.a,e.b,k,l},stop,i+2,c);
                }
            }
        }
        add(u,k,0);
        for (int a=start;a<k;++a) add((v[a-start]+u)%p,a,k);
    }
    for (int key:used) head[key]=-1;
}

int main() {
    sieve();
    int next=11;
    for (size_t i=0;next<=N;++i) {
        int a=2*primes.at(i),b=2*primes.at(i+1);
        if (b<=11) continue;
        check(next==max(11,a));
        auto& c=bands[(next-1)/100000000];
        ++c.blocks;
        c.covered+=min(b,N+1)-next;
        if (!closed(i)) direct(i,next,c);
        next=b;
    }
    cout<<"band,blocks,minima,direct,last_direct,pairs,triples,quads,passed\n";
    for (int i=0;i<10;++i) {
        auto c=bands[i];
        cout<<i<<','<<c.blocks<<','<<c.covered<<','<<c.direct<<','<<c.last<<','
            <<c.pairs<<','<<c.triples<<','<<c.quads<<','<<c.passed<<'\n';
    }
    sort(leaves.begin(),leaves.end());
    for (auto w:leaves) {
        for (int a:w) cerr<<a<<' ';
        cerr<<'\n';
    }
}
