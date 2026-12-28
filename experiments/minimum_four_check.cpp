// Full second check for 18 <= m <= 10^9. Segmented sieve, independent
// large-index cut and disjoint windows of consecutive prime endpoints.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using I = int64_t;
vector<int> ps;
constexpr int N=1000000000;
void verify(bool x) {
    if (!x) throw logic_error("minimum-four control failed");
}

void segmented() {
    const int size=1000000;
    ps.reserve(36000000);
    for (int j=2;j<size;++j) {
        bool prime=true;
        for (int p:ps) {
            if (p*p>j) break;
            if (j%p==0) {prime=false; break;}
        }
        if (prime) ps.push_back(j);
    }
    for (int lo=size;lo<650*size;lo+=size) {
        vector<char> composite(size);
        for (int p:ps) {
            if (I(p)*p>=lo+size) break;
            for (int k=(p-lo%p)%p;k<size;k+=p) composite[k]=1;
        }
        for (int k=0;k<size;++k) if (!composite[k]) ps.push_back(lo+k);
    }
}

// At most two more terms can be added. Try all completions in each
// next strip. Even a zero residue can admit extra terms.
void advance(vector<int> w, size_t i) {
    int m=w.front(),a=2*ps[i],q=ps.at(i+1);
    verify(q<=m); // Otherwise all primes have passed.
    vector<int> col;
    int f=1;
    I rem=0;
    for (int j=m;j<2*q;++j) {
        if (j>m) f=I(f)*j%q;
        if (j>=a) col.push_back(f);
        else if (find(w.begin(),w.end(),j)!=w.end()) rem+=f;
    }
    if (rem%q==0) advance(w,i+1);
    if (w.size()==4) return;
    for (int j=a;j<2*q;++j) {
        I t=rem+col[j-a];
        auto u=w;
        u.push_back(j);
        if (t%q==0) advance(u,i+1);
        if (w.size()==2)
            for (int k=j+1;k<2*q;++k)
                if ((t+col[k-a])%q==0) advance({m,w[1],j,k},i+1);
    }
}

struct Item {int x,y,next;};
I totals[5];
void first(size_t i,int a) {
    int p=ps[i], b=2*p;
    verify(a>p && b<21000000);
    // Normalize relative to (2p-1)! and use (-1)^t/t!.
    vector<int> coeff(b-a);
    I fac=1;
    for (int j=0;j<b-a;++j) {
        if (j) fac=fac*(p-j)%p;
        I r=1, x=fac;
        for (int e=p-2;e;e>>=1) {
            if (e&1) r=r*x%p;
            x=x*x%p;
        }
        verify(r*fac%p==1);
        coeff[b-1-j-a]=int(r);
    }
    static vector<int> bucket(11000000,-1);
    vector<Item> list;
    auto push=[&](int key,int x,int y) {
        list.push_back({x,y,bucket[key]});
        bucket[key]=int(list.size())-1;
    };
    // Index the final one or two terms and loop over the initial two.
    for (int j=b-1;j>a;--j) {
        int v=coeff[j-a];
        for (int m=a;m<j;++m) {
            int need=(2*p-v-coeff[m-a])%p;
            if (!need) {
                ++totals[2];
                advance({m,j},i);
            }
            for (int t=bucket[need];t!=-1;t=list[t].next) {
                auto h=list[t];
                if (h.x==h.y) {
                    ++totals[3];
                    advance({m,j,h.x},i);
                } else {
                    ++totals[4];
                    advance({m,j,h.x,h.y},i);
                }
            }
        }
        push(v,j,j);
        for (int k=j+1;k<b;++k) push((v+coeff[k-a])%p,j,k);
    }
    for (auto h:list) {
        int x=coeff[h.x-a],y=h.x==h.y?0:coeff[h.y-a];
        bucket[(x+y)%p]=-1;
    }
}

int main() {
    segmented();
    I next=18, tested=0;
    for (size_t i=1;next<=N;++i) {
        int start=2*ps[i-1],stop=2*ps[i];
        if (stop<=18) continue;
        verify(next==max(start,18));
        if (start<20000000) {
            first(i,next);
            tested+=stop-next;
        } else {
            // Here m/2 > 4^7. Use 8/7 in place of 6/5, and
            // a ceiling instead of the previous rounded-up budget.
            size_t t=i;
            for (int j=0;j<3;++j) {
                I h=2*I(ps.at(t))-1-start;
                t+=(8*h+6)/7+1;
            }
            verify(ps.at(t)<=start);
        }
        next=stop;
    }
    cout<<tested<<','<<totals[2]<<','<<totals[3]<<','<<totals[4]<<'\n';
}
