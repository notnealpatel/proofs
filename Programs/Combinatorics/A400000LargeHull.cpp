// Exact generator for OEIS A399633 / the greedy city visibility sequence.
// Included by A400000LargeGenerate.cpp; its historical main is renamed and never called.
// The historical OEIS label below is attribution, not sequence-identity evidence.
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <memory>
#include <sstream>
#include <string>
#include <utility>
#include <vector>
using i64 = int64_t;
using i128 = __int128_t;

static std::string i128str(i128 z) {
    if (z == 0) return "0";
    bool neg = z < 0; if (neg) z = -z;
    std::string s; while (z) { s.push_back(char('0' + z % 10)); z /= 10; }
    if (neg) s.push_back('-');
    std::reverse(s.begin(), s.end()); return s;
}

struct Node {
    int l = 0, r = 0; // child node ids; both zero for a leaf
    int first = 0, last = 0;
    std::vector<int> hull; // upper hull indices; empty at a leaf
};
struct Visibility { i64 count = 0; std::vector<int> indices_desc; };

class ExactGenerator {
public:
    std::vector<i64> a{0}; // dummy at 0; actual indices begin at 1
    std::vector<Node> nodes{{}}; // node id 0 is null
    std::vector<int> roots;      // left-to-right dyadic partition
    i64 support_calls = 0, skipped_nodes = 0, visited_leaves = 0;

    static i128 cross(int p, int q, int r, const std::vector<i64>& a) {
        return i128(q-p)*(a[r]-a[p]) - i128(a[q]-a[p])*(r-p);
    }
    int new_leaf(int x) {
        Node z; z.first=z.last=x; nodes.push_back(std::move(z)); return int(nodes.size()-1);
    }
    std::vector<int> hull_points(int id) const {
        const Node &z=nodes[id];
        if (z.first==z.last) return {z.first};
        return z.hull;
    }
    int merge_nodes(int L, int R) {
        Node z; z.l=L; z.r=R; z.first=nodes[L].first; z.last=nodes[R].last;
        std::vector<int> cand=hull_points(L), rh=hull_points(R);
        cand.insert(cand.end(),rh.begin(),rh.end());
        z.hull.reserve(cand.size());
        for (int x:cand) {
            // Remove points on/below the chord. Collinear interior points are
            // unnecessary for support maxima, but query descent still reports
            // every collinear visible leaf because comparisons are weak (>=).
            while (z.hull.size()>=2 && cross(z.hull[z.hull.size()-2],z.hull.back(),x,a)>=0)
                z.hull.pop_back();
            z.hull.push_back(x);
        }
        nodes.push_back(std::move(z)); return int(nodes.size()-1);
    }
    void append(i64 y) {
        int x=int(a.size()); a.push_back(y);
        roots.push_back(new_leaf(x));
        while (roots.size()>=2) {
            int R=roots.back(), L=roots[roots.size()-2];
            int szL=nodes[L].last-nodes[L].first+1, szR=nodes[R].last-nodes[R].first+1;
            if (szL!=szR) break;
            roots.pop_back(); roots.pop_back(); roots.push_back(merge_nodes(L,R));
        }
    }
    i128 functional(int j, i64 A, i64 B) const { return i128(B)*j+i128(A)*a[j]; }
    i128 support(int id, i64 A, i64 B) {
        ++support_calls;
        const Node &z=nodes[id];
        if (z.first==z.last) return functional(z.first,A,B);
        const auto &h=z.hull;
        size_t lo=0, hi=h.size()-1;
        // Upper-hull edge slopes decrease: adjacent functional differences change sign at most once.
        while (lo<hi) {
            size_t m=lo+(hi-lo)/2;
            if (functional(h[m],A,B)<=functional(h[m+1],A,B)) lo=m+1;
            else hi=m;
        }
        return functional(h[lo],A,B);
    }
    bool may_contain_record(int id, int k, int n, i64 h) {
        i64 A=n-k;             // strictly positive
        i64 B=a[k]-h;          // either sign
        i128 rhs=i128(A)*h+i128(B)*n;
        bool yes=support(id,A,B)>=rhs; // equality retained: collinear ties are visible
        if (!yes) ++skipped_nodes;
        return yes;
    }
    void descend(int id, int n, i64 h, int &k, Visibility &out, bool save) {
        if (k && !may_contain_record(id,k,n,h)) return;
        Node const &z=nodes[id];
        if (z.first==z.last) {
            ++visited_leaves; ++out.count; k=z.first;
            if (save) out.indices_desc.push_back(k);
            return;
        }
        descend(z.r,n,h,k,out,save); // scan j=n-1,...,1
        descend(z.l,n,h,k,out,save);
    }
    Visibility visibility(int n, i64 h, bool save=false) {
        Visibility out; int k=0;
        for (auto it=roots.rbegin();it!=roots.rend();++it) descend(*it,n,h,k,out,save);
        return out;
    }
};

static std::vector<int> direct_visible(const std::vector<i64>& a, int n, i64 h) {
    std::vector<int> V;
    for (int j=1;j<n;++j) {
        bool ok=true;
        for (int k=j+1;k<n;++k) {
            // This is the original definition, not the slope-record query.
            if (i128(n-j)*a[k] > i128(n-k)*a[j]+i128(k-j)*h) {ok=false;break;}
        }
        if (ok) V.push_back(j);
    }
    return V;
}
static i64 direct_next(const std::vector<i64>& a, int n) {
    for (i64 h=0;h<=n-1;++h) if (i64(direct_visible(a,n,h).size())==h) return h;
    throw std::runtime_error("direct search bound failed");
}
static uint64_t hash_mix(uint64_t x, uint64_t y) {
    x ^= y + 0x9e3779b97f4a7c15ULL + (x<<6) + (x>>2); return x;
}
struct Rec {
    int n=0; i64 h=0; i128 sbefore=0, sat=0;
    int guaranteed=0, observed=0; bool capped=false;
    std::vector<std::pair<i64,i64>> excluded_intervals;
    std::vector<int> visible_desc;
};

int main(int argc,char**argv) {
    int N=argc>1?std::stoi(argv[1]):100000;
    std::string prefix=argc>2?argv[2]:"city_exact";
    if (N<1 || N>1000000000) {std::cerr<<"require 1 <= N <= 1e9\n"; return 2;}
    auto begin=std::chrono::steady_clock::now();
    ExactGenerator g;
    std::vector<Rec> recs; i64 record=-1; i128 S=0, maxD=std::numeric_limits<i64>::min();
    int maxDn=0, firstPos=0,lastPos=0; i128 sum_gt3=0; i64 count_gt3=0;
    uint64_t hash=1469598103934665603ULL; i64 query_count=0,max_iterations=0;
    std::vector<int> checkpoints;
    for (int q=1;q<=N;q*=10) {checkpoints.push_back(q); if(q>N/10)break;}
    for (int q=100000;q<=N;q+=100000) checkpoints.push_back(q);
    checkpoints.push_back(N); std::sort(checkpoints.begin(),checkpoints.end());
    checkpoints.erase(std::unique(checkpoints.begin(),checkpoints.end()),checkpoints.end());
    std::ostringstream cps;
    for (int n=1;n<=N;++n) {
        i64 chosen=0, iterations=0;
        std::vector<std::pair<i64,i64>> exclusion;
        if (n>1) {
            while (true) {
                Visibility z=g.visibility(n,chosen,false); ++query_count; ++iterations;
                if (z.count==chosen) break;
                if (z.count<chosen || z.count>n-1) {std::cerr<<"fixed-point invariant failure n="<<n<<" h="<<chosen<<" v="<<z.count<<"\n";return 3;}
                // Monotonicity proves every q in [chosen,z.count-1] has v(q)>q.
                exclusion.push_back({chosen,z.count-1}); chosen=z.count;
            }
        }
        max_iterations=std::max(max_iterations,iterations);
        if (n<=80) {
            i64 d=direct_next(g.a,n);
            if (d!=chosen) {std::cerr<<"direct next mismatch n="<<n<<" opt="<<chosen<<" direct="<<d<<"\n";return 4;}
            for (i64 h=0;h<=n-1;++h) {
                auto D=direct_visible(g.a,n,h); auto O=g.visibility(n,h,true).indices_desc;
                std::reverse(O.begin(),O.end());
                if (D!=O) {std::cerr<<"all-height mismatch n="<<n<<" h="<<h<<"\n";return 5;}
            }
        }
        if (chosen>record) {
            Visibility cert=g.visibility(n,chosen,true);
            if(cert.count!=chosen){std::cerr<<"record certificate count failure n="<<n<<"\n";return 6;}
            Rec rr; rr.n=n; rr.h=chosen; rr.sbefore=S; rr.sat=S+chosen;
            rr.excluded_intervals=exclusion; rr.visible_desc=std::move(cert.indices_desc);
            recs.push_back(std::move(rr)); record=chosen;
        }
        g.append(chosen); S+=chosen; hash=hash_mix(hash,uint64_t(chosen));
        if (chosen>3) {++count_gt3;sum_gt3+=chosen;}
        i128 D=S-i128(3)*n; if(D>maxD){maxD=D;maxDn=n;} if(D>0){if(!firstPos)firstPos=n;lastPos=n;}
        if (std::binary_search(checkpoints.begin(),checkpoints.end(),n))
            cps<<n<<" "<<i128str(S)<<" "<<std::setprecision(12)<<double((long double)S/n)
               <<" "<<record<<" "<<count_gt3<<" "<<i128str(sum_gt3)<<" "<<i128str(D)<<"\n";
    }
    // OEIS A399633 canonical entry/b-file retrieved 2026-10-26. Offset is 1.
    const i64 oeis[]={0,1,1,2,1,2,1,3,1,2,1,3,1,2,1,10,1,2,2,3,1,3,1,4,1,2,4,1,2,2,1,10,1,2,2,3,1,3,1,4,1,2,4,1,2,2,1,11,1,2,2,3,2,3,1,4,1,2,4,1,2,2,1,10,1,2,2,3,1,3,1,4,1,2,4,1,2,2,1,11,1,2,2,3};
    int olen=sizeof(oeis)/sizeof(*oeis), compared=std::min(N,olen); int firstbad=0;
    for(int i=1;i<=compared;++i)if(g.a[i]!=oeis[i-1]){firstbad=i;break;}
    for(auto &r:recs){
        while((r.guaranteed+1)*r.guaranteed<=r.h)++r.guaranteed;
        int i=1; while(r.n+i<=N && g.a[r.n+i]==g.a[i]+1)++i;
        r.observed=i-1; r.capped=(r.n+i>N);
    }
    std::ofstream cert(prefix+"_record_cert_N"+std::to_string(N)+".txt");
    cert<<"For each record: intervals [q,e] certify v(q)>q through monotonicity because the generator computed v(q)=e+1; visible indices are in descending scan order and include weak collinear ties.\n";
    for(auto const&r:recs){
        cert<<"record n="<<r.n<<" H="<<r.h<<" excluded_intervals";
        for(auto [q,e]:r.excluded_intervals)cert<<" ["<<q<<","<<e<<"]";
        cert<<" visible_desc";for(int j:r.visible_desc)cert<<" "<<j;cert<<"\n";
    }
    cert.close();
    auto sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-begin).count();
    std::ofstream out(prefix+"_N"+std::to_string(N)+".txt");
    out<<"algorithm dyadic-upper-hull exact weak-slope-record enumeration\n";
    out<<"N "<<N<<" elapsed_seconds "<<std::setprecision(9)<<sec<<"\n";
    out<<"crosscheck direct_original_jk all_n_1_80 all_h_0_to_n-1 PASS\n";
    out<<"oeis A399633 offset_1 compared_1_to_"<<compared<<" "<<(firstbad?"FAIL":"PASS")<<" first_bad "<<firstbad<<"\n";
    out<<"sum "<<i128str(S)<<" average "<<std::setprecision(15)<<double((long double)S/N)<<" hash "<<hash<<"\n";
    out<<"query_count "<<query_count<<" max_fixed_point_iterations "<<max_iterations<<" support_calls "<<g.support_calls<<" skipped_nodes "<<g.skipped_nodes<<" visited_leaves "<<g.visited_leaves<<"\n";
    out<<"terms_gt3 count "<<count_gt3<<" sum "<<i128str(sum_gt3)<<" fraction_of_sum "<<std::setprecision(12)<<double((long double)sum_gt3/(long double)S)<<"\n";
    out<<"D=S-3n max "<<i128str(maxD)<<" at "<<maxDn<<" first_positive "<<firstPos<<" last_positive "<<lastPos<<" (zero means none)\n";
    out<<"checkpoints: n S average max_height count_gt3 sum_gt3 D\n"<<cps.str();
    i128 record_excess=0, record_height_sum=0;
    out<<"records: n H S_before S_at avg_before avg_at guaranteed_reset observed_reset capped_by_N reset_block_sum reset_block_excess_over_3k cumulative_record_excess_Hminus1\n";
    for(auto &r:recs){
        i128 rb=0;for(int i=1;i<=r.guaranteed;++i)rb+=g.a[i]+1;
        record_height_sum+=r.h; if(r.h>0)record_excess+=r.h-1;
        out<<r.n<<" "<<r.h<<" "<<i128str(r.sbefore)<<" "<<i128str(r.sat)<<" ";
        if(r.n==1)out<<"NA ";else out<<std::setprecision(12)<<double((long double)r.sbefore/(r.n-1))<<" ";
        out<<std::setprecision(12)<<double((long double)r.sat/r.n)<<" "<<r.guaranteed<<" "<<r.observed<<" "<<r.capped<<" "<<i128str(rb)<<" "<<i128str(rb-i128(3)*r.guaranteed)<<" "<<i128str(record_excess)<<"\n";
    }
    out<<"record_spikes height_sum "<<i128str(record_height_sum)<<" cumulative_Hminus1 "<<i128str(record_excess)<<" fraction_of_total_sum "<<std::setprecision(12)<<double((long double)record_height_sum/(long double)S)<<"\n";
    out.close();
    std::ofstream pref(prefix+"_prefix_N"+std::to_string(N)+".tsv");
    int save=std::min(N,1000);for(int i=1;i<=save;++i)pref<<i<<"\t"<<g.a[i]<<"\n";
    std::cout<<"PASS N="<<N<<" seconds="<<std::setprecision(6)<<sec<<" sum="<<i128str(S)<<" avg="<<double((long double)S/N)<<" records="<<recs.size()<<" output="<<prefix+"_N"+std::to_string(N)+".txt"<<"\n";
    return 0;
}
