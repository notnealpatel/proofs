#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <filesystem>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <queue>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

using namespace std;
using i64 = long long;

// Input and output directory are explicit CLI parameters.

struct TrackedModification {
    int u, ei, old_cap, v, ri, old_rev_cap;
};
struct Tracker {
    vector<TrackedModification> modifications;
    vector<i64> delta;
    vector<int> touched;
    explicit Tracker(size_t m = 0) : delta(m, 0) {}
    void add_delta(int signed_id, int x) {
        int id = abs(signed_id) - 1;
        if (delta[id] == 0) touched.push_back(id);
        delta[id] += (signed_id > 0 ? x : -x);
    }
};

struct Dinic {
    struct Edge { int to, rev, cap, signed_id; };
    int n;
    vector<vector<Edge>> g;
    vector<int> level, it;
    explicit Dinic(int n_ = 0) : n(n_), g(n_), level(n_), it(n_) {}
    int add_edge(int u, int v, int cap, int signed_id) {
        int pos = (int)g[u].size();
        Edge a{v, (int)g[v].size(), cap, signed_id};
        Edge b{u, pos, 0, -signed_id};
        g[u].push_back(a); g[v].push_back(b);
        return pos;
    }
    bool bfs(int s, int t) {
        fill(level.begin(), level.end(), -1);
        queue<int> q; q.push(s); level[s] = 0;
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (const auto &e : g[u]) if (e.cap > 0 && level[e.to] < 0) {
                level[e.to] = level[u] + 1;
                q.push(e.to);
            }
        }
        return level[t] >= 0;
    }
    int dfs(int u, int t, int f, Tracker *track) {
        if (u == t) return f;
        for (int &i = it[u]; i < (int)g[u].size(); ++i) {
            Edge &e = g[u][i];
            if (e.cap <= 0 || level[e.to] != level[u] + 1) continue;
            int z = dfs(e.to, t, min(f, e.cap), track);
            if (!z) continue;
            Edge &r = g[e.to][e.rev];
            if (track) {
                track->modifications.push_back({u, i, e.cap, e.to, e.rev, r.cap});
                track->add_delta(e.signed_id, z);
            }
            e.cap -= z; r.cap += z;
            return z;
        }
        return 0;
    }
    i64 maxflow(int s, int t, i64 limit = numeric_limits<int>::max(), Tracker *track = nullptr) {
        i64 ans = 0;
        while (ans < limit && bfs(s, t)) {
            fill(it.begin(), it.end(), 0);
            while (ans < limit) {
                int room = (int)min<i64>(limit - ans, numeric_limits<int>::max());
                int z = dfs(s, t, room, track);
                if (!z) break;
                ans += z;
            }
        }
        return ans;
    }
    vector<char> reachable(int s) const {
        vector<char> seen(n, false); queue<int> q; seen[s] = true; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (const auto &e : g[u]) if (e.cap > 0 && !seen[e.to]) {
                seen[e.to] = true; q.push(e.to);
            }
        }
        return seen;
    }
    vector<char> can_reach(int t) const {
        // Reverse search in the full positive-capacity residual digraph.
        vector<char> seen(n, false); queue<int> q; seen[t] = true; q.push(t);
        while (!q.empty()) {
            int v = q.front(); q.pop();
            for (const auto &back : g[v]) {
                int u = back.to;
                const Edge &incoming = g[u][back.rev];
                if (incoming.cap > 0 && !seen[u]) { seen[u] = true; q.push(u); }
            }
        }
        return seen;
    }
    void rollback(Tracker &track) {
        for (auto itmod = track.modifications.rbegin(); itmod != track.modifications.rend(); ++itmod) {
            auto &m = *itmod;
            g[m.u][m.ei].cap = m.old_cap;
            g[m.v][m.ri].cap = m.old_rev_cap;
        }
        track.modifications.clear();
    }
};

enum class EdgeKind { Source, Eligibility, Sink };
struct Meta {
    EdgeKind kind;
    int spike = -1, resource = -1;
    int from = -1, pos = -1, capacity = 0;
};

struct DSU {
    vector<int> p, sz;
    explicit DSU(int n=0):p(n),sz(n,1){iota(p.begin(),p.end(),0);} 
    int find(int x){return p[x]==x?x:p[x]=find(p[x]);}
    void unite(int a,int b){a=find(a);b=find(b);if(a==b)return;if(sz[a]<sz[b])swap(a,b);p[b]=a;sz[a]+=sz[b];}
};

struct SegTree {
    int n;
    const i64 BIG = (i64)4e18;
    vector<i64> mn, lazy;
    vector<int> arg;
    explicit SegTree(const vector<i64>& a) {
        n=1; while(n<(int)a.size()) n<<=1;
        mn.assign(2*n,BIG); lazy.assign(2*n,0); arg.resize(2*n);
        for(int i=0;i<n;i++){arg[n+i]=i;if(i<(int)a.size())mn[n+i]=a[i];}
        for(int i=n-1;i;i--) pull(i);
    }
    void pull(int i){
        if(mn[2*i] <= mn[2*i+1]) {mn[i]=mn[2*i];arg[i]=arg[2*i];}
        else {mn[i]=mn[2*i+1];arg[i]=arg[2*i+1];}
    }
    void apply(int i,i64 x){mn[i]+=x;lazy[i]+=x;}
    void push(int i){if(lazy[i]){apply(2*i,lazy[i]);apply(2*i+1,lazy[i]);lazy[i]=0;}}
    void add_impl(int i,int L,int H,int l,int r,i64 x){
        if(l<=L&&H<=r){apply(i,x);return;} push(i);int M=(L+H)/2;
        if(l<=M) add_impl(2*i,L,M,l,r,x);
        if(r>M) add_impl(2*i+1,M+1,H,l,r,x);
        pull(i);
    }
    void add(int l,int r,i64 x){if(l<=r)add_impl(1,0,n-1,l,r,x);}
    pair<i64,int> query_impl(int i,int L,int H,int l,int r){
        if(l<=L&&H<=r) return {mn[i],arg[i]};
        push(i);int M=(L+H)/2;
        pair<i64,int> z={BIG,numeric_limits<int>::max()};
        if(l<=M)z=min(z,query_impl(2*i,L,M,l,r));
        if(r>M)z=min(z,query_impl(2*i+1,M+1,H,l,r));
        return z;
    }
    pair<i64,int> query(int l,int r){return query_impl(1,0,n-1,l,r);}
};

static void json_int_array(ostream &o, const vector<int>& x) {
    o << '[';
    for(size_t i=0;i<x.size();i++){if(i)o<<',';o<<x[i];}
    o << ']';
}
static void json_string_array(ostream &o, const set<string>& x) {
    o << '['; bool first=true;
    for(const auto &s:x){if(!first)o<<',';first=false;o<<'"'<<s<<'"';}
    o << ']';
}

struct IntervalBest { i64 slack=(i64)4e18; int l=-1,h=-1; };

int main(int argc, char **argv) try {
    ios::sync_with_stdio(false); cin.tie(nullptr);
    if(argc!=3)throw runtime_error("usage: cut INPUT_PREFIX EXISTING_OUTPUT_DIRECTORY");
    const string input = filesystem::canonical(argv[1]).string();
    const auto dir = filesystem::canonical(argv[2]);
    const auto FLOW_OUT=dir/"base.tsv", AUG_OUT=dir/"anchor8.tsv", AUG_INDEX_OUT=dir/"anchor8_index.tsv";
    const auto CUTS_OUT=dir/"cuts.jsonl", SEEDED_FLOW_OUT=dir/"seeded.tsv", SEEDED_FLOW_INDEX_OUT=dir/"seeded_index.tsv";
    const auto INTERVAL_OUT=dir/"intervals.tsv", SUMMARY_OUT=dir/"summary.json";
    auto wall0=chrono::steady_clock::now();
    ifstream in(input); if(!in) throw runtime_error("cannot open input");
    vector<int>A(1); vector<vector<int>>V(1); string line; int expected=1;
    while(getline(in,line)){
        if(line.empty()) throw runtime_error("empty input line");
        istringstream ss(line); int n,a; if(!(ss>>n>>a))throw runtime_error("bad row prefix");
        if(n!=expected)throw runtime_error("nonsequential row index");
        vector<int>w;int x;while(ss>>x)w.push_back(x);
        if((int)w.size()!=a)throw runtime_error("a_n != listed fan cardinality");
        vector<int> z=w;sort(z.begin(),z.end());if(unique(z.begin(),z.end())!=z.end())throw runtime_error("duplicate fan member");
        for(int j:w)if(j<1||j>=n)throw runtime_error("fan member outside historical domain");
        A.push_back(a);V.push_back(move(w));expected++;
    }
    const int N=(int)A.size()-1;
    if(N!=61898)throw runtime_error("unexpected horizon (required 61898)");
    vector<int>S,R,rid(N+1,-1),sid(N+1,-1);
    i64 D=0,C=0;
    for(int n=2;n<=N;n++)if(A[n]>3){sid[n]=S.size();S.push_back(n);D+=A[n]-3;}
    for(int j=2;j<=N;j++)if(A[j]<3){rid[j]=R.size();R.push_back(j);C+=3-A[j];}
    vector<vector<int>> E(S.size()); vector<vector<int>> resource_incidence(R.size());
    vector<int> stamp(R.size(),-1);
    i64 incidence_count=0;
    for(int si=0;si<(int)S.size();si++){
        int n=S[si]; vector<int> e;
        auto add_resource=[&](int j){
            if(j>=2&&j<=N&&rid[j]>=0&&stamp[rid[j]]!=si){stamp[rid[j]]=si;e.push_back(rid[j]);}
        };
        for(int k:V[n]){
            add_resource(k);
            for(int j:V[k])add_resource(j);
        }
        sort(e.begin(),e.end());
        E[si]=move(e); incidence_count+=E[si].size();
        for(int rr:E[si])resource_incidence[rr].push_back(si);
    }
    auto parsed=chrono::steady_clock::now();

    const int q=0, spike0=1, resource0=spike0+(int)S.size(), t=resource0+(int)R.size(), nodes=t+1;
    const int INF=(int)(D+C+1);
    Dinic base(nodes); vector<Meta> meta;
    auto tracked_edge=[&](int u,int v,int cap,EdgeKind kind,int si,int rr){
        int id=meta.size(); int pos=base.add_edge(u,v,cap,id+1);
        meta.push_back({kind,si,rr,u,pos,cap}); return id;
    };
    vector<int> source_eid(S.size()),sink_eid(R.size());
    for(int si=0;si<(int)S.size();si++)source_eid[si]=tracked_edge(q,spike0+si,A[S[si]]-3,EdgeKind::Source,si,-1);
    for(int si=0;si<(int)S.size();si++)for(int rr:E[si])tracked_edge(spike0+si,resource0+rr,INF,EdgeKind::Eligibility,si,rr);
    for(int rr=0;rr<(int)R.size();rr++)sink_eid[rr]=tracked_edge(resource0+rr,t,3-A[R[rr]],EdgeKind::Sink,-1,rr);
    i64 flow=base.maxflow(q,t,D);
    if(flow!=D)throw runtime_error("base flow did not saturate all demand");
    vector<int> base_flow(meta.size());
    for(int id=0;id<(int)meta.size();id++){
        const auto&m=meta[id];base_flow[id]=m.capacity-base.g[m.from][m.pos].cap;
    }
    for(int si=0;si<(int)S.size();si++)if(base_flow[source_eid[si]]!=A[S[si]]-3)throw runtime_error("source not saturated internally");
    auto flowed=chrono::steady_clock::now();

    ofstream fout(FLOW_OUT); if(!fout)throw runtime_error("cannot write base certificate");
    fout<<"spike\tresource\tamount\n";
    i64 base_nonzero=0;
    for(int id=0;id<(int)meta.size();id++)if(meta[id].kind==EdgeKind::Eligibility&&base_flow[id]>0){
        fout<<S[meta[id].spike]<<'\t'<<R[meta[id].resource]<<'\t'<<base_flow[id]<<'\n';base_nonzero++;
    }
    fout.close();

    // Exact global upper bound from the smallest directly evaluated singleton.
    int best_single_si=-1; i64 best_single_slack=(i64)4e18,best_single_cap=0;
    vector<i64> singleton_cap(S.size());
    for(int si=0;si<(int)S.size();si++){
        i64 cap=0;for(int rr:E[si])cap+=3-A[R[rr]];singleton_cap[si]=cap;
        i64 sl=cap-(A[S[si]]-3);
        int previous_best_n = best_single_si<0 ? numeric_limits<int>::max() : S[best_single_si];
        if(tuple<i64,int>(sl,S[si]) < tuple<i64,int>(best_single_slack,previous_best_n)){
            best_single_slack=sl;best_single_si=si;best_single_cap=cap;
        }
    }
    if(best_single_slack<=0||best_single_slack>numeric_limits<int>::max())throw runtime_error("unexpected singleton upper bound");
    const int K=(int)best_single_slack;

    // Reverse residual reachability is a separate exact zero-slack diagnostic.
    vector<char> reaches_t=base.can_reach(t); int spikes_reaching_t=0;
    for(int si=0;si<(int)S.size();si++)spikes_reaching_t+=reaches_t[spike0+si];

    // For every anchor, construct a direct allocation certificate with that anchor's demand raised by K.
    ofstream aug(AUG_OUT),aidx(AUG_INDEX_OUT);if(!aug||!aidx)throw runtime_error("cannot write augmented certificates");
    aug<<"anchor\tspike\tresource\tdelta\n";
    aidx<<"anchor\textra_demand\tnonzero_adjustments\tl1_adjustment\n";
    Tracker track(meta.size()); i64 aug_lines=0,aug_l1_total=0,max_aug_adjustments=0;
    for(int anchor=0;anchor<(int)S.size();anchor++){
        i64 got=base.maxflow(spike0+anchor,t,K,&track);
        if(got!=K){
            cerr<<"anchor failure n="<<S[anchor]<<" got="<<got<<" target="<<K<<"\n";
            throw runtime_error("anchor did not admit required augmented flow");
        }
        sort(track.touched.begin(),track.touched.end());
        track.touched.erase(unique(track.touched.begin(),track.touched.end()),track.touched.end());
        map<int,i64> row,col,sinkdelta; vector<int> nzelig; i64 l1=0;
        for(int id:track.touched){
            i64 dx=track.delta[id]; if(!dx)continue; const auto&m=meta[id];
            i64 combined=(i64)base_flow[id]+dx;
            if(combined<0||combined>m.capacity)throw runtime_error("augmented edge outside capacity");
            if(m.kind==EdgeKind::Source){if(dx)throw runtime_error("augmentation changed a source arc");}
            else if(m.kind==EdgeKind::Eligibility){row[m.spike]+=dx;col[m.resource]+=dx;nzelig.push_back(id);l1+=llabs(dx);}
            else sinkdelta[m.resource]+=dx;
        }
        if(row[anchor]!=K)throw runtime_error("wrong anchor row increment");
        for(auto [si,z]:row)if(si!=anchor&&z!=0)throw runtime_error("nonanchor row changed total");
        set<int> changed_resources;for(auto [rr,z]:col)changed_resources.insert(rr);for(auto [rr,z]:sinkdelta)changed_resources.insert(rr);
        for(int rr:changed_resources){
            if(col[rr]!=sinkdelta[rr])throw runtime_error("resource conservation failed");
            i64 combined=(i64)base_flow[sink_eid[rr]]+col[rr];
            if(combined<0||combined>3-A[R[rr]])throw runtime_error("augmented physical capacity failed");
        }
        sort(nzelig.begin(),nzelig.end());
        for(int id:nzelig){const auto&m=meta[id];i64 dx=track.delta[id];if(dx){aug<<S[anchor]<<'\t'<<S[m.spike]<<'\t'<<R[m.resource]<<'\t'<<dx<<'\n';aug_lines++;}}
        aidx<<S[anchor]<<'\t'<<K<<'\t'<<nzelig.size()<<'\t'<<l1<<'\n';
        max_aug_adjustments=max<i64>(max_aug_adjustments,nzelig.size());aug_l1_total+=l1;
        base.rollback(track);
        for(int id:track.touched){
            const auto&m=meta[id];if(m.capacity-base.g[m.from][m.pos].cap!=base_flow[id])throw runtime_error("rollback mismatch");
            track.delta[id]=0;
        }
        track.touched.clear();
    }
    aug.close();aidx.close();
    auto augmented=chrono::steady_clock::now();

    // Exact all-temporal-interval minimization. An interval contains every spike rank l,...,h.
    vector<i64> pref(S.size()+1,0);for(int i=0;i<(int)S.size();i++)pref[i+1]=pref[i]+A[S[i]]-3;
    vector<i64> initial(S.size());for(int h=0;h<(int)S.size();h++)initial[h]=-pref[h+1];
    SegTree seg(initial);vector<int> nextpos(R.size(),S.size());
    vector<int> min_lengths={1,2,3,4,8,16,32,64,128,256,512,1024};
    vector<IntervalBest> ibest(min_lengths.size());
    for(int l=(int)S.size()-1;l>=0;l--){
        for(int rr:E[l]){int old=nextpos[rr];if(old>l){seg.add(l,old-1,3-A[R[rr]]);nextpos[rr]=l;}}
        for(int z=0;z<(int)min_lengths.size();z++){
            int lo=l+min_lengths[z]-1;if(lo>=(int)S.size())continue;
            auto [v,h]=seg.query(lo,S.size()-1);i64 sl=pref[l]+v;
            auto cand=tuple<i64,int,int>(sl,S[l],S[h]);
            auto old=tuple<i64,int,int>(ibest[z].slack,ibest[z].l<0?numeric_limits<int>::max():S[ibest[z].l],ibest[z].h<0?numeric_limits<int>::max():S[ibest[z].h]);
            if(cand<old)ibest[z]={sl,l,h};
        }
    }
    auto evaluate=[&](const vector<int>& tv){
        vector<char> mark(R.size(),false);i64 dem=0,cap=0;vector<int>uv;
        for(int n:tv){int si=sid[n];if(si<0)throw runtime_error("cut member is not a spike");dem+=A[n]-3;for(int rr:E[si])if(!mark[rr]){mark[rr]=true;uv.push_back(R[rr]);cap+=3-A[R[rr]];}}
        sort(uv.begin(),uv.end());return tuple<i64,i64,vector<int>>(dem,cap,move(uv));
    };
    ofstream intout(INTERVAL_OUT);if(!intout)throw runtime_error("cannot write interval results");
    intout<<"minimum_spike_count\tslack\tstart_spike\tend_spike\tactual_spike_count\tdemand\tcapacity\tresource_count\n";
    for(int z=0;z<(int)min_lengths.size();z++){
        const auto&b=ibest[z];vector<int>tv(S.begin()+b.l,S.begin()+b.h+1);auto [dem,cap,uv]=evaluate(tv);
        if(cap-dem!=b.slack)throw runtime_error("temporal interval algorithm/direct check mismatch");
        intout<<min_lengths[z]<<'\t'<<b.slack<<'\t'<<S[b.l]<<'\t'<<S[b.h]<<'\t'<<(b.h-b.l+1)<<'\t'<<dem<<'\t'<<cap<<'\t'<<uv.size()<<'\n';
    }
    intout.close();

    // Global exact eligibility-overlap components.
    DSU dsu(S.size());
    for(const auto&inc:resource_incidence)for(int k=1;k<(int)inc.size();k++)dsu.unite(inc[0],inc[k]);
    map<int,int> component_sizes;for(int si=0;si<(int)S.size();si++)component_sizes[dsu.find(si)]++;

    // Deterministic discriminatory anchored seeds.
    map<int,set<string>> seed_categories;
    auto add_seed=[&](int n,const string&cat){if(n>=1&&n<=N&&sid[n]>=0)seed_categories[n].insert(cat);};
    vector<int> named={16,24,27,32,48,1246,1254,1258,1262,1266,1268,1270,1273,1278,1282,1284,1291,1472,1475,2721,3984,4045,7088,7279,12012,13118,18944,21003,22661,23317,24423,26089,27201,27701,29660,30910,35063,37122,38780,39436,39844,40542,42208,43820,45779,47029,51182,53241,54899,55555,56661,58327,59939,61898};
    for(int n:named)add_seed(n,"named_prior_or_bottleneck");
    int record=-1;for(int n=1;n<=N;n++){if(A[n]>record){record=A[n];if(sid[n]>=0)add_seed(n,"successive_height_record");}}
    vector<int> ord(S.size());iota(ord.begin(),ord.end(),0);
    // Demand descending, physical index ascending.
    sort(ord.begin(),ord.end(),[&](int x,int y){if(A[S[x]]!=A[S[y]])return A[S[x]]>A[S[y]];return S[x]<S[y];});
    for(int k=0;k<min(40,(int)ord.size());k++)add_seed(S[ord[k]],"top_40_demand");
    sort(ord.begin(),ord.end(),[&](int x,int y){
        i64 dx=A[S[x]]-3,dy=A[S[y]]-3;
        i64 lhs=singleton_cap[x]*dy,rhs=singleton_cap[y]*dx;
        if(lhs!=rhs) return lhs<rhs;
        return S[x]<S[y];
    });
    for(int k=0;k<min(40,(int)ord.size());k++)add_seed(S[ord[k]],"top_40_singleton_demand_capacity_ratio");
    sort(ord.begin(),ord.end(),[&](int x,int y){i64 sx=singleton_cap[x]-(A[S[x]]-3),sy=singleton_cap[y]-(A[S[y]]-3);if(sx!=sy)return sx<sy;return S[x]<S[y];});
    for(int k=0;k<min(40,(int)ord.size());k++)add_seed(S[ord[k]],"bottom_40_singleton_slack");

    ofstream cuts(CUTS_OUT);if(!cuts)throw runtime_error("cannot write cuts");
    ofstream seedflow(SEEDED_FLOW_OUT),seedindex(SEEDED_FLOW_INDEX_OUT);
    if(!seedflow||!seedindex)throw runtime_error("cannot write seeded flow certificates");
    seedflow<<"anchor\tspike\tresource\tdelta\n";
    seedindex<<"anchor\tadditional_flow\tnonzero_adjustments\tl1_adjustment\n";
    i64 seeded_flow_lines=0;
    auto emit_cut=[&](const string&id,const string&kind,const string&claim,const vector<int>&tv,const vector<int>&uv,i64 dem,i64 cap,int anchor,const set<string>&cats){
        cuts<<"{\"id\":\""<<id<<"\",\"kind\":\""<<kind<<"\",\"claim\":\""<<claim<<"\",\"anchor\":";
        if(anchor<0)cuts<<"null";else cuts<<anchor;
        cuts<<",\"categories\":";json_string_array(cuts,cats);cuts<<",\"demand\":"<<dem<<",\"capacity\":"<<cap<<",\"slack\":"<<(cap-dem)<<",\"spike_count\":"<<tv.size()<<",\"resource_count\":"<<uv.size()<<",\"spikes\":";json_int_array(cuts,tv);cuts<<",\"complete_resources\":";json_int_array(cuts,uv);cuts<<"}\n";
    };
    // Direct global upper witness.
    {
        vector<int>tv={S[best_single_si]};auto[dem,cap,uv]=evaluate(tv);set<string>cat={"global_exact_upper_witness"};
        emit_cut("global_singleton_witness","global_exact_witness","direct complete-union witness; all-anchor augmented certificates establish matching lower bound",tv,uv,dem,cap,-1,cat);
    }
    // Exact minima in the class of temporal spike intervals with listed minimum cardinalities.
    set<pair<int,int>> emitted_intervals;
    for(int z=0;z<(int)min_lengths.size();z++){
        auto b=ibest[z];if(!emitted_intervals.insert({b.l,b.h}).second)continue;
        vector<int>tv(S.begin()+b.l,S.begin()+b.h+1);auto[dem,cap,uv]=evaluate(tv);set<string>cat={"all_temporal_intervals_min_spike_count_ge_"+to_string(min_lengths[z])};
        emit_cut("temporal_ge_"+to_string(min_lengths[z]),"exact_temporal_interval_minimum","exact over every contiguous block in global spike order satisfying the stated cardinality lower bound",tv,uv,dem,cap,-1,cat);
    }
    auto emit_fixed=[&](const string&id,const vector<int>&raw,const string&label){
        vector<int>tv;for(int n:raw)if(n>=1&&n<=N&&sid[n]>=0)tv.push_back(n);sort(tv.begin(),tv.end());tv.erase(unique(tv.begin(),tv.end()),tv.end());
        auto[dem,cap,uv]=evaluate(tv);set<string>cat={label};emit_cut(id,"fixed_candidate","direct complete-union evaluation only; no minimization claim",tv,uv,dem,cap,-1,cat);
    };
    emit_fixed("prior_strict_window_nine",{1254,1258,1262,1268,1273,1278,1282,1284,1291},"prior_restricted_mechanism_witness_retested_under_complete_ADT2");
    auto interval_spikes=[&](int lo,int hi){vector<int>x;for(int n:S)if(lo<=n&&n<=hi)x.push_back(n);return x;};
    emit_fixed("closed_interval_1246_1291",interval_spikes(1246,1291),"prior_near_deficient_region");
    emit_fixed("closed_interval_3907_4045",interval_spikes(3907,4045),"prior_relay_restriction_region");
    emit_fixed("closed_interval_7088_7279",interval_spikes(7088,7279),"prior_spatial_window_region");
    emit_fixed("closed_interval_7011_7279",interval_spikes(7011,7279),"prior_spatial_window_extended_region");

    // Each seeded result is an exact anchored minimum: augment from anchor to sink to completion,
    // then take its full residual closure. This is not merely reachability in the base residual.
    i64 min_seeded=(i64)4e18,max_seeded_size=0;
    for(const auto &[n,cats]:seed_categories){
        int si=sid[n];Dinic z=base;Tracker seeded_track(meta.size());
        i64 val=z.maxflow(spike0+si,t,numeric_limits<int>::max(),&seeded_track);vector<char>reach=z.reachable(spike0+si);
        sort(seeded_track.touched.begin(),seeded_track.touched.end());
        seeded_track.touched.erase(unique(seeded_track.touched.begin(),seeded_track.touched.end()),seeded_track.touched.end());
        map<int,i64> row_delta,col_delta,sink_delta;vector<int> nonzero_eligibility;i64 seeded_l1=0;
        for(int id:seeded_track.touched){
            i64 dx=seeded_track.delta[id];if(!dx)continue;const auto&m=meta[id];i64 combined=(i64)base_flow[id]+dx;
            if(combined<0||combined>m.capacity)throw runtime_error("seeded augmentation edge outside capacity");
            if(m.kind==EdgeKind::Source){if(dx)throw runtime_error("seeded augmentation changed source arc");}
            else if(m.kind==EdgeKind::Eligibility){row_delta[m.spike]+=dx;col_delta[m.resource]+=dx;nonzero_eligibility.push_back(id);seeded_l1+=llabs(dx);}
            else sink_delta[m.resource]+=dx;
        }
        if(row_delta[si]!=val)throw runtime_error("wrong seeded anchor row increment");
        for(auto [x,dx]:row_delta)if(x!=si&&dx!=0)throw runtime_error("nonanchor seeded row changed total");
        set<int> seeded_changed_resources;for(auto [rr,dx]:col_delta)seeded_changed_resources.insert(rr);for(auto [rr,dx]:sink_delta)seeded_changed_resources.insert(rr);
        for(int rr:seeded_changed_resources){
            if(col_delta[rr]!=sink_delta[rr])throw runtime_error("seeded resource conservation failed");
            i64 combined=(i64)base_flow[sink_eid[rr]]+col_delta[rr];
            if(combined<0||combined>3-A[R[rr]])throw runtime_error("seeded physical capacity failed");
        }
        sort(nonzero_eligibility.begin(),nonzero_eligibility.end());
        for(int id:nonzero_eligibility){const auto&m=meta[id];i64 dx=seeded_track.delta[id];if(dx){seedflow<<n<<'\t'<<S[m.spike]<<'\t'<<R[m.resource]<<'\t'<<dx<<'\n';seeded_flow_lines++;}}
        seedindex<<n<<'\t'<<val<<'\t'<<nonzero_eligibility.size()<<'\t'<<seeded_l1<<'\n';
        vector<int>tv,uv;for(int x=0;x<(int)S.size();x++)if(reach[spike0+x])tv.push_back(S[x]);for(int rr=0;rr<(int)R.size();rr++)if(reach[resource0+rr])uv.push_back(R[rr]);
        auto[dem,cap,direct_u]=evaluate(tv);
        if(direct_u!=uv)throw runtime_error("anchored residual resource side is not complete union");
        if(cap-dem!=val)throw runtime_error("anchored cut primal/dual mismatch");
        if(!binary_search(tv.begin(),tv.end(),n))throw runtime_error("anchored cut omitted anchor");
        min_seeded=min<i64>(min_seeded,val);max_seeded_size=max<i64>(max_seeded_size,tv.size());
        emit_cut("anchored_"+to_string(n),"exact_anchored_minimum","exact minimum slack among all spike subsets containing this anchor",tv,uv,dem,cap,n,cats);
    }
    cuts.close();seedflow.close();seedindex.close();
    auto analyzed=chrono::steady_clock::now();

    auto secs=[](auto a,auto b){return chrono::duration<double>(b-a).count();};
    ofstream summary(SUMMARY_OUT);if(!summary)throw runtime_error("cannot write summary");
    summary<<setprecision(9);
    summary<<"{\n"
      <<"  \"schema_version\": 1,\n"
      <<"  \"input\": \""<<input<<"\",\n"
      <<"  \"horizon\": "<<N<<",\n"
      <<"  \"spikes\": "<<S.size()<<",\n"
      <<"  \"resources\": "<<R.size()<<",\n"
      <<"  \"eligibility_edges\": "<<incidence_count<<",\n"
      <<"  \"total_demand\": "<<D<<",\n"
      <<"  \"total_physical_capacity\": "<<C<<",\n"
      <<"  \"infinite_arc_capacity\": "<<INF<<",\n"
      <<"  \"base_max_flow\": "<<flow<<",\n"
      <<"  \"base_nonzero_allocation_edges\": "<<base_nonzero<<",\n"
      <<"  \"empty_set_slack\": 0,\n"
      <<"  \"global_nonempty_minimum_slack\": "<<K<<",\n"
      <<"  \"global_upper_witness_spike\": "<<S[best_single_si]<<",\n"
      <<"  \"global_upper_witness_demand\": "<<(A[S[best_single_si]]-3)<<",\n"
      <<"  \"global_upper_witness_capacity\": "<<best_single_cap<<",\n"
      <<"  \"global_lower_certificate_method\": \"one independently checkable feasible allocation with anchor demand raised by K for every spike anchor\",\n"
      <<"  \"anchor_certificates\": "<<S.size()<<",\n"
      <<"  \"anchor_adjustment_lines\": "<<aug_lines<<",\n"
      <<"  \"anchor_adjustment_l1_total\": "<<aug_l1_total<<",\n"
      <<"  \"maximum_anchor_adjustment_count\": "<<max_aug_adjustments<<",\n"
      <<"  \"spikes_reaching_sink_in_base_positive_residual\": "<<spikes_reaching_t<<",\n"
      <<"  \"zero_slack_nonempty_set_exists\": "<<(spikes_reaching_t==(int)S.size()?"false":"true")<<",\n"
      <<"  \"eligibility_overlap_components\": "<<component_sizes.size()<<",\n"
      <<"  \"largest_eligibility_overlap_component\": "<<max_element(component_sizes.begin(),component_sizes.end(),[](auto&a,auto&b){return a.second<b.second;})->second<<",\n"
      <<"  \"anchored_seed_count\": "<<seed_categories.size()<<",\n"
      <<"  \"seeded_primal_adjustment_lines\": "<<seeded_flow_lines<<",\n"
      <<"  \"minimum_over_seeded_anchored_cuts\": "<<min_seeded<<",\n"
      <<"  \"maximum_seeded_cut_spike_count\": "<<max_seeded_size<<",\n"
      <<"  \"temporal_interval_global_minimum\": {\"slack\": "<<ibest[0].slack<<", \"start\": "<<S[ibest[0].l]<<", \"end\": "<<S[ibest[0].h]<<", \"spike_count\": "<<(ibest[0].h-ibest[0].l+1)<<"},\n"
      <<"  \"temporal_interval_minimum_with_at_least_two_spikes\": {\"slack\": "<<ibest[1].slack<<", \"start\": "<<S[ibest[1].l]<<", \"end\": "<<S[ibest[1].h]<<", \"spike_count\": "<<(ibest[1].h-ibest[1].l+1)<<"},\n"
      <<"  \"timing_seconds\": {\"parse_and_eligibility\": "<<secs(wall0,parsed)<<", \"base_flow\": "<<secs(parsed,flowed)<<", \"all_anchor_certificates\": "<<secs(flowed,augmented)<<", \"analysis_and_seeded_cuts\": "<<secs(augmented,analyzed)<<", \"total\": "<<secs(wall0,analyzed)<<"}\n"
      <<"}\n";
    summary.close();
    cerr<<"OK N="<<N<<" spikes="<<S.size()<<" resources="<<R.size()<<" edges="<<incidence_count
        <<" D="<<D<<" C="<<C<<" flow="<<flow<<" global_nonempty_min_slack="<<K
        <<" anchor_certs="<<S.size()<<" seeded="<<seed_categories.size()<<" sec="<<secs(wall0,analyzed)<<"\n";
    return 0;
} catch(const exception &e) {
    cerr<<"ERROR: "<<e.what()<<"\n";return 2;
}
