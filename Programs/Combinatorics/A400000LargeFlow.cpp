#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <queue>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using i64=int64_t;
struct Terrain {
 std::vector<int>a{0};std::vector<std::vector<int>>v{{}};std::vector<int>mark;
 explicit Terrain(const std::string &path,int limit=1000000){
  std::ifstream f(path);if(!f)throw std::runtime_error("terrain open");
  std::string s;int n,h,j;
  while(int(a.size())<=limit && std::getline(f,s)){
   std::istringstream in(s);if(!(in>>n>>h)||n!=int(a.size())||h<0||h>=n)throw std::runtime_error("terrain header");
   std::vector<int>w;while(in>>j){if(j<1||j>=n||(!w.empty()&&j<=w.back()))throw std::runtime_error("terrain fan");w.push_back(j);}
   if(int(w.size())!=h)throw std::runtime_error("terrain fan cardinality");a.push_back(h);v.push_back(std::move(w));
  }
  if(a.size()<2||a[1]!=0)throw std::runtime_error("terrain root");mark.resize(a.size());
 }
 std::vector<int> eligible(int n){
  std::vector<int>e;
  auto insert=[&](int j){if(j>=2&&a[j]<3&&mark[j]!=n){mark[j]=n;e.push_back(j);}};
  for(int k:v[n]){insert(k);for(int j:v[k])insert(j);}
  std::sort(e.begin(),e.end());return e;
 }
};
struct Dinic {
 struct Edge{int to,rev;i64 cap;};
 std::vector<std::vector<Edge>>g;std::vector<int>level,ptr;size_t arcs=0;long long bfs_rounds=0;
 explicit Dinic(int n):g(n),level(n),ptr(n){}
 void add(int x,int y,i64 c){if(++arcs>20000000)throw std::runtime_error("forward arc budget");int ix=int(g[x].size()),iy=int(g[y].size());g[x].push_back({y,iy,c});g[y].push_back({x,ix,0});}
 bool bfs(int s,int t){++bfs_rounds;std::fill(level.begin(),level.end(),-1);std::queue<int>q;level[s]=0;q.push(s);while(!q.empty()){int x=q.front();q.pop();for(auto e:g[x])if(e.cap>0&&level[e.to]<0){level[e.to]=level[x]+1;q.push(e.to);}}return level[t]>=0;}
 // Iterative path construction avoids stack depth dependence. Current arcs
 // are retained within each level graph; levels strictly increase on paths.
 i64 blocking(int s,int t){
  i64 total=0;std::fill(ptr.begin(),ptr.end(),0);std::vector<int>path{s};
  while(!path.empty()){
   int x=path.back();
   if(x==t){
    i64 push=std::numeric_limits<i64>::max();for(size_t z=0;z+1<path.size();++z)push=std::min(push,g[path[z]][ptr[path[z]]].cap);
    for(size_t z=0;z+1<path.size();++z){auto &e=g[path[z]][ptr[path[z]]];e.cap-=push;g[e.to][e.rev].cap+=push;}
    total+=push;path.resize(1);continue;
   }
   int &p=ptr[x];while(p<int(g[x].size())&&(g[x][p].cap<=0||level[g[x][p].to]!=level[x]+1))++p;
   if(p==int(g[x].size())){level[x]=-1;path.pop_back();}else path.push_back(g[x][p].to);
  }
  return total;
 }
 i64 augment(int s,int t){i64 total=0;while(bfs(s,t)){i64 d=blocking(s,t);if(d==0)throw std::runtime_error("nonempty level graph zero blocking flow");total+=d;}return total;}
 std::vector<int> reachable(int s){std::vector<int>seen(g.size());std::queue<int>q;seen[s]=1;q.push(s);while(!q.empty()){int x=q.front();q.pop();for(auto e:g[x])if(e.cap>0&&!seen[e.to]){seen[e.to]=1;q.push(e.to);}}return seen;}
};
int main(int argc,char**argv){try{
 if(argc<4)throw std::runtime_error("usage scout terrain output | solve terrain checkpoint_csv assignment report cut summary");
 std::string mode=argv[1];
 if(mode=="scout"){
  Terrain t(argv[2]);std::ofstream out(argv[3]);if(!out)throw std::runtime_error("scout output");
  out<<"n height demand eligible_capacity eligible_vertices prior_record_n prior_record_height total_demand total_capacity\n";
  int rn=1,rh=0;i64 D=0,C=0,edges=0;int spikes=0;
  for(int n=2;n<int(t.a.size());++n){int h=t.a[n];C+=std::max(0,3-h);D+=std::max(0,h-3);
   if(h>3){auto e=t.eligible(n);i64 cap=0;for(int j:e)cap+=3-t.a[j];edges+=e.size();++spikes;out<<n<<' '<<h<<' '<<h-3<<' '<<cap<<' '<<e.size()<<' '<<rn<<' '<<rh<<' '<<D<<' '<<C<<'\n';}
   if(h>rh){rn=n;rh=h;}
  }
  out.close();if(!out)throw std::runtime_error("scout write");std::cout<<"PASS scout N "<<t.a.size()-1<<" spikes "<<spikes<<" eligible_arcs "<<edges<<" demand "<<D<<" capacity "<<C<<'\n';return 0;
 }
 if(mode!="solve"||argc!=8)throw std::runtime_error("solve arguments");
 std::vector<int>cp;std::stringstream css(argv[3]);std::string item;while(std::getline(css,item,','))cp.push_back(std::stoi(item));
 if(cp.empty()||!std::is_sorted(cp.begin(),cp.end())||std::adjacent_find(cp.begin(),cp.end())!=cp.end()||cp.front()<2||cp.back()>1000000||cp.size()>16)throw std::runtime_error("checkpoint budget");
 int N=cp.back(),sink=2*N+1;Terrain t(argv[2],N);if(int(t.a.size())!=N+1)throw std::runtime_error("short terrain");
 Dinic f(sink+1);const i64 INF=i64(N)*N+1;std::ofstream report(argv[5]);if(!report)throw std::runtime_error("report");
 report<<"N spikes total_demand flow total_resource_capacity eligible_arcs bfs_rounds elapsed_seconds status\n";
 i64 D=0,C=0,F=0,elig=0;int spikes=0;size_t next=0;auto start=std::chrono::steady_clock::now();
 for(int n=2;n<=N;++n){
  int h=t.a[n];if(h<3){f.add(N+n,sink,3-h);C+=3-h;}
  if(h>3){++spikes;D+=h-3;f.add(0,n,h-3);auto e=t.eligible(n);elig+=e.size();for(int j:e)f.add(n,N+j,INF);}
  if(n!=cp[next])continue;
  F+=f.augment(0,sink);double sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
  report<<n<<' '<<spikes<<' '<<D<<' '<<F<<' '<<C<<' '<<elig<<' '<<f.bfs_rounds<<' '<<sec<<' '<<(F==D?"PASS":"FAIL")<<std::endl;
  std::cout<<"CHECKPOINT "<<n<<" D "<<D<<" F "<<F<<" C "<<C<<" seconds "<<sec<<std::endl;
  if(F!=D){
   auto r=f.reachable(0);std::ofstream cut(argv[6]);cut<<"N "<<n<<"\nspikes";for(int m=2;m<=n;++m)if(t.a[m]>3&&r[m])cut<<' '<<m;cut<<"\n";cut.close();if(!cut)throw std::runtime_error("cut write");
   std::cout<<"DEFICIENT stop; original cut at "<<argv[6]<<std::endl;return 10;
  }
  ++next;
 }
 // Positive net flow on demand->resource arcs; each capacity<=2 for n>=2.
 // Unit slot IDs assigned globally only at export, not copied by demand.
 std::vector<int>used(N+1);std::ofstream out(argv[4]);if(!out)throw std::runtime_error("assignment output");
 out<<"N "<<N<<"\n# spike resource slot relay(0=direct)\n";i64 units=0;long long direct=0,relayed=0;
 for(int n=2;n<=N;++n)if(t.a[n]>3){i64 paid=0;
  for(auto e:f.g[n])if(e.to>N&&e.to<=2*N){int j=e.to-N;i64 amount=f.g[e.to][e.rev].cap;if(amount==0)continue;int relay=0;
   if(!std::binary_search(t.v[n].begin(),t.v[n].end(),j)){relay=-1;for(int k:t.v[n])if(std::binary_search(t.v[k].begin(),t.v[k].end(),j)){relay=k;break;}if(relay<0)throw std::runtime_error("missing witness");}
   for(i64 u=0;u<amount;++u){int slot=used[j]++;if(slot>=3-t.a[j])throw std::runtime_error("capacity export");out<<n<<' '<<j<<' '<<slot<<' '<<relay<<'\n';++paid;++units;if(relay)++relayed;else ++direct;}
  }
  if(paid!=t.a[n]-3)throw std::runtime_error("unsaturated export");
 }
 out.close();if(!out)throw std::runtime_error("assignment write");
 std::ofstream meta(argv[7]);meta<<"N "<<N<<" demand "<<D<<" flow "<<F<<" units "<<units<<" capacity "<<C<<" direct "<<direct<<" relayed "<<relayed<<" forward_arcs "<<f.arcs<<"\n";
 if(units!=D||F!=D||!meta)throw std::runtime_error("summary invariant");
 std::cout<<"PASS assignment units "<<units<<" direct "<<direct<<" relayed "<<relayed<<"\n";
 return 0;
 }catch(const std::exception&e){std::cerr<<"ERROR "<<e.what()<<'\n';return 2;}}
