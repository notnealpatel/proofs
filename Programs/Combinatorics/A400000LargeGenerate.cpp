// Retained bounded extension wrapper. Transport adaptations are in A400000LargeEvidence.json.
// All heights/trials are <=N-1 by monotone fixed-point iteration.
// N<=1e6: cross products, support values and RHS have abs<2*N*N;
// original literal RHS <=2*N*N. Differences <=N fit int64; geometry __int128.
// nodes<=2*N; vector sizes fit int; total root queries <=N(N+1)/2;
// <=2*N visited nodes per query plus one save query/endpoint bounds ALL
// instrumentation counters < N*(N+1)*(N+2) < 1.000004e18 < INT64_MAX.
// Sum<=N*(N-1)/2. Monotonicity excludes every integer [h,F(h)-1].
#define main unused_supplied_city_main
#include "A400000LargeHull.cpp"
#undef main
int main(int argc,char **argv) {
 if(argc!=3 && argc!=4){std::cerr<<"usage N output.tsv [old61898.tsv]\n";return 2;}
 const int N=std::stoi(argv[1]); if(N<1||N>1000000||(argc==4&&N<61898)) return 2;
 const bool compare_old=argc==4;
 std::ofstream out(argv[2]);std::ifstream old; if(compare_old)old.open(argv[3]);
 if(!out||(compare_old&&!old))return 2;
 ExactGenerator g;i128 sum=0;int record=-1;long long queries=0;
 auto start=std::chrono::steady_clock::now();
 for(int n=1;n<=N;++n){
  i64 h=0;int iterations=0;
  while(true){
   auto q=g.visibility(n,h);++queries;++iterations;
   if(q.count==h)break;
   if(q.count<h||q.count>n-1||iterations>n)throw std::runtime_error("iteration invariant");
   h=q.count;
  }
  auto v=g.visibility(n,h,true).indices_desc;std::reverse(v.begin(),v.end());
  if((i64)v.size()!=h)throw std::runtime_error("selected equality");
  std::ostringstream row;row<<n<<' '<<h;for(int j:v)row<<' '<<j;
  if(compare_old&&n<=61898){std::string original;if(!std::getline(old,original)||original!=row.str())throw std::runtime_error("old row/fan byte mismatch n="+std::to_string(n));}
  out<<row.str()<<'\n';sum+=h;
  if(h>record){std::cout<<"RECORD "<<n<<" "<<h<<" sum "<<i128str(sum)<<std::endl;record=h;}
  g.append(h);
 }
 std::string extra;if(compare_old&&std::getline(old,extra))throw std::runtime_error("old extra row");
 out.close();if(!out)throw std::runtime_error("output write");
 std::cout<<"PASS N "<<N<<" sum "<<i128str(sum)<<" queries "<<queries<<" overlap_byte_identity_1_61898_including_all_fans "<<(compare_old?"PASS":"NOT_REQUESTED")<<" seconds "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";
}
