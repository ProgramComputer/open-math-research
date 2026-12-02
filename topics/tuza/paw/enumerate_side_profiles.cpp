#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
struct Result {long count=0; int n=0;string g;vector<pair<int,int>> contacts;};
array<int,64> side_profile(int n,const vector<int>&adj){
 vector<pair<int,int>> ee;for(int j=1;j<n+3;j++)for(int i=0;i<j;i++)if(adj[i]>>j&1)ee.push_back({i,j});
 const int full=(1<<(n+3))-1;vector<int> nu(1<<(n+3));
 for(int mask=1;mask<=full;mask++){
  int v=__builtin_ctz((unsigned)mask),rest=mask^(1<<v);nu[mask]=nu[rest];
  for(int t=adj[v]&rest;t;t&=t-1){int w=__builtin_ctz((unsigned)t);nu[mask]=max(nu[mask],1+nu[rest^(1<<w)]);}
 }
 array<int,64> p;p.fill(99);
 for(int q=0;q<(1<<n);q++)for(int covered=0;covered<8;covered++){
  int cover=q|(covered<<n),used=0,count=0;bool valid=true;
  for(auto [i,j]:ee)if(!(cover>>i&1)&&!(cover>>j&1)){
   int endpoints=(1<<i)|(1<<j);if(used&endpoints){valid=false;break;}used|=endpoints;count++;
  }
  if(!valid)continue;
  for(int spent=0;spent<8;spent++)if(!(spent&(used>>n))){
   int cost=__builtin_popcount((unsigned)q)-count-nu[full&~(used|(spent<<n))];
   p[8*spent+covered]=min(p[8*spent+covered],cost);
  }
 }
 return p;
}
int main(int argc,char**argv){
 if(argc!=2&&argc!=3)return 2;bool augment=argc==3;ifstream in(argv[1]);int n;string g;long accepted=0,seen=0;
 bool contact_mode=argc==3&&string(argv[2])=="contact";if(contact_mode)augment=false;
 map<array<int,128>,Result> profiles;
 while(in>>n>>g){
  vector<int> base(n);int k=0;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)if((g[1+k/6]-63)>>(5-k%6)&1){base[i]|=1<<j;base[j]|=1<<i;}
  vector<int> pendant{0};for(int i=0;i<n;i++)pendant.push_back(1<<i);
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)pendant.push_back((1<<i)|(1<<j));
  for(int a=-1;a<n;a++)for(int b=-1;b<n;b++)for(int d:pendant){
   seen++;vector<int> adj=base;adj.resize(n+3);vector<pair<int,int>> ct;
   if(a>=0)ct.push_back({a,n});if(b>=0)ct.push_back({b,n+1});
   for(int i=0;i<n;i++)if(d>>i&1)ct.push_back({i,n+2});
   for(auto [i,j]:ct){adj[i]|=1<<j;adj[j]|=1<<i;}
   bool ok=true;for(int i=0;i<n;i++)if(__builtin_popcount((unsigned)adj[i])>4)ok=false;
   if(!ok)continue;
   int reached=0;for(auto [i,j]:ct)reached|=1<<i;
   for(int i=0;i<n;i++){int more=reached;for(int j=0;j<n;j++)if(reached>>j&1)more|=base[j];reached=more;}
   if(reached!=(1<<n)-1)continue;
   accepted++;
   auto p=side_profile(n,adj);
   if(augment)for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++)
    if((base[a]>>b&1)&&(base[a]>>c&1)&&(base[b]>>c&1)){
     auto rest=adj;for(auto [i,j]:vector<pair<int,int>>{{a,b},{a,c},{b,c}}){rest[i]^=1<<j;rest[j]^=1<<i;}
     auto q=side_profile(n,rest);for(int i=0;i<64;i++)p[i]=min(p[i],1+q[i]);
    }
   array<int,128> key;key.fill(99);copy(p.begin(),p.end(),key.begin());
   if(contact_mode&&a>=0&&a==b){
    auto rest=adj;rest[a]^=(1<<n)|(1<<(n+1));rest[n]^=1<<a;rest[n+1]^=1<<a;
    auto q=side_profile(n,rest);copy(q.begin(),q.end(),key.begin()+64);
   }
   auto &r=profiles[key];r.count++;r.n=n;r.g=g;r.contacts=ct;
  }
 }
 cerr<<"raw "<<seen<<" accepted "<<accepted<<" profiles "<<profiles.size()<<"\n";
 cout<<"[\n";bool first=true;for(auto &[p,r]:profiles){if(!first)cout<<",\n";first=false;
  cout<<"{\"profile\":[";for(int i=0;i<64;i++){if(i)cout<<',';cout<<p[i];}
  cout<<']';if(contact_mode){cout<<",\"contact_profile\":[";for(int i=64;i<128;i++){if(i>64)cout<<',';cout<<p[i];}cout<<']';}
  cout<<",\"count\":"<<r.count<<",\"n\":"<<r.n<<",\"graph6\":\""<<r.g<<"\",\"contacts\":[";
  bool f=true;for(auto [a,b]:r.contacts){if(!f)cout<<',';f=false;cout<<'['<<a<<','<<b-r.n<<']';}
  cout<<"]}";
 }cout<<"\n]\n";
}
