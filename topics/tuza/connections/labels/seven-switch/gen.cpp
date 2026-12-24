// Enumerate vertex incidences of labeled linear triples, ignoring isolated vertices.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
#include <unordered_set>
#include <string>
using namespace std;
using Set=unsigned long long;
int r,n,B,deg[8],v[8][3],att[25][25];
struct Block { int mask; Set pairs; };
vector<Block> candidates;
long long countAll, dense, trades, bad, choices;
vector<int> t;
Set hit[24];
int bit(int mask){return __builtin_ctz(mask);}
bool trade(int E,bool changed){
 if(!E) return changed;
 int edge=bit(E);
 for(Set w=hit[edge]; w; w&=w-1){
  int z=t[__builtin_ctzll(w)];
  if((z&E)==z && trade(E^z,true))return true;
 }
 int base=7<<(edge-edge%3);
 return (E&base)==base && trade(E^base,changed);
}
bool small(Set W,int budget){
 if(__builtin_popcountll(W)<=budget)return true;
 if(!budget)return false;
 for(int z=t[__builtin_ctzll(W)];z;z&=z-1)
  if(small(W&~hit[bit(z)],budget-1))return true;
 return false;
}
int pres[8];
bool choose(int i,Set w){
 if(small(w,B))return false;
 if(i==r){
  if(!bad){
   for(int j=0;j<r;j++){
    cerr<<"(";
    for(int l=0;l<3;l++)cerr<<v[j][l]<<(l==pres[j]?"* ":" ");
    cerr<<")";
   }
   cerr<<"  demands";
   for(;w;w&=w-1)cerr<<" "<<t[__builtin_ctzll(w)];
   cerr<<endl;
  }
  choices++;
  return true;
 }
 for(int j=0;j<3;j++){
  pres[i]=j;
  if(choose(i+1,w&~hit[3*i+j]))return true;
 }
 return false;
}
unordered_set<string> covered;
void save(){
 int a[7]={0,1,2,3,4,5,6};
 bool first=true;
 do {
  int N=0;
  for(int i=0;i<r;i++)for(int x:v[i])N=max(N,x+1);
  string T(N,0);
  for(int i=0;i<r;i++)for(int x:v[i])T[x]|=1<<a[i];
  sort(T.begin(),T.end());
  if(first){
   if(covered.count(T))return;
   for(int i=0;i<N;i++)cout<<(i?" ":"")<<int(T[i]);
   cout<<"\n";
   first=false;
  }
  covered.insert(T);
 }while(next_permutation(a,a+r));
}
void test(){
 countAll++;
 int m=n;
 for(int i=0;i<r;i++)
  for(int a=deg[i];a<3;a++)v[i][a]=m++;
 for(int j=0;j<n;j++)fill(att[j],att[j]+n,0);
 for(int i=0;i<r;i++)for(int a=0;a<3;a++){
  int x=v[i][(a+1)%3], y=v[i][(a+2)%3];
  if(x<n && y<n)att[x][y]=att[y][x]=1<<(3*i+a);
 }
 t.clear();
 fill(hit,hit+3*r,0);
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(att[i][j])
  for(int h=j+1;h<n;h++)if(att[j][h]&&att[i][h]){
   int z=att[i][j]|att[j][h]|att[i][h];
   if(z==(7<<(3*(bit(z)/3))))continue;
   assert(t.size()<63);
   for(int u=z;u;u&=u-1)hit[bit(u)]|=Set(1)<<t.size();
   t.push_back(z);
  }
 Set W=(Set(1)<<t.size())-1;
 if(small(W,B))return;
 dense++;
 if(trade((1<<(3*r))-1,false)){trades++;return;}
 if(choose(0,W)){save();bad++;}
}
void extend(unsigned start,Set pairs,int full){
 test();
 for(unsigned j=start;j<candidates.size();j++){
  auto [S,P]=candidates[j];
  if((P&pairs)||(S&full))continue;
  int nf=full;
  for(int m=S;m;m&=m-1){
   int i=bit(m);v[i][deg[i]++]=n;
   if(deg[i]==3)nf|=1<<i;
  }
  n++;
  extend(j+1,pairs|P,nf);
  n--;
  for(int m=S;m;m&=m-1)deg[bit(m)]--;
 }
}
int main(){
 for(r=7;r<=7;r++){
  B=r/2;
  countAll=dense=trades=bad=choices=0;
  candidates.clear();
  for(int k=r;k>=2;k--)for(int m=1;m<(1<<r);m++)if(__builtin_popcount(m)==k){
   Set q=0;
   for(int i=0;i<r;i++)for(int j=0;j<i;j++)
    if((m>>i&1)&&(m>>j&1))q|=Set(1)<<(i*r+j);
   candidates.push_back({m,q});
  }
  extend(0,0,0);
  assert(bad==(long long)covered.size());cerr<<r<<" systems "<<countAll<<" before choice "<<dense<<" trades therein "<<trades<<" residual exceptions "<<bad<<endl;
 }
}
