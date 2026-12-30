// Heuristic two-state table search only. The candidate is independently
// verified using the actual Lean language and full resource clock.
// Build: c++ -O3 tools/two_state_hill.cpp -o /tmp/two-state-hill
// Usage: lake env lean --run tests/TrialLabels.lean 2 9 > labels.txt
//        /tmp/two-state-hill 9 120 < labels.txt
// Input labels are exported from Lean; the search itself is heuristic.
#include <array>
#include <vector>
#include <string>
#include <iostream>
#include <random>
#include <chrono>
#include <algorithm>
using namespace std;
struct Word { string w; int label, fuel; };
vector<Word> words;
int eval(const array<int,18>&t,const Word &x){
 int state=0,ip=0,wp=x.fuel; vector<int> work(2*x.fuel+1);
 for(int k=0;k<x.fuel;k++){
  int a=ip>=0&&ip<(int)x.w.size()? x.w[ip]-'0'+1:0;
  int z=t[state*9+a*3+work[wp]];
  if(z<2) return z;
  z-=2;state=z/27;z%=27;work[wp]=z/9;z%=9;ip+=z/3-1;wp+=z%3-1;
 }
 return -1;
}
// The exact transition order follows TrialNormal.instructions.
int score(const array<int,18>& t,int limit=2147483647){int s=0; for(auto &w:words){int e=eval(t,w); if(e!=w.label) s+=w.label?15:1; if(s>limit) return s;}return s;}
int main(int argc,char**argv){
 int horizon=argc>1?stoi(argv[1]):6; int seconds=argc>2?stoi(argv[2]):90;
 Word w;
 while(cin>>w.w>>w.label>>w.fuel) {
  if((int)w.w.size()<=horizon) words.push_back(w);
 }
 if(words.empty()){cerr<<"No labelled samples supplied\n";return 1;}
 stable_sort(words.begin(),words.end(),[](const Word&a,const Word&b){return a.label>b.label;});
 vector<array<int,18>> seeds={
 {0,22,42,19,35,18,53,28,19,1,14,47,28,16,21,28,0,7},
 {8,0,13,19,35,18,53,22,43,1,29,15,28,16,21,28,0,47},
 {0,40,49,19,35,18,53,43,15,1,38,14,28,16,21,28,0,20},
 {0,3,37,19,44,18,53,4,0,1,37,14,28,45,23,28,16,2},
 {53,9,50,19,54,18,53,5,0,46,0,41,28,6,1,44,3,8},
 {53,0,45,44,0,53,2,0,0,0,0,55,55,27,1,44,0,0},
 {35,22,52,53,5,34,24,0,22,1,48,0,42,52,26,0,0,19},
 {0,42,1,0,0,0,55,39,0,0,11,0,54,39,45,51,52,12},
 {51,55,51,1,53,40,45,30,20,23,55,48,28,18,0,55,21,55},
 {0,10,2,44,17,0,54,48,1,12,27,42,47,17,45,42,12,38}};
 mt19937 rng(argc>3?stoul(argv[3]):20261230); int best=2147483647;
 auto start=chrono::steady_clock::now();
 for(size_t iter=0;chrono::duration<double>(chrono::steady_clock::now()-start).count()<seconds;iter++){
  array<int,18> t;
  if(iter<seeds.size()||rng()%3) t=seeds[iter%seeds.size()]; else for(int&i:t)i=rng()%56;
  int sc=score(t);
  for(int i=0;i<500;i++){
   auto u=t; for(int k=0;k<1+(rng()%12==0?2:0);k++) u[rng()%18]=rng()%56;
   int su=score(u,sc+2);
   if(su<sc || (su==sc && rng()%2) || (su<=sc+2 && rng()%100==0)){t=u;sc=su;}
   if(sc<best){best=sc;cerr<<"best "<<sc<<" at "<<iter<<"\n";seeds.push_back(t);for(int z:t)cerr<<z<<" ";cerr<<"\n";if(best==0){for(int z:t)cout<<z<<" ";cout<<"\n";return 0;}}
  }
 }
 cout<<"no result, best "<<best<<"\n";
}
