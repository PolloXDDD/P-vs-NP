// Experimental mirror of PartialControl.search. This executable is not a
// Lean proof. It branches only at a queried unknown transition, and checks
// all known completed traces before branching. A cutoff is INCONCLUSIVE.
// Build: c++ -O3 tools/partial_control.cpp -o /tmp/partial-control
// Usage: /tmp/partial-control 1 30 < labels.txt
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
struct Sample { string word; int label, fuel; };
vector<Sample> samples;
vector<int> table;
uint64_t nodes=0, pruned=0;
int actions=0;
chrono::steady_clock::time_point deadline;
// -1 is an incorrect finished/expired trace, 0 is a correct trace,
// and a positive value is the unknown entry index plus one.
int inspect(const Sample &s) {
    int state=0, ip=0, wp=s.fuel;
    vector<unsigned char> work(2*s.fuel+1);
    for(int step=0;step<s.fuel;step++){
        int a=ip>=0 && ip<(int)s.word.size()?s.word[ip]-'0'+1:0;
        int k=9*state+3*a+work[wp], z=table[k];
        if(z<0) return k+1;
        if(z<2) return z==s.label?0:-1;
        z-=2;state=z/27;z%=27;work[wp]=z/9;z%=9;ip+=z/3-1;wp+=z%3-1;
    }
    return -1;
}
// 0: exhaustive failure, 1: witness, -1: interrupted.
int search(){
    ++nodes;
    if((nodes&4095)==0 && chrono::steady_clock::now()>=deadline) return -1;
    int k=-1;
    for(const auto &s:samples){
        int r=inspect(s);
        if(r<0){++pruned;return 0;}
        if(r>0 && k<0) k=r-1;
    }
    if(k<0)return 1;
    for(int a=0;a<actions;a++){
        table[k]=a;
        int r=search();
        if(r!=0)return r;
    }
    table[k]=-1;
    return 0;
}
int main(int argc,char**argv){
    if(argc<3){cerr<<"expected states seconds\n";return 2;}
    int q=stoi(argv[1]), seconds=stoi(argv[2]);
    if(q<1 || q>1000 || seconds<1)return 2;
    table.assign(9*q,-1);actions=2+27*q;
    Sample s;
    while(cin>>s.word>>s.label>>s.fuel){
        if(s.word.find_first_not_of("01")!=string::npos ||
            (s.label!=0&&s.label!=1) || s.fuel<0 || s.fuel>1000000)return 2;
        samples.push_back(s);
    }
    if(samples.empty())return 2;
    stable_sort(samples.begin(),samples.end(),[](const Sample&a,const Sample&b){
        if(a.label!=b.label)return a.label>b.label;
        return a.fuel<b.fuel;
    });
    deadline=chrono::steady_clock::now()+chrono::seconds(seconds);
    int r=search();
    cout<<"nodes="<<nodes<<" pruned="<<pruned<<" result="<<(r==1?"SAT":r==0?"UNSAT":"INCONCLUSIVE")<<"\n";
    if(r==1){for(auto a:table)cout<<max(0,a)<<" ";cout<<"\n";}
    return 0;
}
