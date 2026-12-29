// Exhaustive distance distributions for the small variants (input: n, then one permutation per line).
#include <cstdio>
#include <string>
#include <vector>
#include <unordered_set>
#include <iostream>
using namespace std;
int main(){int n,m;cin>>n>>m;vector<vector<int>>g(m,vector<int>(n));for(auto&v:g)for(int&x:v)cin>>x;
 string id(n,0);for(int i=0;i<n;i++)id[i]=i;unordered_set<string>seen{id};vector<string>fr{id};int d=0;
 while(fr.size()){printf("%d:%zu ",d,fr.size());vector<string>nx;for(auto&s:fr)for(auto&v:g){string t(n,0);for(int i=0;i<n;i++)t[i]=v[(unsigned char)s[i]];if(seen.insert(t).second)nx.push_back(t);}fr.swap(nx);d++;}
 printf("\n  states=%zu diameter=%d\n",seen.size(),d-1);}
