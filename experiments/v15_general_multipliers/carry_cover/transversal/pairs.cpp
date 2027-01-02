// Reconstruct the list of admissible leading A pairs independently of the search shards.
#include "orient.hpp"
int main(){
    prepare(1);
    Orientation ord;
    vector<int> leaders;
    for (int i:lead) if(i<mixed){
        int k=ord.rank(V[i],rows[0]);
        assert(k>=0 && k<mixed && repr[k]==k);
        assert(ord.rank(V[k],rows[0])==i);
        if(k>=i)leaders.push_back(i);
    }
    assert(leaders.size()==277);
    for (int i:leaders) cout<<i<<" "<<ord.rank(V[i],rows[0])<<endl;
}
