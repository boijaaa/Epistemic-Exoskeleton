// C++17. Exhaustive search for b=2, m=3. All bit strings are LSB first.
// This independent check is optional. It is not an input to the Lean build.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Table = std::array<int,6>;
struct Alternative {
    Table next;
    std::int64_t rejects;
};
const Table truth{0,1,0,2,1,2};

// Given transitions, each output bit can be chosen independently by
// majority vote. The minimum total cost is the sum of six minority counts.
class Search {
    std::vector<Alternative> rivals;
    Table visits{};
    int w[30]{}, answer[30]{};
    int n=0, r=0;
    std::int64_t eligible=0, winners=0;

    bool passes() {
        for (auto &alt : rivals) {
            int count[6][2]{}, state=0, cost=0;
            for(int i=0; i<n; ++i) {
                int row=2*state+w[i], y=answer[i];
                if (++count[row][y] <= count[row][1-y]) ++cost;
                if (cost >= r) break; // The cost is nondecreasing.
                state=alt.next[row];
            }
            if (cost < r) {
                ++alt.rejects;
                return false;
            }
        }
        return true;
    }

    void visit(int i, int carry, int deficit) {
        if (n-i < deficit) return;
        if (i==n) {
            ++eligible;
            if (!passes()) return;
            ++winners;
            std::cout << "word " << (r-1)/2 << ' ' << n << ' ';
            for (int j=0; j<n; ++j) std::cout << w[j];
            std::cout << ' ';
            for (int j=0; j<n; ++j) std::cout << answer[j];
            std::cout << ' ' << carry;
            for (int count: visits) std::cout << ' ' << count;
            std::cout << '\n';
            return;
        }
        for (int x=0; x<2; ++x) {
            int row=2*carry+x;
            w[i]=x;
            answer[i]=(3*x+carry)%2;
            bool improves=++visits[row] <= r;
            visit(i+1, (3*x+carry)/2, deficit-improves);
            --visits[row];
        }
    }

public:
    Search() {
        for (int code=0; code<729; ++code) {
            int v=code, diff=0;
            Table next{};
            for (int i=0; i<6; ++i) {
                next[i]=v%3; v/=3;
                diff += next[i]!=truth[i];
            }
            // Relabel 1 and 2 so that the first nonzero successor
            // from state 0 is 1. If both successors are 0, keep both names.
            if (next[0]==2 || (next[0]==0 && next[1]==2)) continue;
            // Every true row is visited >= r times. With these same
            // transitions, changing even one output already costs >= r.
            // The true machine reaches 0,1,2 on [],[1],[1,1]. On [0,0]
            // their outputs are 00,10,01. So an equivalent three-state
            // machine is a renaming, already excluded in this ordering.
            if (next==truth) continue;
            rivals.push_back({next,-diff});
        }
    }
    void run(int k, int length) {
        assert(k>=1 && length<=30);
        n=length; r=2*k+1; eligible=winners=0;
        std::stable_sort(rivals.begin(),rivals.end(),[](const auto &a,const auto &b){
            return a.rejects>b.rejects;
        });
        for (auto &alt:rivals) alt.rejects=0;
        visit(0,0,6*r);
        std::cout << "total " << k << ' ' << n << ' ' << eligible << ' ' << winners << '\n';
    }
};
int main() {
    Search search;
    search.run(1,18);
    search.run(1,19);
    search.run(2,30);
}
