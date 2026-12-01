// ext.cpp -- complete catalogues of TT3-free oriented graphs with alpha < n by one-vertex extension.
// usage: ext n Nmax [outprefix]     writes <outprefix>_<n>_<N>.txt (one canonical hex code per line) for N = 1..Nmax
// Every graph of order N+1 is an extension of a graph of order N (delete a vertex), so the catalogues are complete.
// build: g++-13 -O3 -march=native -fopenmp -o ext ext.cpp
#include "og.hpp"
#include <omp.h>
using namespace std;

static int n;

// enumerate all valid cones (P = out-nbrs of new vertex z, Q = in-nbrs) for G; call f(P,Q)
template <class F>
static void cones(const OG& g, const vector<u32>& indep, F f) {
    int N = g.N;
    // DFS over vertices 0..N-1 assigning state: 0 none, 1 in P, 2 in Q
    // constraints: P independent, Q independent, no arc y->x with y in Q, x in P
    //              every independent (n-1)-set of G meets P u Q   (checked at the end; with early pruning)
    struct Fr { int v; u32 P, Q; };
    // forbP[v]: v cannot join P given current P,Q : adjacent to something in P, or some y in Q has y->v  (in[v] & Q)
    // forbQ[v]: adjacent to something in Q, or v-> x for some x in P  (out[v] & P)
    function<void(int, u32, u32)> rec = [&](int v, u32 P, u32 Q) {
        if (v == N) {
            u32 U = P | Q;
            for (u32 s : indep) if (!(s & U)) return;
            f(P, Q); return;
        }
        // prune: an independent (n-1)-set entirely among vertices < v that misses P u Q can never be hit
        u32 lowmask = (v == 32) ? 0xFFFFFFFFu : ((1u << v) - 1);
        u32 U = P | Q;
        for (u32 s : indep) if (!(s & ~lowmask) && !(s & U)) return;
        rec(v + 1, P, Q);
        u32 b = 1u << v;
        if (!(g.adj(v) & P) && !(g.in[v] & Q) && __builtin_popcount(P) < n - 1) rec(v + 1, P | b, Q);
        if (!(g.adj(v) & Q) && !(g.out[v] & P) && __builtin_popcount(Q) < n - 1) rec(v + 1, P, Q | b);
    };
    rec(0, 0, 0);
}

static void indepSets(const OG& g, int k, vector<u32>& res) {   // all independent k-sets
    res.clear();
    if (k == 0) { res.push_back(0); return; }
    function<void(int, u32, u32, int)> rec = [&](int start, u32 cur, u32 allowed, int left) {
        if (left == 0) { res.push_back(cur); return; }
        u32 W = allowed & ~((start >= 32) ? 0xFFFFFFFFu : ((1u << start) - 1));
        while (W) { int a = __builtin_ctz(W); W &= W - 1; rec(a + 1, cur | (1u << a), allowed & ~g.adj(a), left - 1); }
    };
    rec(0, 0, g.full(), k);
}

int main(int argc, char** argv) {
    n = atoi(argv[1]); int Nmax = atoi(argv[2]);
    string prefix = argc > 3 ? argv[3] : "cat";
    vector<string> cur;   // canonical hex codes of order N
    { OG g; g.N = 1; cur.push_back(canonical(g).hex()); }
    for (int N = 1; N <= Nmax; N++) {
        // write
        { ofstream f(prefix + "_" + to_string(n) + "_" + to_string(N) + ".txt"); for (auto& s : cur) f << s << "\n"; }
        long minE = LONG_MAX, maxE = 0;
        for (auto& s : cur) { int e = OG::fromHex(N, s).arcs(); minE = min<long>(minE, e); maxE = max<long>(maxE, e); }
        printf("n=%d N=%d: %zu graphs, arcs in [%ld,%ld]\n", n, N, cur.size(), cur.empty() ? 0 : minE, maxE); fflush(stdout);
        if (N == Nmax || cur.empty()) break;
        int nth = omp_get_max_threads();
        vector<unordered_set<string>> sets(nth);
        #pragma omp parallel for schedule(dynamic, 16)
        for (size_t i = 0; i < cur.size(); i++) {
            int tid = omp_get_thread_num();
            OG g = OG::fromHex(N, cur[i]);
            vector<u32> ind; indepSets(g, n - 1, ind);
            cones(g, ind, [&](u32 P, u32 Q) {
                OG h = g; h.N = N + 1;
                h.out[N] = P; h.in[N] = Q;
                u32 p = P; while (p) { int w = __builtin_ctz(p); p &= p - 1; h.in[w] |= 1u << N; }
                u32 q = Q; while (q) { int w = __builtin_ctz(q); q &= q - 1; h.out[w] |= 1u << N; }
                sets[tid].insert(canonical(h).hex());
            });
        }
        unordered_set<string> all;
        for (auto& s : sets) { all.insert(s.begin(), s.end()); s.clear(); }
        cur.assign(all.begin(), all.end());
        sort(cur.begin(), cur.end());
    }
    return 0;
}
