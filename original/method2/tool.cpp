// tool.cpp -- helpers for the tests of glue.   build: g++-13 -O2 -o tool tool.cpp
//   tool canon  < "N a>b a>b ..."        -> canonical hex code
//   tool info   < "N a>b ..."            -> per-vertex outdeg/indeg, validity for given q:  tool info q
//   tool nbhd w < "N a>b ..."            -> prints "a b <hex of J = G - N[w]>"   (a = outdeg(w), b = indeg(w))
//   tool hex2arcs < hex lines            -> "N a>b ..." lines
//   tool hexnbhd w < hex line            -> like nbhd, for a graph given by its hex code;   tool hexn < hex line -> N
//   tool hexinfo q < hex lines           -> per line: N, arcs, min/max degree, valid(q)
#include "/home/moai/Desktop/Ramsey/explore/og.hpp"
using namespace std;
static bool readArcs(istream& is, OG& g) {
    string line; if (!getline(is, line)) return false;
    istringstream ss(line); ss >> g.N; string tok;
    while (ss >> tok) { size_t p = tok.find('>'); g.addArc(stoi(tok.substr(0, p)), stoi(tok.substr(p + 1))); }
    return true;
}
int main(int argc, char** argv) {
    string cmd = argc > 1 ? argv[1] : "";
    if (cmd == "hex2arcs") { string s; while (getline(cin, s)) if (!s.empty()) cout << OG::fromHex((int)s.size() / 8, s).arcStr() << "\n"; return 0; }
    if (cmd == "hexinfo") {
        int q = atoi(argv[2]); string s;
        while (getline(cin, s)) if (!s.empty()) {
            OG g = OG::fromHex((int)s.size() / 8, s); int mn = 99, mx = 0;
            for (int v = 0; v < g.N; v++) { int d = __builtin_popcount(g.adj(v)); mn = min(mn, d); mx = max(mx, d); }
            printf("N=%d arcs=%d mindeg=%d maxdeg=%d valid=%d\n", g.N, g.arcs(), mn, mx, (int)g.valid(q));
        }
        return 0;
    }
    OG g;
    if (cmd == "hexnbhd" || cmd == "hexn") {          // first line of stdin is a hex code
        string s; if (!getline(cin, s)) return 1;
        g = OG::fromHex((int)s.size() / 8, s);
        if (cmd == "hexn") { printf("%d\n", g.N); return 0; }
        cmd = "nbhd";
    } else if (!readArcs(cin, g)) return 1;
    if (cmd == "canon") { cout << canonical(g).hex() << "\n"; }
    else if (cmd == "info") {
        int q = atoi(argv[2]);
        printf("N=%d arcs=%d valid(q=%d)=%d\n", g.N, g.arcs(), q, (int)g.valid(q));
        for (int v = 0; v < g.N; v++) printf("%d:%d/%d ", v, __builtin_popcount(g.out[v]), __builtin_popcount(g.in[v]));
        printf("\n");
    } else if (cmd == "nbhd") {
        int w = atoi(argv[2]);
        u32 keep = g.full() & ~(g.adj(w) | (1u << w));
        int id[32], m = 0; for (int v = 0; v < g.N; v++) if (keep >> v & 1) id[v] = m++;
        OG j; j.N = m;
        for (int v = 0; v < g.N; v++) if (keep >> v & 1) { u32 o = g.out[v] & keep; while (o) { int t = __builtin_ctz(o); o &= o - 1; j.addArc(id[v], id[t]); } }
        printf("%d %d %s\n", __builtin_popcount(g.out[w]), __builtin_popcount(g.in[w]), m ? j.hex().c_str() : "EMPTY");
    } else return 2;
    return 0;
}
