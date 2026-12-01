// og.hpp -- small oriented graphs (N <= 32) as bitmasks: canonical form, validity checks, I/O.
#pragma once
#include <bits/stdc++.h>
typedef uint32_t u32;
typedef uint64_t u64;

struct OG {
    int N = 0;
    u32 out[32], in[32];
    OG() { memset(out, 0, sizeof out); memset(in, 0, sizeof in); }
    inline u32 adj(int v) const { return out[v] | in[v]; }
    inline void addArc(int a, int b) { out[a] |= 1u << b; in[b] |= 1u << a; }
    int arcs() const { int c = 0; for (int v = 0; v < N; v++) c += __builtin_popcount(out[v]); return c; }
    // transitive triangle s->m, m->t, s->t ?
    bool hasTT() const {
        for (int s = 0; s < N; s++) { u32 o = out[s]; while (o) { int m = __builtin_ctz(o); o &= o - 1; if (out[s] & out[m]) return true; } }
        return false;
    }
    bool hasIndep(u32 W, int k) const {   // independent k-set inside W ?
        if (k == 0) return true;
        if (k == 1) return W != 0;
        while (W) { int a = __builtin_ctz(W); W &= W - 1; if (__builtin_popcount(W & ~adj(a)) >= k - 1 && hasIndep(W & ~adj(a), k - 1)) return true; }
        return false;
    }
    u32 full() const { return N == 32 ? 0xFFFFFFFFu : ((1u << N) - 1); }
    bool valid(int n) const {             // oriented, TT3-free, alpha < n
        for (int v = 0; v < N; v++) if ((out[v] & in[v]) || (out[v] >> v & 1)) return false;
        return !hasTT() && !hasIndep(full(), n);
    }
    std::string hex() const { std::string s; char b[16]; for (int i = 0; i < N; i++) { snprintf(b, sizeof b, "%08x", out[i]); s += b; } return s; }
    static OG fromHex(int N, const std::string& s) {
        OG g; g.N = N;
        for (int i = 0; i < N; i++) { u32 m = (u32)strtoul(s.substr(8 * i, 8).c_str(), 0, 16); g.out[i] = m; while (m) { int w = __builtin_ctz(m); m &= m - 1; g.in[w] |= 1u << i; } }
        return g;
    }
    std::string arcStr() const { std::string s = std::to_string(N); for (int i = 0; i < N; i++) { u32 m = out[i]; while (m) { int w = __builtin_ctz(m); m &= m - 1; s += " " + std::to_string(i) + ">" + std::to_string(w); } } return s; }
};

// ---------------------------------------------------------------- canonical form
struct Canon {
    int N; const u32 *outm, *inm;
    struct Part { int8_t col[32]; int ncell; };
    std::vector<u32> best; bool haveBest; long autCount;

    u64 refine(Part& P) const {
        u64 trace = 1469598103934665603ULL;
        while (true) {
            u32 cm[32]; memset(cm, 0, sizeof cm);
            for (int v = 0; v < N; v++) cm[P.col[v]] |= 1u << v;
            uint8_t sig[32][66]; int len = 1 + 2 * P.ncell;
            for (int v = 0; v < N; v++) {
                sig[v][0] = (uint8_t)P.col[v];
                for (int c = 0; c < P.ncell; c++) {
                    sig[v][1 + 2 * c] = (uint8_t)__builtin_popcount(outm[v] & cm[c]);
                    sig[v][2 + 2 * c] = (uint8_t)__builtin_popcount(inm[v] & cm[c]);
                }
            }
            int ord[32]; for (int i = 0; i < N; i++) ord[i] = i;
            std::sort(ord, ord + N, [&](int a, int b) { return memcmp(sig[a], sig[b], len) < 0; });
            int nc = 0; int8_t newcol[32];
            for (int i = 0; i < N; i++) {
                if (i > 0 && memcmp(sig[ord[i]], sig[ord[i - 1]], len) != 0) nc++;
                newcol[ord[i]] = (int8_t)nc;
            }
            nc++;
            for (int i = 0; i < N; i++) for (int k = 0; k < len; k++) { trace ^= sig[ord[i]][k]; trace *= 1099511628211ULL; }
            bool same = (nc == P.ncell);
            memcpy(P.col, newcol, sizeof newcol); P.ncell = nc;
            if (same) break;
        }
        return trace;
    }
    void leaf(const Part& P) {
        int inv[32];
        for (int v = 0; v < N; v++) inv[P.col[v]] = v;
        std::vector<u32> code(N);
        for (int i = 0; i < N; i++) {
            u32 m = outm[inv[i]], r = 0;
            while (m) { int w = __builtin_ctz(m); m &= m - 1; r |= 1u << P.col[w]; }
            code[i] = r;
        }
        if (!haveBest || code < best) { best = code; haveBest = true; autCount = 1; }
        else if (code == best) autCount++;
    }
    void search(const Part& P) {
        if (P.ncell == N) { leaf(P); return; }
        int cnt[32]; memset(cnt, 0, sizeof cnt);
        for (int v = 0; v < N; v++) cnt[P.col[v]]++;
        int tc = -1;
        for (int c = 0; c < P.ncell; c++) if (cnt[c] > 1 && (tc < 0 || cnt[c] < cnt[tc])) tc = c;
        std::vector<std::pair<u64, Part>> kids;
        for (int v = 0; v < N; v++) if (P.col[v] == tc) {
            Part Q = P;
            for (int w = 0; w < N; w++) if (w != v && Q.col[w] >= tc) Q.col[w]++;
            Q.ncell++;
            u64 tr = refine(Q);
            int c2[32]; memset(c2, 0, sizeof c2);
            for (int w = 0; w < N; w++) c2[Q.col[w]]++;
            for (int c = 0; c < Q.ncell; c++) { tr ^= (u64)c2[c] + 0x9E37; tr *= 1099511628211ULL; }
            kids.push_back({tr, Q});
        }
        u64 mn = kids[0].first;
        for (auto& k : kids) mn = std::min(mn, k.first);
        for (auto& k : kids) if (k.first == mn) search(k.second);
    }
    // returns canonical graph; aut = number of automorphisms
    OG run(const OG& g, long* aut = nullptr) {
        N = g.N; outm = g.out; inm = g.in;
        OG c; c.N = N;
        if (N == 0) { if (aut) *aut = 1; return c; }
        Part P; memset(P.col, 0, sizeof P.col); P.ncell = 1;
        refine(P);
        haveBest = false; autCount = 0;
        search(P);
        for (int i = 0; i < N; i++) { u32 m = best[i]; c.out[i] = m; while (m) { int w = __builtin_ctz(m); m &= m - 1; c.in[w] |= 1u << i; } }
        if (aut) *aut = autCount;
        return c;
    }
};

inline OG canonical(const OG& g, long* aut = nullptr) { Canon c; return c.run(g, aut); }
