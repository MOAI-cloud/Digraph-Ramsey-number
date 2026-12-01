// glue.cpp -- complete "apex gluing" for TT3-free oriented graphs with no independent q-set ("free(q)" graphs).
//
// build:  g++-13 -O3 -march=native -fopenmp -o glue glue.cpp
// usage:  glue q a b <catalogue-of-J> [--mindeg-apex] [--maxdeg-apex] [--mindeg d] [--maxdeg D] [--maxarcs K]
//              [--exists] [--threads T] [--out file] [--from i] [--count n] [--max-results N] [--progress S]
//              [--order auto|dlx|afirst] [--scalar] [--no-swap] [--check-raw] [--stats]
//
//   catalogue: one graph J per line, hex code = m rows of 8 hex digits (out-neighbour bitmask of vertex i).
//              The token EMPTY (or "-") denotes the graph on 0 vertices.  Blank lines / lines starting with # are skipped.
//   For every J (which must be free(q-1); lines that are not are counted as "invalidJ" and skipped, since then no H exists)
//   the program enumerates ALL free(q) graphs H on {w} + A + B + V(J) with N+(w)=A, N-(w)=B, |A|=a, |B|=b,
//   w non-adjacent to V(J), H[V(J)] = J, and prints the canonical codes (og.hpp canonical()) of the distinct ones.
//   --mindeg-apex : keep only H with min degree >= a+b      --maxdeg-apex : keep only H with max degree <= a+b
//   --mindeg d / --maxdeg D : keep only H with all degrees in [d, D]    --maxarcs K : keep only H with <= K arcs
//   --exists : stop at the first H found and print it       --from/--count : process only a slice of the catalogue
//   --max-results N : memory guard (default 5e7): if more than N distinct H are found the run ABORTS with exit code 5
//                     and writes nothing (it never truncates silently); split the catalogue or raise N
//   --order : order in which the new vertices are chosen (speed only; every order is complete).  auto (default) = dlx if
//             some J-vertex needs more degree (degree lower bound active), else afirst
//   --progress S : report progress on stderr about every S seconds (per-J parallel mode)
//   --scalar : use the scalar reference filters instead of the AVX-512 ones    --stats : search statistics
//   --no-swap : do not use the transposition trick (see below)   --check-raw : validate every raw solution (debug)
//   Every distinct output graph is re-verified with og.hpp (valid(q), degree window, arc bound) before it is written.
//   Exit code: 0 ok; 2 usage; 3 internal verification failure; 4 unparsable/too large catalogue lines; 5 memory guard.
//
// ------------------------------------------------------------------------------------------------------------
// MATHEMATICS (re-derived).   H is TT3-free  <=>  for every vertex v the out-neighbourhood N+(v) is independent
// (a transitive triangle s->m, m->t, s->t is exactly a vertex s with two adjacent out-neighbours).
// Write, for a new vertex x in A u B, P_x = N+(x) n V(J), Q_x = N-(x) n V(J) ("cone"), and F = set of arcs between
// A and B.   Applying "N+(v) independent" to every vertex v of H:
//   v = w      : A independent.
//   v = y in B : N+(y) contains w; so y has no out-neighbour adjacent to w: no arc y->x (x in A), no arc y->y'
//                (y' in B).  Hence B is independent, all A-B arcs go A->B, and N+(y) = {w} u P_y: P_y independent.
//   v = x in A : N+(x) = P_x u F(x):  P_x independent, and no y in F(x) adjacent to a vertex of P_x:
//                P_x n (P_y u Q_y) = {}  for every arc x->y.
//   v = j in J : N+(j) = N+_J(j) u {x : j in Q_x}:  for every x with j in Q_x: N+_J(j) n (P_x u Q_x) = {}
//                (i.e. Q_x independent and no arc of J from Q_x to P_x), and no two x with j in Q_x adjacent:
//                Q_x n Q_y = {} for every arc x->y.
// So H is an oriented TT3-free graph of the required shape  <=>
//   (C1) every cone: P,Q disjoint, P independent, Q independent, no arc of J from Q to P;
//   (C2) every arc x->y (x in A, y in B): P_x n P_y = Q_x n Q_y = P_x n Q_y = {}.
// alpha(H) <= q-1  <=>  (C3) for every S subset of A u B independent in H:  alpha(J - U_{x in S} cone(x)) <= q-1-|S|
//   (independent sets containing w live in {w} u V(J) and are excluded because alpha(J) <= q-2).
// Consequences used for pruning: in/out-degrees in H are <= q-1 (N+(v), N-(v) are independent).
//
// SEARCH.  All cones of J are listed once.  The new vertices are chosen one at a time (in any order of sides); two
// candidate lists (cones still usable for a further A-vertex / B-vertex) are kept and filtered after every choice by
// NECESSARY conditions only.  The arcs between A and B are chosen at the very end (when all cones are fixed), where
// conditions (C2), (C3) and the degree conditions are checked exactly.  Each side is enumerated as a MULTISET of cones
// (this removes the a!b! labelling symmetry) by the following branching rule, which enumerates every pair
// (multiset of rA cones from the A-list, multiset of rB cones from the B-list) exactly once:
//   choose a "branch set" Br (members of the A-list followed by members of the B-list) such that every valid
//   completion must use at least one member of Br (Br = all cones of one list, or all cones that meet a vertex set
//   which some future cone is forced to meet); the i-th member c of Br is taken as the next vertex of its side and the
//   members of Br listed before c are removed from the lists of that child (c itself stays: twins are allowed).
//   A completion is found exactly in the child of the first member of Br that it uses.
// TRANSPOSITION: reversing all arcs maps free(q) graphs to free(q) graphs and exchanges A<->B, P<->Q.  When b > a we
// solve the transposed problem (J^T, b, a) and transpose the solutions (matters only when side A is completed first).
#include "/home/moai/Desktop/Ramsey/explore/og.hpp"
#include <omp.h>
#include <atomic>
#include <parallel/algorithm>
#if defined(__AVX512F__) && defined(__AVX512VPOPCNTDQ__)
#include <immintrin.h>
#define GLUE_AVX512 1
#else
#define GLUE_AVX512 0
#endif
using namespace std;

typedef uint16_t u16;
#define PC(x) __builtin_popcount(x)
#define CTZ(x) __builtin_ctz(x)

struct Opt {
    int q = 0, a = 0, b = 0;
    string cat, out;
    bool mindegApex = false, maxdegApex = false, exists = false, noswap = false, checkRaw = false, stats = false;
    bool scalar = false; int order = 0;      // order: 0 = auto, 1 = dlx, 2 = afirst
    int mindeg = 0, maxdeg = 1000, maxarcs = INT_MAX, threads = 0;
    long from = 0, count = -1, maxResults = 50000000; int progress = 0;
};
static Opt opt;
static int q, a, b;          // after the optional transposition: a >= b unless --no-swap
static bool transposed = false;
static int D0, D1;           // every vertex of H must have degree in [D0, D1]
static long MAXARCS;
static bool useVec = false;
static atomic<bool> stopFlag(false);
static atomic<long> nStored(0);          // number of keys stored in the per-thread result sets
static atomic<bool> overflow(false);
static const int MAXD = 17;
static long gN[MAXD], gL[MAXD][2], gCh[MAXD][2], gK[MAXD][6], gConesA, gConesB, gLeaves;   // statistics (--stats)

// ---------------------------------------------------------------------------------------------- result store
// Distinct canonical graphs on W vertices (record = W out-neighbour rows), shared by all threads: 256 independently
// locked shards, each an open-addressing hash set over a flat array of records.  Nothing is ever dropped.
struct ResultSet {
    static const int NSH = 256;
    struct Shard { omp_lock_t lock; vector<u32> data, hsh, table; size_t cnt = 0; };
    int W = 0; Shard sh[NSH];
    explicit ResultSet(int w) : W(w) { for (auto& s : sh) { omp_init_lock(&s.lock); s.table.assign(64, 0); } }
    static inline u64 hashRec(const u32* r, int w) {
        u64 h = 0x243F6A8885A308D3ULL;
        for (int i = 0; i < w; i++) { h = (h ^ r[i]) * 0x9E3779B97F4A7C15ULL; h ^= h >> 29; }
        h *= 0xBF58476D1CE4E5B9ULL; h ^= h >> 32;
        return h;
    }
    bool insert(const u32* rec) {          // true if the record is new
        const u64 h = hashRec(rec, W); Shard& s = sh[h >> 56]; const u32 h32 = (u32)h;
        omp_set_lock(&s.lock);
        size_t mask = s.table.size() - 1, slot = h32 & mask;
        for (;; slot = (slot + 1) & mask) {
            const u32 e = s.table[slot];
            if (!e) break;
            if (s.hsh[e - 1] == h32 && !memcmp(&s.data[(size_t)(e - 1) * W], rec, sizeof(u32) * W)) { omp_unset_lock(&s.lock); return false; }
        }
        s.data.insert(s.data.end(), rec, rec + W); s.hsh.push_back(h32); s.cnt++;
        s.table[slot] = (u32)s.cnt;
        if (s.cnt * 2 > s.table.size()) {   // grow and rehash
            vector<u32> nt(s.table.size() * 2, 0); mask = nt.size() - 1;
            for (size_t i = 0; i < s.cnt; i++) { size_t sl = s.hsh[i] & mask; while (nt[sl]) sl = (sl + 1) & mask; nt[sl] = (u32)(i + 1); }
            s.table.swap(nt);
        }
        omp_unset_lock(&s.lock);
        return true;
    }
};
static ResultSet* RS[33];                // one store per order M = 1 + a + b + m

// list of candidate cones (structure of arrays, padded so that 16-wide loads/stores never leave the buffers)
//   M = arc | (non << 16): bit i of arc (non) tells whether an arc (non-adjacency) between the vertex using this cone
//   and the i-th chosen vertex of the OTHER side is still possible.
struct CList {
    vector<u32> P, Q, M; size_t n = 0;
    inline void cap(size_t c) { if (P.size() < c + 32) { P.resize(c + 32); Q.resize(c + 32); M.resize(c + 32); } }
    inline void push(u32 p, u32 q_, u32 mm) { cap(n + 1); P[n] = p; Q[n] = q_; M[n] = mm; n++; }
};

// ---------------------------------------------------------------------------------------------- per-J data
struct JData {
    int m = 0, eJ = 0; u32 full = 0;
    u32 out[32], in[32], nb[32];
    int8_t capP0[32], capQ0[32], capT0[32], need0[32], needP0[32], needQ0[32];
    vector<uint8_t> al;          // al[Z] = independence number of J[Z]   (padded by 8 bytes for 32-bit gathers)
    CList LA0, LB0;              // all cones usable for an A-vertex / a B-vertex

    template <class F> void indepIn(u32 cur, u32 cand, F& f) const {   // all independent sets cur + subset of cand
        f(cur);
        while (cand) { int v = CTZ(cand); cand &= cand - 1; indepIn(cur | (1u << v), cand & ~nb[v], f); }
    }
    // 0 = ok, 1 = no H possible because of the options (sound rejection), 2 = J is not free(q-1) (no H at all)
    int build(const OG& g) {
        m = g.N; full = m == 32 ? 0xFFFFFFFFu : ((1u << m) - 1); eJ = 0;
        for (int v = 0; v < m; v++) {
            out[v] = g.out[v]; in[v] = g.in[v]; nb[v] = out[v] | in[v]; eJ += PC(out[v]);
            if ((out[v] & in[v]) || (nb[v] >> v & 1) || (nb[v] & ~full)) return 2;
        }
        for (int v = 0; v < m; v++) { u32 o = out[v]; while (o) { int w = CTZ(o); o &= o - 1; if (out[v] & nb[w]) return 2; } }  // TT3 in J
        long needSum = 0;
        for (int v = 0; v < m; v++) {
            int od = PC(out[v]), id = PC(in[v]);
            if (od > q - 1 || id > q - 1) return 2;                 // in/out-degree <= q-1 in any free(q) graph
            if (od + id > D1) return 1;                             // degrees only grow from J to H
            capP0[v] = (int8_t)(q - 1 - id);                        // v in P_x raises indeg(v): at most q-1-indeg_J(v) times
            capQ0[v] = (int8_t)(q - 1 - od);                        // v in Q_x raises outdeg(v)
            capT0[v] = (int8_t)min(100, D1 - od - id);              // v in a cone raises deg(v): at most D1-deg_J(v) times
            need0[v] = (int8_t)max(-100, D0 - od - id);             // v needs deg_H(v) >= D0: at least that many cones
            // v lies in at most one cone-side per new vertex, at most capP+capQ and at most capT cones:
            if (need0[v] > a + b || need0[v] > capP0[v] + capQ0[v] || need0[v] > capT0[v]) return 1;
            // outdeg_H(v) <= q-1 and deg_H(v) >= D0  =>  indeg_H(v) >= D0-(q-1): v needs that many P-memberships; same for Q
            needP0[v] = (int8_t)max(-100, D0 - (q - 1) - id);
            needQ0[v] = (int8_t)max(-100, D0 - (q - 1) - od);
            if (needP0[v] > min<int>(a + b, capP0[v]) || needQ0[v] > min<int>(a + b, capQ0[v])) return 1;
            if (need0[v] > 0) needSum += need0[v];
        }
        // arcs(H) >= e(J) + (a+b) + (cone arcs), and at least need0[v] cone arcs end at each v:
        if ((long)eJ + a + b + needSum > MAXARCS) return 1;
        al.assign(((size_t)1 << m) + 8, 0);
        for (int h = 0; h < m; h++) {
            size_t base = (size_t)1 << h; u32 nn = ~nb[h]; uint8_t* A = al.data();
            for (size_t z = 0; z < base; z++) A[base + z] = max<uint8_t>(A[z], (uint8_t)(1 + A[z & nn]));
        }
        if (al[full] > q - 2) return 2;                             // {w} + independent (q-1)-set of J
        // cones (C1)
        u32 allowP = 0, allowQ = 0;
        for (int v = 0; v < m; v++) {
            if (capP0[v] >= 1 && capT0[v] >= 1) allowP |= 1u << v;
            if (capQ0[v] >= 1 && capT0[v] >= 1) allowQ |= 1u << v;
        }
        LA0.n = 0; LB0.n = 0;
        vector<u32> Ps; auto colP = [&](u32 P) { Ps.push_back(P); };
        indepIn(0, allowP, colP);
        for (u32 P : Ps) {
            u32 inN = 0; for (u32 x = P; x; x &= x - 1) inN |= in[CTZ(x)];      // vertices having an arc into P
            auto addQ = [&](u32 Q) {
                u32 ce = P | Q; int pc = PC(ce);
                if (al[full & ~ce] > q - 2) return;                 // (C3) with S = {x}; always true for free(q-1) J
                // A-vertex x: indeg = 1+|Q| <= q-1, outdeg = |P|+|F(x)| <= q-1, deg = 1+|P|+|Q|+|F(x)| in [D0,D1], |F(x)| <= b
                int outCap = min(q - 1 - PC(P), D1 - 1 - pc);
                if (PC(Q) <= q - 2 && outCap >= 0 && 1 + pc + min(b, outCap) >= D0) LA0.push(P, Q, 0);
                // B-vertex y: outdeg = 1+|P| <= q-1, indeg = |Q|+|F^-1(y)| <= q-1, deg = 1+|P|+|Q|+|F^-1(y)| in [D0,D1]
                int inCap = min(q - 1 - PC(Q), D1 - 1 - pc);
                if (PC(P) <= q - 2 && inCap >= 0 && 1 + pc + min(a, inCap) >= D0) LB0.push(P, Q, 0);
            };
            indepIn(0, allowQ & ~P & ~inN, addQ);
        }
        return 0;
    }
};

// ---------------------------------------------------------------------------------------------- search
// per-vertex counters of a candidate list: cP(j) / cQ(j) = number of cones with j in P / in Q
struct Counter {
    long nP[32], nQ[32]; bool valid = false;
    inline long cP(int j) const { return nP[j]; }
    inline long cQ(int j) const { return nQ[j]; }
    inline long c(int j) const { return nP[j] + nQ[j]; }
    void count(const CList& S, int m) {
        valid = true;
        for (int j = 0; j < m; j++) nP[j] = nQ[j] = 0;
        size_t p = 0;
#if GLUE_AVX512
        if (useVec) {
            for (; p + 16 <= S.n; p += 16) {
                const __m512i vP = _mm512_loadu_si512((const void*)&S.P[p]), vQ = _mm512_loadu_si512((const void*)&S.Q[p]);
                for (int j = 0; j < m; j++) {
                    const __m512i bj = _mm512_set1_epi32((int)(1u << j));
                    nP[j] += PC((u32)_mm512_test_epi32_mask(vP, bj)); nQ[j] += PC((u32)_mm512_test_epi32_mask(vQ, bj));
                }
            }
        }
#endif
        if (p < S.n) {                      // bit-sliced counting of the rest
            u32 pp[32], pq[32]; int np = 0, nq = 0;
            for (; p < S.n; p++) {
                u32 P = S.P[p], Q = S.Q[p];
                int t = 0; while (P && t < 32) { if (t == np) pp[np++] = 0; u32 cy = pp[t] & P; pp[t] ^= P; P = cy; t++; }
                t = 0; while (Q && t < 32) { if (t == nq) pq[nq++] = 0; u32 cy = pq[t] & Q; pq[t] ^= Q; Q = cy; t++; }
            }
            for (int j = 0; j < m; j++) {
                for (int t = 0; t < np; t++) nP[j] += (long)((pp[t] >> j) & 1) << t;
                for (int t = 0; t < nq; t++) nQ[j] += (long)((pq[t] >> j) & 1) << t;
            }
        }
    }
};
#ifndef GLUE_PROBE_MIN
#define GLUE_PROBE_MIN 48
#endif
static const size_t PROBE_MIN = GLUE_PROBE_MIN;      // lists shorter than this are filtered directly (tests use 1)

// parameters of one list filtering step (a vertex v with cone (cP,cQ) has just been added on side `vs`)
struct FiltCtx {
    // multiset rule: entries at a position < iExcl that belong to the branch set (brAll, or meeting IP/IQ) are dropped
    size_t iExcl = 0; bool brAll = false; u32 IP = 0, IQ = 0;
    u32 mc = 0, mcP = 0, mcQ = 0;        // vertices that must be in every remaining cone / P-side / Q-side
    int oA = 0, oB = 0; long fA = 0, fB = 0; bool candA = false;   // arc budget (see arcCandBad)
    const u32* U = nullptr; u32 bk = 0;  // subset unions of the side of v, bit of v
    u32 cP = 0, cQ = 0, ce = 0;          // cone of v
    int r1 = 0;                          // vertices still to come on the side of v
    bool vCanArc = false;                // v can still take an A-B arc
    bool candIsB = false;                // the candidates are cones for B-vertices (v is in A)
};
struct Probe { CList sub; vector<u32> pos; u32 restP = 0, restQ = 0; int state = 0; };   // state: -1 not built, 0 none, 1 built

struct Search {
    const JData* J = nullptr; const uint8_t* al = nullptr; int m = 0; u32 full = 0;
    int tS[2] = {0, 0}, sz[2] = {0, 0}; u32 allA = 0;
    // ---- state of the J-vertices
    int8_t capP[32], capQ[32], capT[32], need[32], needP[32], needQ[32];
    u32 fullP = 0, fullQ = 0, needMask = 0, needPMask = 0, needQMask = 0; int sumNeed = 0;
    long arcs = 0;                       // e(J) + a + b + (sizes of the chosen cones); the A-B arcs are added at the end
    // ---- chosen vertices; side 0 = A, side 1 = B
    int kc[2] = {0, 0};
    u32 CP[2][8], CQ[2][8], U[2][256];   // cones; U[s][T] = union of the cones of the subset T of the chosen vertices of side s
    int csz[2][8], fcap[2][8], needF[2][8];   // cone size; max / min number of A-B arcs at the vertex (degree conditions)
    int poss[2][8], forc[2][8];          // number of chosen opposite vertices with a possible / an unavoidable arc
    u32 arcM[2][8], nonM[2][8]; int kOat[2][8];   // flags against the opposite vertices chosen BEFORE this vertex
    u32 sn[2][8];                        // chosen opposite vertices that are certainly non-adjacent (no arc possible)
    // ---- candidate lists per depth
    CList L[2][MAXD + 1]; u32 LUP[2][MAXD + 1], LUQ[2][MAXD + 1];   // lists and the unions of their P-sides / Q-sides
    Probe PR[2][MAXD + 1];
    // ---- final arc phase
    u32 arcB[8], nonB[8], XB[256], FB[8]; int outCap[8], needArc[8];
    long nodes = 0, raw = 0, rootBranches = 0, leaves = 0;
    long stN[MAXD] = {0}, stL[MAXD][2] = {{0}}, stCh[MAXD][2] = {{0}}, stK[MAXD][6] = {{0}};
    bool countOnly = false, arcBound = false;
    bool afirst = false;                 // complete side A before starting side B (see --order)

    inline void apply(u32 P, u32 Q) {
        for (u32 x = P; x; x &= x - 1) { int j = CTZ(x); u32 bj = 1u << j;
            if (--capP[j] <= 0) fullP |= bj;
            if (--capT[j] <= 0) { fullP |= bj; fullQ |= bj; }
            if (need[j]-- > 0) { sumNeed--; if (need[j] <= 0) needMask &= ~bj; }
            if (--needP[j] <= 0) needPMask &= ~bj; }
        for (u32 x = Q; x; x &= x - 1) { int j = CTZ(x); u32 bj = 1u << j;
            if (--capQ[j] <= 0) fullQ |= bj;
            if (--capT[j] <= 0) { fullP |= bj; fullQ |= bj; }
            if (need[j]-- > 0) { sumNeed--; if (need[j] <= 0) needMask &= ~bj; }
            if (--needQ[j] <= 0) needQMask &= ~bj; }
    }
    inline void fixMasks(int j) {
        u32 bj = 1u << j;
        if (capP[j] <= 0 || capT[j] <= 0) fullP |= bj; else fullP &= ~bj;
        if (capQ[j] <= 0 || capT[j] <= 0) fullQ |= bj; else fullQ &= ~bj;
    }
    inline void undo(u32 P, u32 Q) {
        for (u32 x = P; x; x &= x - 1) { int j = CTZ(x); capP[j]++; capT[j]++; if (++need[j] > 0) { sumNeed++; needMask |= 1u << j; } if (++needP[j] > 0) needPMask |= 1u << j; fixMasks(j); }
        for (u32 x = Q; x; x &= x - 1) { int j = CTZ(x); capQ[j]++; capT[j]++; if (++need[j] > 0) { sumNeed++; needMask |= 1u << j; } if (++needQ[j] > 0) needQMask |= 1u << j; fixMasks(j); }
    }
    // Degree needs of the J-vertices.  need[j]  = number of further cones j must enter           (deg_H(j) >= D0)
    //                                  needP[j] = number of further P-sides j must enter         (indeg_H(j) >= D0-(q-1),
    //                                             because outdeg_H(j) <= q-1);  needQ[j] likewise for Q-sides / outdeg.
    // `rem` new vertices remain, and j enters at most one side of one cone per new vertex.  Returns false if impossible.
    // mc / mcP / mcQ = vertices that must be in the cone / P-side / Q-side of EVERY remaining new vertex.
    inline bool needsOK(int rem, u32& mc, u32& mcP, u32& mcQ) const {
        mc = mcP = mcQ = 0;
        for (u32 x = needMask | needPMask | needQMask; x; x &= x - 1) { int j = CTZ(x); u32 bj = 1u << j;
            const int np = max<int>(needP[j], 0), nq = max<int>(needQ[j], 0), tot = max<int>(need[j], np + nq);
            // PRUNE: at most one membership per remaining vertex; P-memberships <= capP (indeg <= q-1), Q-memberships <= capQ
            // (outdeg <= q-1), all memberships <= capT (deg <= D1)
            if (tot > rem || tot > capT[j] || np > capP[j] || nq > capQ[j] || tot > capP[j] + capQ[j]) return false;
            if (tot == rem) mc |= bj;
            if (np == rem) mcP |= bj;
            if (nq == rem) mcQ |= bj; }
        return true;
    }
    // PRUNE: the needs must be coverable by the candidate lists.  rA / rB vertices of A / B remain; uAP,uAQ (uBP,uBQ) are
    // (supersets of) the unions of the P-sides and Q-sides of the cones still available for A (for B).  j can get a
    // membership from a remaining A-vertex only if some available A-cone contains it (on the right side); same for B.
    inline bool lookNeeds(int rA, u32 uAP, u32 uAQ, int rB, u32 uBP, u32 uBQ) const {
        const u32 uA = uAP | uAQ, uB = uBP | uBQ;
        for (u32 x = needMask; x; x &= x - 1) { int j = CTZ(x); if (need[j] > ((uA >> j & 1) ? rA : 0) + ((uB >> j & 1) ? rB : 0)) return false; }
        for (u32 x = needPMask; x; x &= x - 1) { int j = CTZ(x); if (needP[j] > ((uAP >> j & 1) ? rA : 0) + ((uBP >> j & 1) ? rB : 0)) return false; }
        for (u32 x = needQMask; x; x &= x - 1) { int j = CTZ(x); if (needQ[j] > ((uAQ >> j & 1) ? rA : 0) + ((uBQ >> j & 1) ? rB : 0)) return false; }
        return true;
    }
    // f >= fSide(s) for the final number f of A-B arcs: every chosen vertex of side s has at least max(forc, needF) of them
    inline long fSide(int s) const { long f = 0; for (int i = 0; i < kc[s]; i++) f += max(max(forc[s][i], needF[s][i]), 0); return f; }
    // ARC BUDGET.  `arcs` counts e(J), the arcs at w and the cone arcs of the chosen vertices.  Still to come: c cone arcs
    // of the rA+rB remaining vertices and f arcs between A and B (all of them).  Lower bounds for c + f:
    //   (1) c >= sumNeed (each j still needs need[j] cone arcs) and f >= fA, f >= fB (see fSide);
    //   (2) every remaining vertex needs >= D0-1 arcs besides the one to w; an arc serves two remaining vertices only if
    //       it joins a remaining A-vertex to a remaining B-vertex (at most rA*rB arcs): c + f >= (rA+rB)(D0-1) - rA*rB;
    //   (3) c + 2f >= (rA+rB)(D0-1) (degree sum of the remaining vertices), so c + f >= (c + R)/2 >= (sumNeed + R)/2.
    inline long arcLB(int rA, int rB, long fA, long fB) const {
        const long R = (long)(rA + rB) * (D0 - 1);
        const long l1 = sumNeed + max(fA, fB), l2 = R - (long)rA * rB, l3 = (sumNeed + R + 1) >> 1;
        return max(max(l1, l2), max(l3, 0L));
    }
    // ARC BUDGET FILTER for candidate cones (only with --maxarcs).  Suppose the cone e is used by one of the vertices
    // still to be chosen below the current node; let oA / oB be the numbers of the OTHER remaining A- / B-vertices,
    // h = |e n needMask|, c' = number of cone arcs of the other remaining vertices, f = number of A-B arcs.  Then
    //   c' >= sumNeed - h         (each j must still receive need[j] cone arcs, e supplies at most one per j),
    //   f  >= fA, f >= fB, and if e is used on side s the vertex of e needs D0-1-|e| further A-B arcs, which are distinct
    //        from those counted in fSide(s):  f >= fSide(s) + (D0-1-|e|),
    //   c' + f >= (oA+oB)(D0-1) - oA*oB,   c' + 2f >= (oA+oB)(D0-1),   |e| + c' + 2f >= (oA+oB+1)(D0-1)
    // (degree >= D0 at the other remaining vertices / at all remaining vertices).  If arcs + |e| + (resulting lower bound
    // for c' + f) > MAXARCS, e cannot be used anywhere below the current node (the bound does not depend on the order of
    // the later choices).
    inline bool arcCandBad(u32 ee, int oA, int oB, long fA, long fB, bool candA) const {
        const long pe = PC(ee), s2 = sumNeed - PC(ee & needMask), others = oA + oB;
        const long own = (D0 - 1 - pe > 0) ? D0 - 1 - pe : 0;
        const long l1 = s2 + max(fA + (candA ? own : 0), fB + (candA ? 0 : own));
        const long l2 = others * (D0 - 1) - (long)oA * oB;
        const long l3 = (s2 + others * (D0 - 1) + 1) >> 1;
        const long l4 = (s2 + (others + 1) * (D0 - 1) - pe + 1) >> 1;
        return arcs + pe + max(max(l1, l2), max(l3, l4)) > MAXARCS;
    }

    // ------------------------------------------------------------------ list filters (scalar reference versions)
    // Necessary conditions for the cone (P,Q) at list position pos to be usable for a further vertex of the side of v.
    inline bool keepSame(const FiltCtx& c, u32 P, u32 Q, size_t pos) const {
        const u32 ee = P | Q;
        if (pos < c.iExcl && (c.brAll || ((P & c.IP) | (Q & c.IQ)))) return false;   // multiset rule
        if ((P & fullP) | (Q & fullQ)) return false;                  // PRUNE: degree caps of J-vertices (indeg/outdeg <= q-1, deg <= D1)
        if (arcBound && arcCandBad(ee, c.oA, c.oB, c.fA, c.fB, c.candA)) return false;   // PRUNE: arc budget
        if ((ee & c.mc) != c.mc || (P & c.mcP) != c.mcP || (Q & c.mcQ) != c.mcQ) return false;   // PRUNE: vertices that must be in every remaining cone
        // PRUNE (C3): the vertices of one side are pairwise non-adjacent; for every set T of chosen vertices of this side
        // containing v:  alpha(J - U(T + e)) <= q-1-(|T|+1)
        for (u32 T = 2 * c.bk - 1; T >= c.bk; T--) if ((int)al[full & ~(c.U[T] | ee)] > q - 2 - PC(T)) return false;
        return true;
    }
    // Necessary conditions for the cone (P,Q) to be usable for a vertex u of the side opposite to v; updates the flags M.
    inline bool keepOpp(const FiltCtx& c, u32 P, u32 Q, u32& M, size_t pos) const {
        const u32 ee = P | Q;
        if (pos < c.iExcl && (c.brAll || ((P & c.IP) | (Q & c.IQ)))) return false;   // multiset rule
        if ((P & fullP) | (Q & fullQ)) return false;                  // PRUNE: degree caps of J-vertices
        if (arcBound && arcCandBad(ee, c.oA, c.oB, c.fA, c.fB, c.candA)) return false;   // PRUNE: arc budget
        if ((ee & c.mc) != c.mc || (P & c.mcP) != c.mcP || (Q & c.mcQ) != c.mcQ) return false;   // PRUNE: vertices that must be in every remaining cone
        // (C2): an arc x->y (x in A, y in B) is possible iff P_x n (P_y u Q_y) = {} and Q_x n Q_y = {} (and v can take an arc)
        const bool arcok = c.vCanArc && (c.candIsB ? (!(c.cP & ee) && !(c.cQ & Q)) : (!(P & c.ce) && !(Q & c.cQ)));
        // (C3) with S = {v, u}: v, u non-adjacent is possible only if alpha(J - cones) <= q-3
        const bool nonok = (int)al[full & ~(c.ce | ee)] <= q - 3;
        if (!arcok && !nonok) return false;                           // PRUNE: neither adjacent nor non-adjacent is possible
        if (arcok) M |= c.bk;
        if (nonok) M |= c.bk << 16;
        if (!arcok) {
            // PRUNE (C3): u is non-adjacent to v and to all earlier vertices of v's side with no possible arc (set n0);
            // every T subset of n0 gives the independent set T + v + u: alpha(J - cones) <= q-1-(|T|+2)
            const u32 n0 = ~M & (c.bk - 1);
            for (u32 T = n0; T; T = (T - 1) & n0) if ((int)al[full & ~(c.U[T | c.bk] | ee)] > q - 3 - PC(T)) return false;
        }
        const u32 low = 2 * c.bk - 1;
        const int pe = PC(ee), fc = min(q - 1 - PC(c.candIsB ? Q : P), D1 - 1 - pe);
        // PRUNE: the chosen vertices of v's side that cannot be non-adjacent to u must all be joined to u:
        // indeg(y) = |Q_y| + #arcs <= q-1 for y in B, outdeg(x) = |P_x| + #arcs <= q-1 for x in A, and deg <= D1
        if (PC(~(M >> 16) & low) > fc) return false;
        // PRUNE: deg(u) = 1 + |cone| + #arcs >= D0, where #arcs <= (possible arcs so far) + (vertices of v's side to come)
        if (1 + pe + min(fc, PC(M & low) + c.r1) < D0) return false;
        return true;
    }
#if GLUE_AVX512
    // common part of both vector filters: multiset rule, degree caps, arc budget, forced vertices
    inline __mmask16 vecPrelude(const FiltCtx& c, __m512i vP, __m512i vQ, __m512i vE, __m512i vpos, __mmask16 km) const {
        const __m512i ones = _mm512_set1_epi32(-1);
        if (c.iExcl) {
            const __mmask16 lt = _mm512_cmplt_epu32_mask(vpos, _mm512_set1_epi32((int)min<size_t>(c.iExcl, 0x7fffffffu)));
            const __m512i t = _mm512_or_si512(_mm512_and_si512(vP, _mm512_set1_epi32((int)c.IP)), _mm512_and_si512(vQ, _mm512_set1_epi32((int)c.IQ)));
            const __mmask16 mem = c.brAll ? (__mmask16)0xFFFF : _mm512_test_epi32_mask(t, ones);
            km &= (__mmask16)~(lt & mem);
        }
        km = _mm512_mask_testn_epi32_mask(km, _mm512_or_si512(_mm512_and_si512(vP, _mm512_set1_epi32((int)fullP)), _mm512_and_si512(vQ, _mm512_set1_epi32((int)fullQ))), ones);
        if (arcBound && km) {     // same arithmetic as arcCandBad, in 32-bit lanes (all quantities are small)
            const __m512i pe = _mm512_popcnt_epi32(vE);
            const __m512i s2 = _mm512_sub_epi32(_mm512_set1_epi32(sumNeed), _mm512_popcnt_epi32(_mm512_and_si512(vE, _mm512_set1_epi32((int)needMask))));
            const int others = c.oA + c.oB;
            const __m512i own = _mm512_max_epi32(_mm512_sub_epi32(_mm512_set1_epi32(D0 - 1), pe), _mm512_setzero_si512());
            const __m512i fa = c.candA ? _mm512_add_epi32(_mm512_set1_epi32((int)c.fA), own) : _mm512_set1_epi32((int)c.fA);
            const __m512i fb = c.candA ? _mm512_set1_epi32((int)c.fB) : _mm512_add_epi32(_mm512_set1_epi32((int)c.fB), own);
            const __m512i l1 = _mm512_add_epi32(s2, _mm512_max_epi32(fa, fb));
            const __m512i l2 = _mm512_set1_epi32(others * (D0 - 1) - c.oA * c.oB);
            const __m512i l3 = _mm512_srai_epi32(_mm512_add_epi32(s2, _mm512_set1_epi32(others * (D0 - 1) + 1)), 1);
            const __m512i l4 = _mm512_srai_epi32(_mm512_sub_epi32(_mm512_add_epi32(s2, _mm512_set1_epi32((others + 1) * (D0 - 1) + 1)), pe), 1);
            const __m512i tot = _mm512_add_epi32(_mm512_add_epi32(_mm512_set1_epi32((int)arcs), pe), _mm512_max_epi32(_mm512_max_epi32(l1, l2), _mm512_max_epi32(l3, l4)));
            km = _mm512_mask_cmple_epi32_mask(km, tot, _mm512_set1_epi32((int)MAXARCS));
        }
        if (c.mc | c.mcP | c.mcQ) {
            const __m512i a1 = _mm512_set1_epi32((int)c.mc), a2 = _mm512_set1_epi32((int)c.mcP), a3 = _mm512_set1_epi32((int)c.mcQ);
            km = _mm512_mask_cmpeq_epi32_mask(km, _mm512_and_si512(vE, a1), a1);
            km = _mm512_mask_cmpeq_epi32_mask(km, _mm512_and_si512(vP, a2), a2);
            km = _mm512_mask_cmpeq_epi32_mask(km, _mm512_and_si512(vQ, a3), a3);
        }
        return km;
    }
    inline __m512i vecAlpha(__m512i idx, __mmask16 km) const {      // al[idx] for the lanes of km
        return _mm512_and_si512(_mm512_mask_i32gather_epi32(_mm512_setzero_si512(), km, idx, (const void*)al, 1), _mm512_set1_epi32(255));
    }
    static inline u32 vecOr(__m512i v) { return (u32)_mm512_reduce_or_epi32(v); }
#endif
    // Filter the list S (positions pos[], or 0,1,2,... if pos == nullptr) into D (may be nullptr: only the unions of
    // the survivors are wanted).  same = true: candidates for the side of v (keepSame), else for the other side (keepOpp).
    // Returns the number of survivors; uP / uQ receive (are OR-ed with) the unions of their P-sides / Q-sides.
    size_t filter(const FiltCtx& c, bool same, const CList& S, const u32* pos, CList* D, u32& uP, u32& uQ) const {
        const size_t n = S.n; size_t cnt = 0;
        if (D) D->cap(n);
#if GLUE_AVX512
        if (useVec && (arcBound ? (MAXARCS < 1000000 && arcs < 1000000) : true)) {
            const __m512i vfull = _mm512_set1_epi32((int)full), iota = _mm512_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);
            const __m512i ones = _mm512_set1_epi32(-1);
            __m512i aP = _mm512_setzero_si512(), aQ = _mm512_setzero_si512();
            const u32 low = 2 * c.bk - 1;
            for (size_t p = 0; p < n; p += 16) {
                __mmask16 km = (n - p >= 16) ? (__mmask16)0xFFFF : (__mmask16)((1u << (n - p)) - 1);
                const __m512i vP = _mm512_loadu_si512((const void*)&S.P[p]), vQ = _mm512_loadu_si512((const void*)&S.Q[p]);
                const __m512i vE = _mm512_or_si512(vP, vQ);
                const __m512i vpos = pos ? _mm512_loadu_si512((const void*)(pos + p)) : _mm512_add_epi32(_mm512_set1_epi32((int)p), iota);
                km = vecPrelude(c, vP, vQ, vE, vpos, km);
                if (!km) continue;
                __m512i vM = _mm512_loadu_si512((const void*)&S.M[p]);
                if (same) {
                    for (u32 T = 2 * c.bk - 1; T >= c.bk && km; T--) {
                        const int thr = q - 2 - PC(T);
                        if (thr < 0) { km = 0; break; }
                        const __m512i idx = _mm512_andnot_si512(_mm512_or_si512(_mm512_set1_epi32((int)c.U[T]), vE), vfull);
                        km = _mm512_mask_cmple_epi32_mask(km, vecAlpha(idx, km), _mm512_set1_epi32(thr));
                    }
                    if (!km) continue;
                } else {
                    __mmask16 arcok = 0, nonok = 0;
                    if (c.vCanArc) {
                        arcok = c.candIsB ? (_mm512_testn_epi32_mask(vE, _mm512_set1_epi32((int)c.cP)) & _mm512_testn_epi32_mask(vQ, _mm512_set1_epi32((int)c.cQ)))
                                          : (_mm512_testn_epi32_mask(vP, _mm512_set1_epi32((int)c.ce)) & _mm512_testn_epi32_mask(vQ, _mm512_set1_epi32((int)c.cQ)));
                        arcok &= km;
                    }
                    if (q - 3 >= 0) {
                        const __m512i idx = _mm512_andnot_si512(_mm512_or_si512(_mm512_set1_epi32((int)c.ce), vE), vfull);
                        nonok = _mm512_mask_cmple_epi32_mask(km, vecAlpha(idx, km), _mm512_set1_epi32(q - 3));
                    }
                    km &= (__mmask16)(arcok | nonok);
                    if (!km) continue;
                    vM = _mm512_mask_or_epi32(vM, arcok, vM, _mm512_set1_epi32((int)c.bk));
                    vM = _mm512_mask_or_epi32(vM, nonok, vM, _mm512_set1_epi32((int)(c.bk << 16)));
                    if (c.bk > 1) {
                        const __m512i n0v = _mm512_andnot_si512(vM, _mm512_set1_epi32((int)(c.bk - 1)));
                        __mmask16 chk = (__mmask16)(km & ~arcok) & _mm512_test_epi32_mask(n0v, ones);
                        if (chk) {
                            alignas(64) u32 tE[16], tN[16];
                            _mm512_store_si512((void*)tE, vE); _mm512_store_si512((void*)tN, n0v);
                            for (u32 x = chk; x; x &= x - 1) { const int l = CTZ(x); const u32 n0 = tN[l];
                                for (u32 T = n0; T; T = (T - 1) & n0) if ((int)al[full & ~(c.U[T | c.bk] | tE[l])] > q - 3 - PC(T)) { km &= (__mmask16)~(1u << l); break; } }
                            if (!km) continue;
                        }
                    }
                    const __m512i pe = _mm512_popcnt_epi32(vE);
                    const __m512i fc = _mm512_min_epi32(_mm512_sub_epi32(_mm512_set1_epi32(q - 1), _mm512_popcnt_epi32(c.candIsB ? vQ : vP)), _mm512_sub_epi32(_mm512_set1_epi32(D1 - 1), pe));
                    const __m512i vlow = _mm512_set1_epi32((int)low);
                    const __m512i forced = _mm512_popcnt_epi32(_mm512_andnot_si512(_mm512_srli_epi32(vM, 16), vlow));
                    km = _mm512_mask_cmple_epi32_mask(km, forced, fc);
                    const __m512i arcCnt = _mm512_popcnt_epi32(_mm512_and_si512(vM, vlow));
                    const __m512i val = _mm512_add_epi32(_mm512_add_epi32(_mm512_set1_epi32(1), pe), _mm512_min_epi32(fc, _mm512_add_epi32(arcCnt, _mm512_set1_epi32(c.r1))));
                    km = _mm512_mask_cmpge_epi32_mask(km, val, _mm512_set1_epi32(D0));
                    if (!km) continue;
                }
                aP = _mm512_mask_or_epi32(aP, km, aP, vP); aQ = _mm512_mask_or_epi32(aQ, km, aQ, vQ);
                if (D) {
                    _mm512_storeu_si512((void*)&D->P[cnt], _mm512_maskz_compress_epi32(km, vP));
                    _mm512_storeu_si512((void*)&D->Q[cnt], _mm512_maskz_compress_epi32(km, vQ));
                    _mm512_storeu_si512((void*)&D->M[cnt], _mm512_maskz_compress_epi32(km, vM));
                }
                cnt += (size_t)PC((u32)km);
            }
            uP |= vecOr(aP); uQ |= vecOr(aQ);
            if (D) D->n = cnt;
            return cnt;
        }
#endif
        for (size_t p = 0; p < n; p++) {
            const u32 P = S.P[p], Q = S.Q[p]; u32 M = S.M[p];
            const size_t ps = pos ? pos[p] : p;
            if (same ? keepSame(c, P, Q, ps) : keepOpp(c, P, Q, M, ps)) {
                uP |= P; uQ |= Q;
                if (D) { D->P[cnt] = P; D->Q[cnt] = Q; D->M[cnt] = M; }
                cnt++;
            }
        }
        if (D) D->n = cnt;
        return cnt;
    }

    // An independent s-set I of J[Z] (alpha(J[Z]) >= s is known) met by few candidate cones; est = upper bound on their number.
    bool greedyIndep(const Counter& cnt, u32 Z, int s, u32& I, long& est) const {
        u32 rem = Z; I = 0; est = 0; int nd = s;
        while (nd > 0 && rem) {
            int bv = -1; long bc = LONG_MAX;
            for (u32 x = rem; x; x &= x - 1) { int j = CTZ(x); long c = cnt.c(j); if (c < bc) { bc = c; bv = j; } }
            rem &= ~(1u << bv);
            const u32 rest = rem & ~J->nb[bv];
            if (al[rest] >= nd - 1) { I |= 1u << bv; est += bc; rem = rest; nd--; }   // bv extends to an independent s-set inside Z
        }
        return nd == 0;      // always true when alpha(J[Z]) >= s; otherwise the requirement is simply not used
    }
    // weak vertices for probing: up to 3 vertices of `cand` contained in the fewest cones (in total at most n/4 cones)
    static u32 pickWeak(const Counter& cnt, u32 cand, size_t n) {
        u32 W = 0; long tot = 0;
        for (int t = 0; t < 3 && cand; t++) {
            int bv = -1; long bc = LONG_MAX;
            for (u32 x = cand; x; x &= x - 1) { int j = CTZ(x); long c = cnt.c(j); if (c < bc) { bc = c; bv = j; } }
            if (tot + bc > (long)(n / 4)) break;
            W |= 1u << bv; tot += bc; cand &= ~(1u << bv);
        }
        return W;
    }
    void buildProbe(Probe& pr, const CList& S, const Counter& cnt, u32 cand) {
        const u32 W = pickWeak(cnt, cand, S.n);
        pr.state = W ? 1 : 0;
        if (!W) return;
        pr.sub.n = 0; pr.pos.clear(); pr.restP = pr.restQ = 0;
        for (size_t p = 0; p < S.n; p++) {
            if ((S.P[p] | S.Q[p]) & W) { pr.sub.push(S.P[p], S.Q[p], S.M[p]); pr.pos.push_back((u32)p); }
            else { pr.restP |= S.P[p]; pr.restQ |= S.Q[p]; }
        }
        pr.pos.resize(pr.pos.size() + 16, 0);       // padding for 16-wide loads
    }

    bool init(const JData* j) {
        J = j; al = j->al.data(); m = j->m; full = j->full;
        sz[0] = a; sz[1] = b; tS[0] = q - 1 - a; tS[1] = q - 1 - b; allA = (1u << a) - 1;
        memcpy(capP, j->capP0, 32); memcpy(capQ, j->capQ0, 32); memcpy(capT, j->capT0, 32); memcpy(need, j->need0, 32);
        memcpy(needP, j->needP0, 32); memcpy(needQ, j->needQ0, 32);
        fullP = fullQ = needMask = needPMask = needQMask = 0; sumNeed = 0;
        for (int v = 0; v < m; v++) {
            fixMasks(v);
            if (need[v] > 0) { needMask |= 1u << v; sumNeed += need[v]; }
            if (needP[v] > 0) needPMask |= 1u << v;
            if (needQ[v] > 0) needQMask |= 1u << v;
        }
        arcs = j->eJ + a + b; kc[0] = kc[1] = 0; U[0][0] = U[1][0] = 0; XB[0] = 0; arcBound = (MAXARCS < 100000);
        // ORDER OF THE CHOICES (affects only the running time, both orders are complete): with degree needs the most
        // constrained requirement of either side is branched on ("dlx"); without needs side A is completed first.
        afirst = opt.order == 2 || (opt.order == 0 && sumNeed == 0);
        u32 mc, mcP, mcQ;
        if (!needsOK(a + b, mc, mcP, mcQ)) return false;
        if (arcs + arcLB(a, b, 0, 0) > MAXARCS) return false;        // PRUNE: arc budget
        u32 uP[2] = {0, 0}, uQ[2] = {0, 0};
        for (int s = 0; s < 2; s++) {
            const CList& S = s == 0 ? j->LA0 : j->LB0; CList& D = L[s][0]; D.n = 0; D.cap(S.n);
            if (sz[s] > 0) for (size_t p = 0; p < S.n; p++) {
                const u32 P = S.P[p], Q = S.Q[p], ee = P | Q;
                if ((ee & mc) != mc || (P & mcP) != mcP || (Q & mcQ) != mcQ) continue;      // PRUNE: vertices that must be in every cone
                if (arcBound && arcCandBad(ee, s == 0 ? a - 1 : a, s == 0 ? b : b - 1, 0, 0, s == 0)) continue;   // PRUNE: arc budget
                D.P[D.n] = P; D.Q[D.n] = Q; D.M[D.n] = 0; D.n++; uP[s] |= P; uQ[s] |= Q;
            }
            LUP[s][0] = uP[s]; LUQ[s][0] = uQ[s];
        }
        if (opt.stats) {
            #pragma omp atomic
            gConesA += (long)L[0][0].n;
            #pragma omp atomic
            gConesB += (long)L[1][0].n;
        }
        // PRUNE (C3 with S = A, resp. S = B): the cones of a side lie in the union of its candidates
        if (al[full & ~(uP[0] | uQ[0])] > tS[0] || al[full & ~(uP[1] | uQ[1])] > tS[1]) return false;
        if (!lookNeeds(a, uP[0], uQ[0], b, uP[1], uQ[1])) return false;
        return true;
    }

    // PRUNE (C3) at the moment the vertex v = (s, idx) with cone ce is chosen: every set T of earlier vertices of side s
    // together with v and any set To of chosen opposite vertices that are CERTAINLY non-adjacent (no arc possible, sn[])
    // to v and to all of T is independent in every completion:  alpha(J - cones) <= q-1-(|T|+1+|To|).
    inline bool selCheck(int s, int idx, u32 ce) const {
        const int o = 1 - s; const u32 bk = 1u << idx;
        for (u32 T = 0; T < bk; T++) {
            u32 allowed = sn[s][idx];
            for (u32 x = T; x && allowed; x &= x - 1) allowed &= sn[s][CTZ(x)];
            if (!allowed) continue;
            const u32 base = U[s][T] | ce; const int th = q - 2 - PC(T);
            for (u32 To = allowed; To; To = (To - 1) & allowed) if ((int)al[full & ~(base | U[o][To])] > th - PC(To)) return false;
        }
        return true;
    }

    // ------------------------------------------------------------------ main recursion: choose the next new vertex
    void rec(int d, long only) {
        if (stopFlag.load(memory_order_relaxed)) return;
        const int rr[2] = {a - kc[0], b - kc[1]};
        if (rr[0] == 0 && rr[1] == 0) {
            if (d == 0 && countOnly) { rootBranches = 1; return; }
            leaves++; arcPhase(); return;
        }
        nodes++;
        const CList* Ls[2] = {&L[0][d], &L[1][d]};
        const bool lockA = afirst && rr[0] > 0;      // --order afirst: only A-vertices are chosen while A is incomplete
        Counter cnt[2];
        for (int s = 0; s < 2; s++) if (rr[s] > 0 && !(lockA && s == 1)) cnt[s].count(*Ls[s], m);
        // ---- choose the requirement that defines the branch set (the one met by the fewest candidates)
        u32 IP[2] = {0, 0}, IQ[2] = {0, 0}; bool brAll[2] = {false, false}; long best = LONG_MAX;
        auto offer = [&](long est, u32 ipA, u32 iqA, u32 ipB, u32 iqB) { if (est < best) { best = est; IP[0] = ipA; IQ[0] = iqA; IP[1] = ipB; IQ[1] = iqB; } };
        for (int s = 0; s < 2; s++) if (rr[s] > 0 && !(lockA && s == 1)) {
            // (C3 with S = side s): alpha(J - U(side s)) <= tS[s], so every independent (tS[s]+1)-set of the vertices not
            // yet covered by side s must be met by a future cone of side s
            const u32 Z = full & ~U[s][(1u << kc[s]) - 1];
            if (al[Z] > tS[s]) { u32 I; long est; if (greedyIndep(cnt[s], Z, tS[s] + 1, I, est)) offer(est, s == 0 ? I : 0, s == 0 ? I : 0, s == 1 ? I : 0, s == 1 ? I : 0); }
        }
        // a J-vertex that still needs memberships must be in a future cone; if it needs more than the other side has
        // vertices left, it must be in a future cone of this side
        for (u32 x = needMask | needPMask | needQMask; x; x &= x - 1) {
            const int j = CTZ(x); const u32 bj = 1u << j;
            for (int typ = 0; typ < 3; typ++) {       // 0: any side of the cone, 1: P-side, 2: Q-side
                const int nd = typ == 0 ? need[j] : typ == 1 ? needP[j] : needQ[j];
                if (nd <= 0) continue;
                const u32 ip = typ == 2 ? 0 : bj, iq = typ == 1 ? 0 : bj;
                const long eA = rr[0] > 0 ? (typ == 0 ? cnt[0].c(j) : typ == 1 ? cnt[0].cP(j) : cnt[0].cQ(j)) : 0;
                const long eB = rr[1] > 0 ? (typ == 0 ? cnt[1].c(j) : typ == 1 ? cnt[1].cP(j) : cnt[1].cQ(j)) : 0;
                const bool onlyA = nd > rr[1], onlyB = nd > rr[0];
                if (onlyA) offer(eA, ip, iq, 0, 0);
                if (onlyB && !lockA) offer(eB, 0, 0, ip, iq);
                if (!onlyA && !onlyB && !lockA) offer(eA + eB, rr[0] > 0 ? ip : 0, rr[0] > 0 ? iq : 0, rr[1] > 0 ? ip : 0, rr[1] > 0 ? iq : 0);
            }
        }
        if (best == LONG_MAX) {                        // no requirement: branch on a whole list
            const int s = (rr[0] > 0 && (lockA || rr[1] == 0 || Ls[0]->n <= Ls[1]->n)) ? 0 : 1;
            brAll[s] = true;
        }
        // PROBES.  A child is dead if the cones still available afterwards cannot cover what must be covered.  To detect
        // this without filtering the whole lists, the candidates meeting a few "weak" vertices W are filtered first;
        // (union of the other candidates of this node) + (union of the surviving W-candidates) is a superset of the
        // union of the child's list, so a failed cover/need test on it is a valid reason to discard the child.
        // The probe lists are built lazily, when the first child of this node reaches the corresponding test.
        for (int s = 0; s < 2; s++) PR[s][d].state = (rr[s] > 0 && Ls[s]->n >= PROBE_MIN) ? -1 : 0;
        stN[d]++; stL[d][0] += rr[0] > 0 ? Ls[0]->n : 0; stL[d][1] += rr[1] > 0 ? Ls[1]->n : 0;

        long ord = -1;
        for (int s = 0; s < 2; s++) {
            if (rr[s] == 0 || !(brAll[s] || IP[s] || IQ[s])) continue;
            const int o = 1 - s;
            for (size_t i = 0; i < Ls[s]->n; i++) {
                const u32 cP = Ls[s]->P[i], cQ = Ls[s]->Q[i], cM = Ls[s]->M[i];
                if (!brAll[s] && !((cP & IP[s]) | (cQ & IQ[s]))) continue;          // not in the branch set
                ord++;
                if (d == 0) { if (countOnly) continue; if (only >= 0 && ord != only) continue; }
                stCh[d][s]++;
                // ================= child: the cone (cP,cQ) becomes the vertex v = (s, idx)
                const int idx = kc[s]; const u32 bk = 1u << idx, lowO = (1u << kc[o]) - 1;
                const u32 ce = cP | cQ; const int pc = PC(ce);
                const u32 arcv = cM & 0xFFFF & lowO, nonv = (cM >> 16) & lowO;
                // A-B arcs at v: outdeg(x) = |P_x| + #arcs <= q-1 (x in A), indeg(y) = |Q_y| + #arcs <= q-1 (y in B), deg <= D1
                const int fc = min(q - 1 - PC(s == 0 ? cP : cQ), D1 - 1 - pc);
                bool ok = true;
                for (int u = 0; u < kc[o]; u++) {
                    if (arcv >> u & 1) poss[o][u]++; else sn[o][u] |= bk;
                    if (!(nonv >> u & 1)) forc[o][u]++;
                    if (forc[o][u] > fcap[o][u]) ok = false;                         // PRUNE: more unavoidable arcs at u than its degree caps allow
                    if (1 + csz[o][u] + min(fcap[o][u], poss[o][u] + rr[s] - 1) < D0) ok = false;   // PRUNE: deg(u) >= D0 unreachable
                }
                // the same two conditions for v itself (already ensured by the list filters)
                if (PC(~nonv & lowO) > fc || 1 + pc + min(fc, PC(arcv) + rr[o]) < D0) ok = false;
                CP[s][idx] = cP; CQ[s][idx] = cQ; csz[s][idx] = pc; fcap[s][idx] = fc; needF[s][idx] = D0 - 1 - pc;
                poss[s][idx] = PC(arcv); forc[s][idx] = PC(~nonv & lowO); sn[s][idx] = ~arcv & lowO;
                arcM[s][idx] = arcv; nonM[s][idx] = nonv; kOat[s][idx] = kc[o];
                apply(cP, cQ); arcs += pc;
                for (u32 T = 0; T < bk; T++) U[s][T | bk] = U[s][T] | ce;
                kc[s]++;
                const int nr[2] = {rr[0] - (s == 0), rr[1] - (s == 1)};
                u32 mc = 0, mcP = 0, mcQ = 0;
                const long fA = fSide(0), fB = fSide(1);
                if (ok && !needsOK(nr[0] + nr[1], mc, mcP, mcQ)) ok = false;
                if (ok && arcs + arcLB(nr[0], nr[1], fA, fB) > MAXARCS) ok = false;   // PRUNE: arc budget
                // (C3 with S = side s) when the side is complete; already ensured by the list invariant
                if (ok && nr[s] == 0 && al[full & ~U[s][2 * bk - 1]] > tS[s]) ok = false;
                if (ok && !selCheck(s, idx, ce)) ok = false;
                if (!ok) stK[d][0]++;
                u32 uP[2] = {0, 0}, uQ[2] = {0, 0}; bool done[2] = {false, false};
                if (ok) {
                    // filter the shorter list first
                    int order[2] = {s, o};
                    if (nr[s] > 0 && nr[o] > 0 && Ls[o]->n < Ls[s]->n) { order[0] = o; order[1] = s; }
                    for (int w = 0; w < 2 && ok; w++) {
                        const int t = order[w]; const int t2 = 1 - t;
                        if (nr[t] == 0) { done[t] = true; continue; }
                        FiltCtx fx;
                        if (t == s) { fx.iExcl = i; fx.brAll = brAll[s]; fx.IP = IP[s]; fx.IQ = IQ[s]; }
                        else if (s == 1) { fx.iExcl = Ls[0]->n; fx.brAll = brAll[0]; fx.IP = IP[0]; fx.IQ = IQ[0]; }   // all A-members precede v in Br
                        else fx.iExcl = 0;                                                                         // B-members come after v
                        fx.mc = mc; fx.mcP = mcP; fx.mcQ = mcQ;
                        fx.oA = nr[0] - (t == 0); fx.oB = nr[1] - (t == 1); fx.fA = fA; fx.fB = fB; fx.candA = (t == 0);
                        fx.U = U[s]; fx.bk = bk; fx.cP = cP; fx.cQ = cQ; fx.ce = ce; fx.r1 = nr[s]; fx.vCanArc = fc >= 1; fx.candIsB = (t == 1);
                        const u32 Ut = U[t][(1u << kc[t]) - 1];
                        const bool same = (t == s);
                        // upper bounds for the unions of the other list (exact if it has been filtered already)
                        const u32 oP = nr[t2] == 0 ? 0 : done[t2] ? uP[t2] : LUP[t2][d], oQ = nr[t2] == 0 ? 0 : done[t2] ? uQ[t2] : LUQ[t2][d];
                        Probe& pr = PR[t][d];
                        if (pr.state < 0 && !cnt[t].valid) cnt[t].count(*Ls[t], m);
                        if (pr.state < 0) buildProbe(pr, *Ls[t], cnt[t], full & ~U[t][(1u << (kc[t] - (t == s))) - 1] & ~(IP[t] | IQ[t]));
                        if (pr.state > 0) {
                            u32 xP = pr.restP, xQ = pr.restQ;
                            filter(fx, same, pr.sub, pr.pos.data(), nullptr, xP, xQ);
                            // PRUNE (C3 with S = side t) / needs, on supersets of the unions of the child's lists
                            if (al[full & ~(Ut | xP | xQ)] > tS[t] || !(t == 0 ? lookNeeds(nr[0], xP, xQ, nr[1], oP, oQ) : lookNeeds(nr[0], oP, oQ, nr[1], xP, xQ))) { ok = false; stK[d][1]++; break; }
                        }
                        const size_t cntS = filter(fx, same, *Ls[t], nullptr, &L[t][d + 1], uP[t], uQ[t]);
                        done[t] = true;
                        if (cntS == 0) { ok = false; stK[d][2]++; break; }                // PRUNE: no cone left for a further vertex of side t
                        // PRUNE (C3 with S = side t): its cones lie in U(chosen) + (union of the list); and the needs
                        if (al[full & ~(Ut | uP[t] | uQ[t])] > tS[t] || !(t == 0 ? lookNeeds(nr[0], uP[0], uQ[0], nr[1], oP, oQ) : lookNeeds(nr[0], oP, oQ, nr[1], uP[1], uQ[1]))) { ok = false; stK[d][3]++; break; }
                    }
                }
                if (ok) {
                    stK[d][4]++;
                    for (int t = 0; t < 2; t++) { LUP[t][d + 1] = uP[t]; LUQ[t][d + 1] = uQ[t]; }
                    rec(d + 1, -1);
                }
                // ================= undo
                kc[s]--; arcs -= pc; undo(cP, cQ);
                for (int u = 0; u < kc[o]; u++) {
                    if (arcv >> u & 1) poss[o][u]--; else sn[o][u] &= ~bk;
                    if (!(nonv >> u & 1)) forc[o][u]--;
                }
                if (stopFlag.load(memory_order_relaxed)) return;
            }
        }
        if (d == 0) rootBranches = ord + 1;
    }

    // ------------------------------------------------------------------ final phase: the arcs between A and B
    // (C3) for all independent sets whose last B-vertex is y_k (cone ce, in-neighbours Fy in A)
    inline bool indepCheck(int k, u32 ce, u32 Fy) const {
        const u32 nb_ = 1u << k;
        for (u32 TB = 0; TB < nb_; TB++) {
            const u32 base = U[1][TB] | ce, allowed = allA & ~(XB[TB] | Fy);
            const int th = q - 2 - PC(TB);
            for (u32 TA = allowed;; TA = (TA - 1) & allowed) {
                if ((int)al[full & ~(base | U[0][TA])] > th - PC(TA)) return false;
                if (!TA) break;
            }
        }
        return true;
    }
    void arcPhase() {
        if (needMask | needPMask | needQMask) return;                // some J-vertex violates a degree lower bound
        // (C3) inside A and inside B (all subsets), exactly; ensured by the list filters, re-checked here
        for (int s = 0; s < 2; s++) for (u32 T = 1; T < (1u << sz[s]); T++) if ((int)al[full & ~U[s][T]] > q - 1 - PC(T)) return;
        for (int j = 0; j < b; j++) {
            arcB[j] = nonB[j] = 0;
            for (int i = 0; i < a; i++) {
                // the flags of the pair (x_i, y_j) were computed when the later of the two vertices was a candidate
                const bool viaA = j < kOat[0][i];
                const bool ar = viaA ? (arcM[0][i] >> j & 1) : (arcM[1][j] >> i & 1);
                const bool no = viaA ? (nonM[0][i] >> j & 1) : (nonM[1][j] >> i & 1);
                if (ar) arcB[j] |= 1u << i;
                if (no) nonB[j] |= 1u << i;
            }
        }
        for (int i = 0; i < a; i++) { outCap[i] = fcap[0][i]; needArc[i] = needF[0][i]; }
        recF(0, 0);
    }
    void recF(int k, long nF) {
        if (stopFlag.load(memory_order_relaxed)) return;
        if (k == b) { emit(nF); return; }
        const int r = b - k;
        // every x in A still needs needArc[x] out-arcs to the r remaining B-vertices
        u32 mustArc = 0, fullOut = 0; long nas = 0;
        for (int i = 0; i < a; i++) {
            if (needArc[i] > 0) {
                if (needArc[i] > r || needArc[i] > outCap[i]) return;     // deg(x) >= D0 unreachable (one arc per remaining y; outdeg/deg caps)
                if (needArc[i] == r) mustArc |= 1u << i;                  // x -> y forced for all remaining y
                nas += needArc[i];
            }
            if (outCap[i] <= 0) fullOut |= 1u << i;
        }
        if (arcs + nF + nas > MAXARCS) return;                            // arc budget
        const u32 ce = CP[1][k] | CQ[1][k];
        const int inCap = fcap[1][k];                                     // indeg(y) <= q-1, deg(y) <= D1
        const u32 arcable = arcB[k] & allA & ~fullOut;                    // x with (C2) for the arc x->y and spare out-degree
        const u32 forced = (allA & ~nonB[k]) | mustArc;                   // x that cannot be non-adjacent to y ((C3) for {x,y}) or needs the arc
        if (forced & ~arcable) return;
        const int minF = max(PC(forced), needF[1][k]);                    // deg(y) >= D0
        if (minF > inCap || minF > PC(arcable)) return;
        const u32 freeM = arcable & ~forced, bk = 1u << k;
        for (u32 sub = freeM;; sub = (sub - 1) & freeM) {
            const u32 Fy = forced | sub; const int nf = PC(Fy);
            if (nf >= minF && nf <= inCap && arcs + nF + nf <= MAXARCS && indepCheck(k, ce, Fy)) {
                for (u32 x = Fy; x; x &= x - 1) { int i2 = CTZ(x); outCap[i2]--; needArc[i2]--; }
                FB[k] = Fy;
                for (u32 T = 0; T < bk; T++) XB[T | bk] = XB[T] | Fy;
                recF(k + 1, nF + nf);
                for (u32 x = Fy; x; x &= x - 1) { int i2 = CTZ(x); outCap[i2]++; needArc[i2]++; }
            }
            if (!sub) break;
        }
    }
    void emit(long nF) {
        for (int i = 0; i < a; i++) if (needArc[i] > 0) return;       // some A-vertex has degree < D0
        if (arcs + nF > MAXARCS) return;
        OG h; const int M = m + a + b + 1; h.N = M; const int w = M - 1;
        for (int v = 0; v < m; v++) { u32 o = J->out[v]; while (o) { int t = CTZ(o); o &= o - 1; h.addArc(v, t); } }
        for (int i = 0; i < a; i++) {
            int x = m + i; h.addArc(w, x);
            for (u32 p = CP[0][i]; p; p &= p - 1) h.addArc(x, CTZ(p));
            for (u32 p = CQ[0][i]; p; p &= p - 1) h.addArc(CTZ(p), x);
        }
        for (int i = 0; i < b; i++) {
            int y = m + a + i; h.addArc(y, w);
            for (u32 p = CP[1][i]; p; p &= p - 1) h.addArc(y, CTZ(p));
            for (u32 p = CQ[1][i]; p; p &= p - 1) h.addArc(CTZ(p), y);
            for (u32 p = FB[i]; p; p &= p - 1) h.addArc(m + CTZ(p), y);
        }
        if (transposed) for (int v = 0; v < M; v++) swap(h.out[v], h.in[v]);
        raw++;
        if (opt.checkRaw) {
            bool good = h.valid(q) && h.arcs() == arcs + nF;
            for (int v = 0; v < M && good; v++) { int dg = PC(h.out[v] | h.in[v]); if (dg < D0 || dg > D1) good = false; }
            if (!good) { fprintf(stderr, "INTERNAL ERROR: invalid raw solution %s\n", h.arcStr().c_str()); abort(); }
        }
        const OG cg = canonical(h);
        if (RS[M]->insert(cg.out)) {
            // memory guard: never truncate silently -- the run is aborted with an error (exit code 5)
            if (nStored.fetch_add(1, memory_order_relaxed) + 1 > opt.maxResults) { overflow.store(true); stopFlag.store(true); }
        }
        if (opt.exists) stopFlag.store(true);
    }
    void run(long only) { rec(0, only); }
};

// ---------------------------------------------------------------------------------------------- main
struct Ref { const u32* p; int W; };
static string refHex(const Ref& r) {       // same text as OG::hex(): 8 lower-case hex digits per row
    static const char* hx = "0123456789abcdef"; string s((size_t)8 * r.W, '0');
    for (int i = 0; i < r.W; i++) for (int k = 0; k < 8; k++) s[8 * i + k] = hx[(r.p[i] >> (28 - 4 * k)) & 15];
    return s;
}
static OG refOG(const Ref& r) {
    OG g; g.N = r.W;
    for (int v = 0; v < g.N; v++) { u32 o = r.p[v]; g.out[v] = o; while (o) { int t = CTZ(o); o &= o - 1; g.in[t] |= 1u << v; } }
    return g;
}
static void addStats(const Search& se) {
    #pragma omp critical
    {
        gLeaves += se.leaves;
        for (int d = 0; d < MAXD; d++) { gN[d] += se.stN[d]; for (int e = 0; e < 2; e++) { gL[d][e] += se.stL[d][e]; gCh[d][e] += se.stCh[d][e]; } for (int e = 0; e < 6; e++) gK[d][e] += se.stK[d][e]; }
    }
}

int main(int argc, char** argv) {
    vector<string> pos;
    const char* usage = "usage: glue q a b <catalogue> [--mindeg-apex] [--maxdeg-apex] [--mindeg d] [--maxdeg D] [--maxarcs K] [--exists]\n"
                        "            [--threads T] [--out file] [--from i] [--count n] [--max-results N] [--progress S] [--order auto|dlx|afirst] [--scalar]\n"
                        "            [--no-swap] [--check-raw] [--stats]\n";
    for (int i = 1; i < argc; i++) {
        string s = argv[i];
        auto nextArg = [&]() -> const char* { if (i + 1 >= argc) { fprintf(stderr, "missing value after %s\n", s.c_str()); exit(2); } return argv[++i]; };
        if (s == "--mindeg-apex") opt.mindegApex = true;
        else if (s == "--maxdeg-apex") opt.maxdegApex = true;
        else if (s == "--mindeg") opt.mindeg = atoi(nextArg());
        else if (s == "--maxdeg") opt.maxdeg = atoi(nextArg());
        else if (s == "--maxarcs") opt.maxarcs = atoi(nextArg());
        else if (s == "--exists") opt.exists = true;
        else if (s == "--threads") opt.threads = atoi(nextArg());
        else if (s == "--from") opt.from = atol(nextArg());
        else if (s == "--count") opt.count = atol(nextArg());
        else if (s == "--max-results") opt.maxResults = atol(nextArg());
        else if (s == "--progress") opt.progress = atoi(nextArg());
        else if (s == "--no-swap") opt.noswap = true;
        else if (s == "--check-raw") opt.checkRaw = true;
        else if (s == "--stats") opt.stats = true;
        else if (s == "--scalar") opt.scalar = true;
        else if (s == "--order") { string v = nextArg(); if (v == "auto") opt.order = 0; else if (v == "dlx") opt.order = 1; else if (v == "afirst") opt.order = 2; else { fprintf(stderr, "unknown order %s\n", v.c_str()); return 2; } }
        else if (s == "--out") opt.out = nextArg();
        else if (s.size() > 2 && s[0] == '-' && s[1] == '-') { fprintf(stderr, "unknown option %s\n%s", s.c_str(), usage); return 2; }
        else pos.push_back(s);
    }
    if (pos.size() != 4) { fputs(usage, stderr); return 2; }
    opt.q = atoi(pos[0].c_str()); opt.a = atoi(pos[1].c_str()); opt.b = atoi(pos[2].c_str()); opt.cat = pos[3];
    if (opt.q < 2 || opt.q > 9 || opt.a < 0 || opt.b < 0) { fprintf(stderr, "need 2 <= q <= 9, a,b >= 0\n"); return 2; }
    if (opt.threads > 0) omp_set_num_threads(opt.threads);
    const int nth = omp_get_max_threads();
    double t0 = omp_get_wtime();

    q = opt.q; a = opt.a; b = opt.b;
    transposed = (!opt.noswap && b > a);
    if (transposed) swap(a, b);
    D0 = max(opt.mindeg, opt.mindegApex ? a + b : 0);
    D1 = min(min(opt.maxdeg, opt.maxdegApex ? a + b : 1000), 2 * q - 2);      // deg = in + out <= 2(q-1) in a free(q) graph
    MAXARCS = opt.maxarcs;
    useVec = GLUE_AVX512 && !opt.scalar;

    // catalogue
    vector<string> lines;
    {
        ifstream f(opt.cat);
        if (!f) { fprintf(stderr, "cannot open %s\n", opt.cat.c_str()); return 2; }
        string s; long idx = 0;
        while (getline(f, s)) {
            while (!s.empty() && isspace((unsigned char)s.back())) s.pop_back();
            size_t st = 0; while (st < s.size() && isspace((unsigned char)s[st])) st++;
            s = s.substr(st);
            if (s.empty() || s[0] == '#') continue;
            if (idx >= opt.from && (opt.count < 0 || idx < opt.from + opt.count)) lines.push_back(s);
            idx++;
        }
    }
    const long nJ = (long)lines.size();
    auto parse = [&](const string& s, OG& g) -> bool {
        if (s == "EMPTY" || s == "-") { g = OG(); g.N = 0; return true; }
        if (s.size() % 8 != 0) return false;
        for (char ch : s) if (!isxdigit((unsigned char)ch)) return false;
        int mm = (int)s.size() / 8; if (mm > 31) return false;
        g = OG::fromHex(mm, s);
        if (transposed) for (int v = 0; v < mm; v++) swap(g.out[v], g.in[v]);
        return true;
    };

    for (const string& s : lines) {          // result stores for all orders M that can occur
        const int mm = (s == "EMPTY" || s == "-") ? 0 : (int)s.size() / 8; const int M = mm + a + b + 1;
        if (M >= 1 && M <= 32 && !RS[M]) RS[M] = new ResultSet(M);
    }
    long nInvalid = 0, nRejected = 0, nBad = 0, nodes = 0, raw = 0, nTooBig = 0;
    // A and B are independent sets (see header): more than q-1 vertices on a side is impossible.
    // The apex itself must respect the degree window.
    const bool trivialNone = (a > q - 1 || b > q - 1 || a + b < D0 || a + b > D1 || a > 8 || b > 8);

    if (!trivialNone) {
        // many J: one J per task; few J: the root branches of each J are distributed over the threads
        const bool perJ = nJ >= 32L * nth || nth == 1;
        if (perJ) {
            #pragma omp parallel reduction(+ : nInvalid, nRejected, nBad, nodes, raw, nTooBig)
            {
                JData jd; Search se; double tLast = omp_get_wtime();
                #pragma omp for schedule(dynamic, 1)
                for (long i = 0; i < nJ; i++) {
                    if (stopFlag.load(memory_order_relaxed)) continue;
                    if (opt.progress > 0 && omp_get_thread_num() == 0 && omp_get_wtime() - tLast >= opt.progress) {
                        tLast = omp_get_wtime();
                        fprintf(stderr, "progress: J index %ld of %ld reached, %ld distinct H so far, %.0f s\n", i, nJ, nStored.load(), tLast - t0);
                    }
                    OG g; if (!parse(lines[i], g)) { nBad++; continue; }
                    if (g.N + a + b + 1 > 32 || g.N > 28) { nTooBig++; continue; }
                    int rc = jd.build(g);
                    if (rc == 2) { nInvalid++; continue; }
                    if (rc == 1) { nRejected++; continue; }
                    if (se.init(&jd)) se.run(-1);
                }
                nodes += se.nodes; raw += se.raw;
                if (opt.stats) addStats(se);
            }
        } else {
            // few J: parallelise over the root branches of each J
            for (long i = 0; i < nJ && !stopFlag.load(); i++) {
                OG g; if (!parse(lines[i], g)) { nBad++; continue; }
                if (g.N + a + b + 1 > 32 || g.N > 28) { nTooBig++; continue; }
                JData jd; int rc = jd.build(g);
                if (rc == 2) { nInvalid++; continue; }
                if (rc == 1) { nRejected++; continue; }
                long nroot = 0;
                { Search se; if (!se.init(&jd)) continue; se.countOnly = true; se.run(-1); nroot = se.rootBranches; }
                #pragma omp parallel reduction(+ : nodes, raw)
                {
                    Search se;
                    #pragma omp for schedule(dynamic, 1)
                    for (long rbi = 0; rbi < nroot; rbi++) {
                        if (stopFlag.load(memory_order_relaxed)) continue;
                        if (se.init(&jd)) se.run(rbi);
                    }
                    nodes += se.nodes; raw += se.raw;
                    if (opt.stats) addStats(se);
                }
            }
        }
    }
    if (overflow.load()) {
        fprintf(stderr, "ERROR: more than %ld results stored (memory guard); INCOMPLETE run aborted, no output written. "
                        "Use --max-results N to raise the limit, or --from/--count to split the catalogue.\n", opt.maxResults);
        return 5;
    }
    const double tSearch = omp_get_wtime() - t0;
    // collect, sort (order of the hex codes), verify
    vector<Ref> all;
    for (int M = 1; M <= 32; M++) if (RS[M]) for (auto& sd : RS[M]->sh) for (size_t i = 0; i < sd.cnt; i++) all.push_back({&sd.data[i * M], M});
    __gnu_parallel::sort(all.begin(), all.end(), [](const Ref& x, const Ref& y) {
        const int w = min(x.W, y.W);
        for (int i = 0; i < w; i++) if (x.p[i] != y.p[i]) return x.p[i] < y.p[i];
        return x.W < y.W; });
    const double tMerge = omp_get_wtime() - t0;
    long minE = LONG_MAX, maxE = -1, bad = 0;
    #pragma omp parallel for schedule(dynamic, 64) reduction(min : minE) reduction(max : maxE) reduction(+ : bad)
    for (size_t i = 0; i < all.size(); i++) {
        OG g = refOG(all[i]);
        long e = g.arcs(); minE = min(minE, e); maxE = max(maxE, e);
        // independent re-verification of every distinct output with og.hpp (oriented, TT3-free, alpha < q) + options
        bool good = g.valid(opt.q) && e <= MAXARCS;
        for (int v = 0; v < g.N && good; v++) { int dg = PC(g.out[v] | g.in[v]); if (dg < D0 || dg > D1) good = false; }
        if (i > 0 && all[i - 1].W == all[i].W && !memcmp(all[i - 1].p, all[i].p, sizeof(u32) * all[i].W)) good = false;   // duplicates are impossible
        if (!good) bad++;
    }
    const double tVerify = omp_get_wtime() - t0;
    if (bad) { fprintf(stderr, "INTERNAL ERROR: %ld outputs failed verification\n", bad); return 3; }
    if (!opt.out.empty()) {
        FILE* f = fopen(opt.out.c_str(), "w");
        if (!f) { fprintf(stderr, "cannot write %s\n", opt.out.c_str()); return 2; }
        string buf; buf.reserve(1 << 20);
        for (auto& r : all) { buf += refHex(r); buf += '\n'; if (buf.size() > (1u << 20) - 512) { fwrite(buf.data(), 1, buf.size(), f); buf.clear(); } }
        fwrite(buf.data(), 1, buf.size(), f);
        if (fclose(f) != 0) { fprintf(stderr, "error while writing %s\n", opt.out.c_str()); return 2; }
    }
    if (opt.exists && !all.empty()) { OG g = refOG(all[0]); printf("FOUND %s\nFOUND_ARCS %s\n", refHex(all[0]).c_str(), g.arcStr().c_str()); }
    if (nBad) fprintf(stderr, "WARNING: %ld unparsable catalogue lines\n", nBad);
    if (nTooBig) fprintf(stderr, "WARNING: %ld graphs J too large (need m <= 28 and 1+a+b+m <= 32)\n", nTooBig);
    if (opt.stats) {
        printf("stats: time: search %.2fs, sort %.2fs, verify %.2fs, write %.2fs\n", tSearch, tMerge - tSearch, tVerify - tMerge, omp_get_wtime() - t0 - tVerify);
        printf("stats: nodes=%ld coneAssignments=%ld raw=%ld rejectedByOptions=%ld conesA=%ld conesB=%ld vec=%d order=%s\n", nodes, gLeaves, raw, nRejected, gConesA, gConesB, (int)useVec, opt.order == 0 ? "auto" : opt.order == 1 ? "dlx" : "afirst");
        for (int d = 0; d < MAXD; d++) if (gN[d])
            printf("stats: depth %2d: nodes=%ld avgListA=%.1f avgListB=%.1f childrenA=%ld childrenB=%ld | killed: early=%ld probe=%ld empty=%ld cover/needs=%ld | alive=%ld\n",
                   d, gN[d], (double)gL[d][0] / gN[d], (double)gL[d][1] / gN[d], gCh[d][0], gCh[d][1], gK[d][0], gK[d][1], gK[d][2], gK[d][3], gK[d][4]);
    }
    printf("q=%d a=%d b=%d J=%ld invalidJ=%ld badlines=%ld distinctH=%zu minarcs=%ld maxarcs=%ld time=%.2fs threads=%d%s%s\n",
           opt.q, opt.a, opt.b, nJ, nInvalid, nBad + nTooBig, all.size(), all.empty() ? -1 : minE, all.empty() ? -1 : maxE,
           omp_get_wtime() - t0, nth, opt.exists ? (all.empty() ? " exists=NO" : " exists=YES") : "", stopFlag.load() ? " (stopped early)" : "");
    return (nBad + nTooBig) ? 4 : 0;
}
