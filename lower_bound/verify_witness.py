#!/usr/bin/env python3
"""
Verify the lower bound k(6,3) >= 30 by brute force.

k(6,3) is the least k such that every oriented graph on k vertices contains a transitive triangle (three vertices
s, m, t with arcs s->m, m->t, s->t) or an independent set of 6 vertices (6 vertices, no arc between any two).
One oriented graph on 29 vertices with neither therefore proves k(6,3) >= 30.  This script checks the graph in
witness29.txt with the Python standard library only, by exhaustive enumeration:

  1. it is an oriented graph on 29 vertices: no loops, no arc listed twice, never both i->j and j->i;
  2. it has no transitive triangle: all 29*28*27 = 21,924 ordered triples (s, m, t) are tried;
  3. it has no independent 6-set: all C(29,6) = 475,020 sets of 6 vertices are tried;
  4. witness29_adjacency.txt and witness29.hex describe the same graph.

It also reports the largest independent sets (size 5) and the degrees.  Run:  python3 verify_witness.py
"""
import itertools
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def read_arcs(path):
    n, arcs = None, []
    for line in open(path):
        line = line.split('#')[0].strip()
        if not line:
            continue
        a, b = map(int, line.split())
        if n is None:
            n, m = a, b          # header line: number of vertices, number of arcs
        else:
            arcs.append((a, b))
    assert len(arcs) == m, f'header says {m} arcs, file has {len(arcs)}'
    return n, arcs


def main():
    n, arcs = read_arcs(os.path.join(HERE, 'witness29.txt'))
    print(f'witness29.txt: {n} vertices, {len(arcs)} arcs')
    ok = True

    # 1. oriented graph
    arc = [[False] * n for _ in range(n)]
    for i, j in arcs:
        if not (0 <= i < n and 0 <= j < n):
            print(f'  FAIL vertex out of range in arc {i}->{j}'); ok = False; continue
        if i == j:
            print(f'  FAIL loop at {i}'); ok = False
        if arc[i][j]:
            print(f'  FAIL arc {i}->{j} listed twice'); ok = False
        arc[i][j] = True
    for i in range(n):
        for j in range(i + 1, n):
            if arc[i][j] and arc[j][i]:
                print(f'  FAIL both {i}->{j} and {j}->{i}'); ok = False
    adjacent = [[arc[i][j] or arc[j][i] for j in range(n)] for i in range(n)]
    print('  1. oriented graph (no loops, no repeated arcs, no 2-cycles) ............ ' + ('ok' if ok else 'FAIL'))

    # 2. no transitive triangle
    tt = [(s, m, t) for s, m, t in itertools.permutations(range(n), 3) if arc[s][m] and arc[m][t] and arc[s][t]]
    print(f'  2. transitive triangles s->m, m->t, s->t among {n * (n - 1) * (n - 2)} ordered triples: {len(tt)}'
          + (' ........ ok' if not tt else ' ........ FAIL, e.g. ' + str(tt[0])))
    ok &= not tt

    # 3. no independent set of 6 vertices
    def independent(S):
        return not any(adjacent[a][b] for a, b in itertools.combinations(S, 2))

    ind6 = sum(1 for S in itertools.combinations(range(n), 6) if independent(S))
    print(f'  3. independent 6-sets among all {math.comb(n, 6)} six-vertex sets: {ind6}'
          + (' ................. ok' if ind6 == 0 else ' ................. FAIL'))
    ok &= ind6 == 0
    ind5 = [S for S in itertools.combinations(range(n), 5) if independent(S)]
    print(f'     (independent 5-sets: {len(ind5)}, e.g. {ind5[0] if ind5 else None}; so the independence number is '
          f'{5 if ind5 else "< 5"})')

    # 4. the other two files
    rows = [l.strip() for l in open(os.path.join(HERE, 'witness29_adjacency.txt')) if l.strip() and l[0] != '#']
    same_matrix = len(rows) == n and all(len(r) == n and all(c in '01' for c in r) for r in rows) \
        and all((rows[i][j] == '1') == arc[i][j] for i in range(n) for j in range(n))
    h = open(os.path.join(HERE, 'witness29.hex')).read().strip()
    same_hex = len(h) == 8 * n and all((int(h[8 * i:8 * i + 8], 16) >> j & 1) == arc[i][j]
                                        for i in range(n) for j in range(n)) \
        and all(int(h[8 * i:8 * i + 8], 16) >> n == 0 for i in range(n))
    print('  4. witness29_adjacency.txt and witness29.hex encode the same graph ...... '
          + ('ok' if same_matrix and same_hex else 'FAIL'))
    ok &= same_matrix and same_hex

    outdeg = [sum(arc[i]) for i in range(n)]
    indeg = [sum(arc[j][i] for j in range(n)) for i in range(n)]
    deg = [outdeg[i] + indeg[i] for i in range(n)]
    print(f'     out-degrees {min(outdeg)}..{max(outdeg)}, in-degrees {min(indeg)}..{max(indeg)}, '
          f'degrees {min(deg)}..{max(deg)}')
    if ok:
        print('VERIFIED: an oriented graph on 29 vertices with no transitive triangle and no independent 6-set, '
              'hence k(6,3) >= 30.')
        return 0
    print('NOT VERIFIED')
    return 1


if __name__ == '__main__':
    sys.exit(main())
