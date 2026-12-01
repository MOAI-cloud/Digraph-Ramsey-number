#!/usr/bin/env python3
"""
Compare the graphs written in the Lean files with the data files of this repository.

  w29 (K63/Witness.lean)  =  lower_bound/witness29.hex, which verify_witness.py compares with witness29.txt
  g14 (K63/Known.lean)    =  upper_bound/data/free4/c_4_14.txt
  z22 (K63/Known.lean)    =  the circulant i -> i+1, i+4, i+10, i+17 on Z_22, isomorphic to the graph of
                             upper_bound/data/free5/c_5_22.txt
  z8, c3 (K63/Known.lean) =  the circulants i -> i+1, i+6 on Z_8 and i -> i+1 on Z_3

It also recomputes from lower_bound/witness29.txt the table of the theorem W29_table of K63/Witness.lean: for each
vertex v, its degree and the number of arcs inside its set of non-neighbours.  In Lean this table is obtained by
evaluating the definitions deg, nonN and arcsIn of K63/Defs.lean, which occur in the hypotheses Lemma4a and Lemma4b.

Uses the Python standard library only.  Run:  python3 lean/check_data.py
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)


def lean_list(path, name):
    """The list of numbers of `def <name> : List ℕ := [...]` in a Lean file."""
    text = open(os.path.join(HERE, path), encoding='utf-8').read()
    m = re.search(r'^def %s : List ℕ :=\s*\[(.*?)\]' % re.escape(name), text, re.S | re.M)
    if m is None:
        sys.exit(f'FAIL {name} not found in {path}')
    return [int(x, 16) for x in re.findall(r'0x[0-9a-fA-F]+', m.group(1))]


def hex_graph(path):
    """A graph in the format of the catalogues: one block of eight hexadecimal digits per vertex."""
    line = open(os.path.join(ROOT, path)).read().split()[0]
    assert len(line) % 8 == 0
    return [int(line[i:i + 8], 16) for i in range(0, len(line), 8)]


def lean_table(path, name):
    """The list of pairs of natural numbers in the statement of the theorem <name>."""
    text = open(os.path.join(HERE, path), encoding='utf-8').read()
    m = re.search(r'^theorem %s :(.*?):= by' % re.escape(name), text, re.S | re.M)
    if m is None:
        sys.exit(f'FAIL {name} not found in {path}')
    return [(int(a), int(b)) for a, b in re.findall(r'\((\d+), (\d+)\)', m.group(1))]


def degree_table(path):
    """For each vertex v of the graph given as an arc list: (degree of v, number of arcs inside I(v))."""
    n, arcs = None, set()
    for line in open(os.path.join(ROOT, path)):
        line = line.split('#')[0].strip()
        if not line:
            continue
        a, b = map(int, line.split())
        if n is None:
            n = a
        else:
            arcs.add((a, b))
    table = []
    for v in range(n):
        degree = sum(1 for u in range(n) if (v, u) in arcs) + sum(1 for u in range(n) if (u, v) in arcs)
        non = [u for u in range(n) if u != v and (u, v) not in arcs and (v, u) not in arcs]
        table.append((degree, sum(1 for a in non for b in non if (a, b) in arcs)))
    return table


def circulant(n, jumps):
    return [sum(1 << ((i + d) % n) for d in jumps) for i in range(n)]


def isomorphic(a, b):
    """Backtracking search for a bijection f with  i -> j in a  iff  f(i) -> f(j) in b."""
    n = len(a)
    if n != len(b):
        return False
    arc_a = [[a[i] >> j & 1 for j in range(n)] for i in range(n)]
    arc_b = [[b[i] >> j & 1 for j in range(n)] for i in range(n)]
    f, used = [], [False] * n

    def extend():
        i = len(f)
        if i == n:
            return True
        for x in range(n):
            if not used[x] and all(arc_a[i][j] == arc_b[x][f[j]] and arc_a[j][i] == arc_b[f[j]][x]
                                   for j in range(i)):
                f.append(x)
                used[x] = True
                if extend():
                    return True
                f.pop()
                used[x] = False
        return False

    return extend()


def main():
    ok = True

    def check(label, cond):
        nonlocal ok
        print(('OK   ' if cond else 'FAIL ') + label)
        ok = ok and cond

    check('w29 in K63/Witness.lean is the graph of lower_bound/witness29.hex',
          lean_list('K63/Witness.lean', 'w29') == hex_graph('lower_bound/witness29.hex'))
    check('W29_table in K63/Witness.lean: degrees and arcs inside the non-neighbourhoods, from witness29.txt',
          lean_table('K63/Witness.lean', 'W29_table') == degree_table('lower_bound/witness29.txt'))
    check('g14 in K63/Known.lean is the graph of upper_bound/data/free4/c_4_14.txt',
          lean_list('K63/Known.lean', 'g14') == hex_graph('upper_bound/data/free4/c_4_14.txt'))
    z22 = lean_list('K63/Known.lean', 'z22')
    check('z22 in K63/Known.lean is the circulant i -> i+1, i+4, i+10, i+17 on Z_22',
          z22 == circulant(22, (1, 4, 10, 17)))
    check('z22 is isomorphic to the graph of upper_bound/data/free5/c_5_22.txt',
          isomorphic(z22, hex_graph('upper_bound/data/free5/c_5_22.txt')))
    check('z8 in K63/Known.lean is the circulant i -> i+1, i+6 on Z_8',
          lean_list('K63/Known.lean', 'z8') == circulant(8, (1, 6)))
    check('c3 in K63/Known.lean is the directed triangle',
          lean_list('K63/Known.lean', 'c3') == circulant(3, (1,)))
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
