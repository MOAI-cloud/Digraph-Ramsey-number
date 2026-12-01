#!/usr/bin/env python3
"""
Check how the working files of this directory relate to the original files of the computation, kept in original/
under their original paths.  The checks (Python standard library only):

  1. copies       every working file copied from an original is byte-identical to it: the sources, the
                  catalogues, the Stage B logs and their driver;
  2. derivations  s20_all.txt is exactly the union of the nine original per-type gluing outputs s20_ab.txt; the
                  original Stage A outputs and the 103 original Stage B output files are empty;
  3. witnesses    lower_bound/witness29.txt is graph 2573 of original/explore/pop29/all29.txt relabelled by the
                  permutation in witness29_provenance.txt; every one of the 2,716 graphs of all29.txt, and the
                  first witness original/method2/g29.txt, is a free(6) graph on 29 vertices;
  4. re-runs      if the step scripts have run (upper_bound/work/), the files they regenerated are byte-identical to
                  the originals, including the free(4) catalogues on 1..11 vertices, which are not included (176 MB)
                  but whose original sha256 are listed below, and the union of the three 22-vertex gluing outputs
                  is the original c_5_22.txt; if upper_bound/build/ exists, the binaries built
                  from the sources are compared with the original ones (identical only with the same compiler and
                  CPU, since the build uses -march=native).

usage:  python3 original/check_originals.py          (exit code 0 when every check passes)
"""
import hashlib
import itertools
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ORIG = os.path.join(ROOT, 'original')
UB = os.path.join(ROOT, 'upper_bound')

# sha256 of the original files explore/cat/c_4_N.txt, N = 1..11 (not included; step 1 regenerates them)
C4_SMALL_SHA256 = {
    1: '22dbe6b7b70a64966e31813e597db3e863492d341bee2fb05c0e8864773387af',
    2: '49fc3ab15797697f3cc603db69c2d14b412c94a7a4bca7f0cb0a45422c52fb86',
    3: '47209b955c105d24ff1358da36a1184f3d0426849ec3292909c45831b101b853',
    4: '1527bc142db2c6ee8c44c6d02068ec68a934030489c1603a8db98c652f3623b2',
    5: 'f093dbeba1575af1249b59a6218d4a10ddf9b7bde96d2dcd4545679cd8431b90',
    6: '8d4ce9c5822ea98bae0255e2c76984c7113669b77959aa0b49fccff2fb1c8ef9',
    7: '88cf0949d0da1d553c5a1e61b5e7f3915a0eeb80bfbc2b044469a412b318af93',
    8: 'd7837a7e2996561a5b813358fa2fca0a179769e9eee43192dbeda7b4ca1812b4',
    9: '25c81bbf9b108d1dabfff15a59079adba7388b0b2143c2eb70963de6e06035cd',
    10: 'f4cc9b908f1f392f50abe72b6ec26e6536e21fefa22bce8a8108f87f054ad6ef',
    11: 'a5f4f31bf7c9016eba7074efacbe50645484de25e85d3aa10b7c487ef9eb1828',
}
TYPES20 = ['14', '23', '32', '41', '24', '33', '42', '34', '43']
fails = []


def p(*parts):
    return os.path.join(ROOT, *parts)


def sha(path, algo='sha256'):
    h = hashlib.new(algo)
    with open(path, 'rb') as f:
        for block in iter(lambda: f.read(1 << 20), b''):
            h.update(block)
    return h.hexdigest()


def report(ok, text):
    print(('OK   ' if ok else 'FAIL ') + text)
    if not ok:
        fails.append(text)


def same(a, b, label=None):
    ok = os.path.exists(a) and os.path.exists(b) and sha(a) == sha(b)
    report(ok, (label or f'{os.path.relpath(a, ROOT)} == {os.path.relpath(b, ROOT)}'))
    return ok


def lines(path):
    with open(path, 'rb') as f:
        return [l.rstrip(b'\n') for l in f if l.strip()]


def graph_from_hex(h):
    n = len(h) // 8
    return n, [int(h[8 * i:8 * i + 8], 16) for i in range(n)]


def free6(n, out):
    """oriented, no transitive triangle, no independent 6-set (bit masks; exact)"""
    inn = [0] * n
    for i in range(n):
        for j in range(n):
            if out[i] >> j & 1:
                inn[j] |= 1 << i
    if any(out[i] >> i & 1 or out[i] & inn[i] for i in range(n)):
        return False
    if any(out[m] & out[s] for s in range(n) for m in range(n) if out[s] >> m & 1):
        return False                    # s -> m, m -> t, s -> t: a transitive triangle
    adj = [out[i] | inn[i] for i in range(n)]

    def indep(cand, k):                 # is there an independent k-set inside cand?
        if k == 0:
            return True
        while cand:
            if bin(cand).count('1') < k:
                return False
            v = (cand & -cand).bit_length() - 1
            cand &= cand - 1
            if indep(cand & ~adj[v], k - 1):
                return True
        return False
    return not indep((1 << n) - 1, 6)


# 1. copies -----------------------------------------------------------------------------------------------------------
print('== 1. working copies are byte-identical to the originals')
same(p('upper_bound/src/glue.cpp'), p('original/method2/glue.cpp'))
same(p('upper_bound/src/ext.cpp'), p('original/explore/ext.cpp'))
same(p('upper_bound/src/og.hpp'), p('original/explore/og.hpp'))
for N in (12, 13, 14, 15):
    same(p(f'upper_bound/data/free4/c_4_{N}.txt'), p(f'original/explore/cat/c_4_{N}.txt'))
same(p('upper_bound/data/free5/c_5_22.txt'), p('original/method2/final/c_5_22.txt'))
same(p('upper_bound/data/free5/s20_le70.txt'), p('original/method2/mine/s20_all.txt'))
same(p('upper_bound/logs/original_stageB/run_n31_slices.sh'), p('original/method2/mine/run_n31_slices.sh'))
same(p('upper_bound/logs/original_stageB/n31_driver.log'), p('original/method2/mine/n31_driver.log'))
a = sorted(f for f in os.listdir(p('upper_bound/logs/original_stageB/slices')) if f.endswith('.log'))
b = sorted(f for f in os.listdir(p('original/method2/mine/n31')) if f.endswith('.log'))
ok = a == b and all(sha(p('upper_bound/logs/original_stageB/slices', f)) == sha(p('original/method2/mine/n31', f))
                    for f in a)
report(ok, f'upper_bound/logs/original_stageB/slices/*.log == original/method2/mine/n31/*.log ({len(a)} logs)')

# 2. derivations ------------------------------------------------------------------------------------------------------
print('== 2. derivations inside the original files')
union = sorted(set(itertools.chain.from_iterable(lines(p(f'original/method2/mine/s20_{t}.txt')) for t in TYPES20)))
report(union == lines(p('original/method2/mine/s20_all.txt')),
       f's20_all.txt is the union of the nine per-type outputs s20_ab.txt ({len(union)} graphs)')
report(all(os.path.getsize(p(f'original/method2/final/n31_d8_{t}.txt')) == 0 for t in ('35', '44', '53')),
       'the original Stage A outputs n31_d8_35/44/53.txt are empty')
outs = sorted(f for f in os.listdir(p('original/method2/mine/n31')) if f.endswith('.out'))
report(len(outs) == len(b) and [o[:-4] for o in outs] == [l[:-4] for l in b]
       and all(os.path.getsize(p('original/method2/mine/n31', o)) == 0 for o in outs),
       f'the {len(outs)} original Stage B output files slice_*.out are empty (one per log)')

# 3. witnesses --------------------------------------------------------------------------------------------------------
print('== 3. the witnesses')
prov = [l.strip() for l in open(p('lower_bound/witness29_provenance.txt')) if l.strip() and not l.startswith('#')]
orig_hex, perm = prov[0], list(map(int, prov[1].split()))
pop = [l.decode() for l in lines(p('original/explore/pop29/all29.txt'))]
report(pop[2572] == orig_hex, 'witness29_provenance.txt quotes line 2573 of original/explore/pop29/all29.txt')
n, out = graph_from_hex(orig_hex)
relabelled = sorted((perm[i], perm[j]) for i in range(n) for j in range(n) if out[i] >> j & 1)
arcs = []
for line in open(p('lower_bound/witness29.txt')):
    line = line.split('#')[0].split()
    if len(line) == 2:
        arcs.append(tuple(map(int, line)))
report(sorted(perm) == list(range(29)) and relabelled == sorted(arcs[1:]),
       'lower_bound/witness29.txt = that graph relabelled by the permutation in witness29_provenance.txt')
good = sum(1 for h in pop if len(h) == 232 and free6(*graph_from_hex(h)))
report(good == len(pop) == 2716, f'all {len(pop)} graphs of original/explore/pop29/all29.txt are free(6) on 29 vertices')
tok = open(p('original/method2/g29.txt')).read().split()
g29 = [0] * int(tok[0])
for t in tok[1:]:
    i, j = map(int, t.split('>'))
    g29[i] |= 1 << j
report(int(tok[0]) == 29 and free6(29, g29), 'original/method2/g29.txt is a free(6) graph on 29 vertices '
       f'({sum(bin(o).count("1") for o in g29)} arcs)')

# 4. re-runs ----------------------------------------------------------------------------------------------------------
print('== 4. files regenerated by the step scripts (if present) against the originals')
work = os.path.join(UB, 'work')
if os.path.isdir(os.path.join(work, 'free4')):
    for N in range(1, 16):
        f = os.path.join(work, 'free4', f'c_4_{N}.txt')
        if N <= 11:
            report(os.path.exists(f) and sha(f) == C4_SMALL_SHA256[N],
                   f'work/free4/c_4_{N}.txt has the sha256 of the original explore/cat/c_4_{N}.txt')
        else:
            same(f, p(f'original/explore/cat/c_4_{N}.txt'))
else:
    print('     (no upper_bound/work/free4: run upper_bound/scripts/step1_free4.sh to compare)')
if os.path.isdir(os.path.join(work, 'free5')):
    for t in TYPES20:
        same(os.path.join(work, 'free5', f's20_{t}.txt'), p(f'original/method2/mine/s20_{t}.txt'))
    union = sorted(set(itertools.chain.from_iterable(lines(os.path.join(work, 'free5', f'm22_{t}.txt'))
                                                     for t in ('34', '43', '44'))))
    report(union == lines(p('original/method2/final/c_5_22.txt')),
           'the union of work/free5/m22_34, m22_43, m22_44 is original/method2/final/c_5_22.txt')
else:
    print('     (no upper_bound/work/free5: run upper_bound/scripts/step2_free5.sh to compare)')
for name, orig in (('glue', 'original/method2/glue'), ('ext', 'original/explore/ext')):
    built = os.path.join(UB, 'build', name)
    if os.path.exists(built):
        identical = sha(built) == sha(p(orig))
        print(f'     build/{name} md5 {sha(built, "md5")}, original {sha(p(orig), "md5")}: '
              + ('identical' if identical else 'different (expected unless the compiler and CPU are the same)'))

if fails:
    print(f'{len(fails)} CHECK(S) FAILED')
    sys.exit(1)
print('ORIGINALS CHECKED: every working file agrees with the original project files')
