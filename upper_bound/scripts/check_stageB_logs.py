#!/usr/bin/env python3
"""Check that a directory of Stage B slice logs covers the whole 20-vertex catalogue and found nothing.

usage: check_stageB_logs.py LOGDIR [--catalogue FILE] [--step 1500] [--partial]

A slice log LOGDIR/slice_<off>.log (glue 6 5 5 s20_le70.txt --from <off> --count <step>) must contain exactly one
summary line of glue,
    q=6 a=5 b=5 J=<n> invalidJ=0 badlines=0 distinctH=0 ...
with n = min(step, total - off).  Its other lines may only be comments ('# ...') and 'exit=0'.  If
LOGDIR/slice_<off>.out exists it must be empty (glue writes its output file only after a complete run).
Without --partial the offsets must be exactly 0, step, 2*step, ..., i.e. every catalogue graph exactly once.
"""
import os
import re
import sys

args = sys.argv[1:]
if not args or args[0].startswith('-'):
    sys.exit(__doc__)
logdir = args[0]
here = os.path.dirname(os.path.abspath(__file__))
catalogue = os.path.join(here, '..', 'data', 'free5', 's20_le70.txt')
step, partial = 1500, False
i = 1
while i < len(args):
    if args[i] == '--catalogue':
        catalogue = args[i + 1]; i += 2
    elif args[i] == '--step':
        step = int(args[i + 1]); i += 2
    elif args[i] == '--partial':
        partial = True; i += 1
    else:
        sys.exit('unknown argument ' + args[i])

total = sum(1 for line in open(catalogue) if line.strip())
summary = re.compile(r'^q=6 a=5 b=5 J=(\d+) invalidJ=0 badlines=0 distinctH=0 minarcs=-1 maxarcs=-1 '
                     r'time=([0-9.]+)s threads=(\d+)$')
problems, covered, cpu_s, wall_s = [], 0, 0.0, 0.0
offsets = []
for name in sorted(os.listdir(logdir)):
    m = re.fullmatch(r'slice_(\d+)\.log', name)
    if not m:
        continue
    off = int(m.group(1))
    offsets.append(off)
    lines = [l.rstrip('\n') for l in open(os.path.join(logdir, name))]
    summ = [summary.match(l) for l in lines if l.startswith('q=')]
    other = [l for l in lines if not (l.startswith('q=') or l.startswith('#') or l == 'exit=0' or l == '')]
    if len(summ) != 1 or summ[0] is None:
        problems.append(f'{name}: no valid summary line (or more than one)')
        continue
    if other:
        problems.append(f'{name}: unexpected lines {other[:2]}')
    if any(l.startswith('exit=') and l != 'exit=0' for l in lines):
        problems.append(f'{name}: non-zero exit')
    if off % step or off >= total:
        problems.append(f'{name}: offset {off} is not a slice start')
    want = min(step, total - off)
    if int(summ[0].group(1)) != want:
        problems.append(f'{name}: J={summ[0].group(1)}, expected {want}')
    out = os.path.join(logdir, f'slice_{off}.out')
    if os.path.exists(out) and os.path.getsize(out) > 0:
        problems.append(f'{name}: output file is not empty')
    covered += int(summ[0].group(1))
    t, th = float(summ[0].group(2)), int(summ[0].group(3))
    wall_s += t
    cpu_s += t * th

expected = list(range(0, total, step))
if not partial and sorted(offsets) != expected:
    missing = sorted(set(expected) - set(offsets))
    extra = sorted(set(offsets) - set(expected))
    problems.append(f'offsets do not tile the catalogue: missing {missing[:10]}, extra {extra[:10]}')

print(f'{logdir}: {len(offsets)} slice logs, {covered} of {total} catalogue graphs covered, '
      f'glue wall time {wall_s / 3600:.1f} h (x threads: {cpu_s / 3600:.1f} thread-hours)')
if problems:
    print('PROBLEMS:')
    for p in problems:
        print('  ' + p)
    sys.exit(1)
if partial:
    print(f'OK (partial): every slice present is complete, valid and found no graph')
else:
    print('OK: every one of the %d graphs was glued (invalidJ=0, badlines=0) and no free(6) graph on 31 vertices '
          'was found' % total)
