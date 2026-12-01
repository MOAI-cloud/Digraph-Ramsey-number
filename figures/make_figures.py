#!/usr/bin/env python3
"""
Draw the figures of this folder with LaTeX/TikZ, from the data files.

  witness29.{pdf,png,svg}         the 29-vertex witness for k(6,3) >= 30, on a circle (vertex i at position 12i mod 29)
  witness29_matrix.{pdf,png,svg}  its adjacency matrix in the same vertex order
  upper_bound31.{pdf,png,svg}     the proof of k(6,3) <= 31: (a) the structure around a vertex, (b) Z22, the only
                                  free(5) graph on 22 vertices, (c) one of the 153,623 free(5) graphs on 20 vertices
                                  with at most 70 arcs

Every graph drawn is read from the data files: the witness from ../lower_bound/witness29.txt, the graphs of (b) and (c)
from the catalogues in ../upper_bound/data/free5/, relabelled by the permutations below; the script asserts that the
relabelled graphs are exactly the circulant / near-circulant it draws.  The captions are in ../README.md.

Needs pdflatex with TikZ (pgf >= 3.0), lmodern, and pdftoppm / pdftocairo (poppler) for the PNG / SVG versions.
The output is byte-reproducible (no dates or random ids in the PDF).
"""
import math
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, '..', 'upper_bound', 'data', 'free5')

# catalogue vertex k -> drawn vertex LABEL[k]
Z22_LABEL = [0, 11, 13, 9, 6, 16, 8, 14, 20, 2, 19, 3, 15, 7, 17, 4, 1, 10, 5, 18, 21, 12]
S20_INDEX = 69167                      # 0-based line of s20_le70.txt (line 69,168)
S20_LABEL = [14, 5, 11, 0, 1, 10, 16, 7, 19, 15, 3, 9, 2, 18, 6, 12, 8, 17, 4, 13]
WITNESS_JUMPS = (1, 8, 13, 15, 20, 27)  # arcs of other jumps are drawn in the accent colour
# drawing positions: vertex i at position MULT*i (mod n); these multipliers keep every arc at least 4 (witness, Z22)
# or 3 (the 20-vertex graph) positions long, so that all arcs are clean chords
WITNESS_MULT, Z22_MULT, S20_MULT = 12, 7, 3

PREAMBLE = r"""\documentclass{article}
\pdfinfoomitdate=1 \pdftrailerid{} \pdfsuppressptexinfo=-1
\usepackage{lmodern}
\usepackage[T1]{fontenc}
\usepackage{amsmath,amssymb}
\usepackage{tikz}
\usetikzlibrary{arrows.meta}
\definecolor{accent}{RGB}{178,34,34}
\tikzset{
  arc/.style={line width=0.32pt, -{Stealth[length=3.3pt,width=2.4pt]}, shorten >=2.1pt, shorten <=1.5pt},
  arcx/.style={arc, line width=0.6pt, accent, -{Stealth[length=3.9pt,width=2.9pt]}},
  dot/.style={circle, fill=black, inner sep=0pt, minimum size=3.2pt},
}
\pagestyle{empty}
\newsavebox\fig
\begin{document}
\sbox\fig{%
"""
POSTAMBLE = r"""}
\pdfpagewidth=\wd\fig \pdfpageheight=\dimexpr\ht\fig+\dp\fig\relax
\hoffset=-1in \voffset=-1in
\shipout\hbox{\usebox\fig}
\end{document}
"""


def f(x):
    return f'{x:.3f}'


def pt(i, n, R, offset=0.0, cx=0.0, cy=0.0):
    t = math.pi / 2 - 2 * math.pi * (i - offset) / n
    return cx + R * math.cos(t), cy + R * math.sin(t)


def read_arcs(path):
    arcs, header = [], None
    for line in open(path):
        line = line.split('#')[0].split()
        if len(line) != 2:
            continue
        a, b = map(int, line)
        if header is None:
            header = (a, b)
        else:
            arcs.append((a, b))
    assert header == (29, len(arcs)), header
    return arcs


def read_line(path, index):
    with open(path) as fh:
        for k, line in enumerate(fh):
            if k == index:
                return line.strip()
    raise IndexError(index)


def relabelled(hexcode, label):
    n = len(hexcode) // 8
    rows = [int(hexcode[8 * i:8 * i + 8], 16) for i in range(n)]
    return n, sorted((label[i], label[j]) for i in range(n) for j in range(n) if rows[i] >> j & 1)


def circle_graph(n, arcs, R, mult, cx=0.0, cy=0.0, labels=False, accent=lambda i, j: False, label_gap=0.34):
    """vertex i on a circle at position mult*i (mod n), clockwise from the top; arcs are straight chords with the
    arrowhead at the head; accented arcs are drawn on top.  mult is chosen so that no arc joins vertices fewer than
    3 positions apart, so every chord passes well clear of the other vertices."""
    pos = [(mult * i) % n for i in range(n)]
    gaps = [min((pos[j] - pos[i]) % n, (pos[i] - pos[j]) % n) for i, j in arcs]
    assert math.gcd(mult, n) == 1 and min(gaps) >= 3, (mult, min(gaps))
    P = [pt(pos[i], n, R, 0.0, cx, cy) for i in range(n)]
    out = []
    for i, j in sorted(arcs, key=lambda a: accent(*a)):
        out.append(rf'\draw[{"arcx" if accent(i, j) else "arc"}] ({f(P[i][0])},{f(P[i][1])}) -- '
                   rf'({f(P[j][0])},{f(P[j][1])});')
    for i in range(n):
        out.append(rf'\node[dot] at ({f(P[i][0])},{f(P[i][1])}) {{}};')
        if labels:
            x, y = pt(pos[i], n, R + label_gap, 0.0, cx, cy)
            out.append(rf'\node[font=\small] at ({f(x)},{f(y)}) {{{i}}};')
    return out


# --------------------------------------------------------------------------------------------------- the figures
def witness_circle(arcs):
    body = [r'\begin{tikzpicture}']
    body += circle_graph(29, arcs, 5.4, WITNESS_MULT, labels=True,
                         accent=lambda i, j: (j - i) % 29 not in WITNESS_JUMPS)
    body.append(r'\end{tikzpicture}')
    return body


def witness_matrix(arcs):
    n, c = 29, 0.33
    body = [r'\begin{tikzpicture}']
    for k in range(n + 1):
        body.append(rf'\draw[line width=0.2pt, black!22] (0,{f(-k * c)}) -- ({f(n * c)},{f(-k * c)});')
        body.append(rf'\draw[line width=0.2pt, black!22] ({f(k * c)},0) -- ({f(k * c)},{f(-n * c)});')
    for i, j in arcs:
        colour = 'accent' if (j - i) % 29 not in WITNESS_JUMPS else 'black'
        body.append(rf'\fill[{colour}] ({f(j * c + 0.035)},{f(-i * c - 0.035)}) rectangle '
                    rf'({f((j + 1) * c - 0.035)},{f(-(i + 1) * c + 0.035)});')
    for k in range(n):
        body.append(rf'\node[font=\scriptsize, anchor=east] at (-0.06,{f(-(k + 0.5) * c)}) {{{k}}};')
        body.append(rf'\node[font=\scriptsize, anchor=south] at ({f((k + 0.5) * c)},0.03) {{{k}}};')
    body.append(rf'\node[font=\small] at ({f(n * c / 2)},0.62) {{head $j$}};')
    body.append(rf'\node[font=\small, rotate=90] at (-0.68,{f(-n * c / 2)}) {{tail $i$}};')
    body.append(r'\end{tikzpicture}')
    return body


def upper_bound(z22, s20):
    body = [r'\begin{tikzpicture}']
    # (a) the structure around a vertex v -----------------------------------------------------------------
    outs = [(2.1, 0.75 + 0.42 * k) for k in range(5)]
    ins = [(2.1, -0.75 - 0.42 * k) for k in range(5)]
    body.append(r'\draw[line width=0.4pt] (2.1,1.59) ellipse (0.42 and 1.17);')
    body.append(r'\draw[line width=0.4pt] (2.1,-1.59) ellipse (0.42 and 1.17);')
    body.append(r'\draw[line width=0.4pt] (5.0,0) ellipse (1.25 and 2.75);')
    # arcs between N(v) and I(v): either direction, drawn without heads
    cloud = []
    golden = math.pi * (3 - math.sqrt(5))
    for k in range(20):
        r = math.sqrt((k + 0.5) / 20)
        cloud.append((5.0 + 0.95 * r * math.cos(k * golden), 2.3 * r * math.sin(k * golden)))
    pattern = [(0, 3), (0, 11), (1, 7), (1, 16), (2, 0), (2, 9), (3, 4), (3, 13), (4, 2), (4, 18),
               (5, 6), (5, 15), (6, 1), (6, 10), (7, 8), (7, 19), (8, 5), (8, 14), (9, 12), (9, 17)]
    nbrs = outs + ins
    for a, b in pattern:
        body.append(rf'\draw[line width=0.3pt, black!35] ({f(nbrs[a][0])},{f(nbrs[a][1])}) -- '
                    rf'({f(cloud[b][0])},{f(cloud[b][1])});')
    for p in outs:
        body.append(rf'\draw[arc, line width=0.45pt] (0,0) -- ({f(p[0])},{f(p[1])});')
    for p in ins:
        body.append(rf'\draw[arc, line width=0.45pt] ({f(p[0])},{f(p[1])}) -- (0,0);')
    body.append(r'\draw[line width=0.9pt, -{Stealth[length=6pt,width=5pt]}] (2.1,0.36) -- (2.1,-0.36);')
    for p in outs + ins + cloud:
        body.append(rf'\node[dot] at ({f(p[0])},{f(p[1])}) {{}};')
    body.append(r'\node[dot, minimum size=5pt] at (0,0) {};')
    body.append(r'\node[left=2pt] at (0,0) {$v$};')
    body.append(r'\node at (2.1,3.13) {$N^+(v)$};')
    body.append(r'\node at (2.1,-3.13) {$N^-(v)$};')
    body.append(r'\node at (5.0,3.13) {$I(v)$};')
    body.append(r'\node[font=\small, text width=5.7cm, align=center, anchor=north] at (2.75,-3.45) {(a) The structure around a vertex $v$ of a free(6) graph: $|N^{\pm}(v)|\le 5$, and $I(v)$ is free(5), so $|I(v)|\le 22$.};')
    # (b) Z22 -------------------------------------------------------------------------------------------
    body += circle_graph(22, z22, 2.75, Z22_MULT, cx=10.1, cy=0.0)
    body.append(r'\node[font=\small, text width=5.7cm, align=center, anchor=north] at (10.1,-3.45) {(b) $Z_{22}$, the only free(5) graph on 22 vertices: the set $I(v)$ of a vertex of degree 8.};')
    # (c) one of the 153,623 graphs on 20 vertices -------------------------------------------------------
    body += circle_graph(20, s20, 2.75, S20_MULT, cx=16.6, cy=0.0)
    body.append(r'\node[font=\small, text width=5.7cm, align=center, anchor=north] at (16.6,-3.45) {(c) One of the 153\,623 free(5) graphs on 20 vertices with at most 70 arcs, the possible sets $I(v)$ of a vertex of degree 10.};')
    body.append(r'\end{tikzpicture}')
    return body


# --------------------------------------------------------------------------------------------------- output
def render(name, body, workdir):
    tex = os.path.join(workdir, name + '.tex')
    with open(tex, 'w') as fh:
        fh.write(PREAMBLE + '\n'.join(body) + '\n' + POSTAMBLE)
    r = subprocess.run(['pdflatex', '-interaction=nonstopmode', '-halt-on-error', name + '.tex'], cwd=workdir,
                       capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f'pdflatex failed on {name}.tex:\n' + r.stdout[-3000:])
    shutil.copy(os.path.join(workdir, name + '.pdf'), os.path.join(HERE, name + '.pdf'))
    subprocess.run(['pdftoppm', '-r', '400', '-png', '-singlefile', os.path.join(HERE, name + '.pdf'),
                    os.path.join(HERE, name)], check=True)
    subprocess.run(['pdftocairo', '-svg', os.path.join(HERE, name + '.pdf'), os.path.join(HERE, name + '.svg')],
                   check=True)


def main():
    arcs = read_arcs(os.path.join(HERE, '..', 'lower_bound', 'witness29.txt'))
    assert len(arcs) == 142 and sum((j - i) % 29 not in WITNESS_JUMPS for i, j in arcs) == 10
    n22, z22 = relabelled(read_line(os.path.join(DATA, 'c_5_22.txt'), 0), Z22_LABEL)
    assert n22 == 22 and z22 == sorted((x, (x + s) % 22) for x in range(22) for s in (1, 4, 10, 17)), \
        'c_5_22.txt relabelled is not the circulant Z22 with jumps 1, 4, 10, 17'
    n20, s20 = relabelled(read_line(os.path.join(DATA, 's20_le70.txt'), S20_INDEX), S20_LABEL)
    assert n20 == 20 and len(s20) == 68 and sorted({(j - i) % 20 for i, j in s20}) == [1, 4, 11, 18]
    with tempfile.TemporaryDirectory() as work:
        render('witness29', witness_circle(arcs), work)
        render('witness29_matrix', witness_matrix(arcs), work)
        render('upper_bound31', upper_bound(z22, s20), work)
    print('figures written to', HERE)


if __name__ == '__main__':
    main()
