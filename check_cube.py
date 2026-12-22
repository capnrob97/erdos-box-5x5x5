#!/usr/bin/env python3
"""check_cube.py -- verify whether an n x n x n cube is GOOD.

Input format: n layers of n lines of 0/1 characters, blank line between layers.
Example for n=2:

    01
    10

    11
    01

Usage:
    python3 check_cube.py CUBE_FILE
    cat cube.txt | python3 check_cube.py -

A "box" is any choice of 2 distinct x values, 2 distinct y values and
2 distinct z values; its 8 corners are the cells at all combinations.
The cube is GOOD iff no box has all 8 corners filled (1).

This program checks every box directly: it loops over all C(n,2)^3 boxes.
Output: n, filled count, then GOOD or BAD on one line each (plus a listing
of one bad box if BAD).
"""
import sys
from itertools import combinations


def read_cube(path):
    """Parse the cube file into layers[z][y][x] as 0/1 ints."""
    if path == "-":
        text = sys.stdin.read()
    else:
        with open(path) as f:
            text = f.read()
    lines = [ln.strip() for ln in text.splitlines()]
    rows = [ln for ln in lines if ln != ""]
    if not rows:
        raise ValueError("empty cube file")
    widths = {len(r) for r in rows}
    if len(widths) != 1:
        raise ValueError(f"rows have differing lengths: {sorted(widths)}")
    m = widths.pop()
    if any(ch not in "01" for r in rows for ch in r):
        raise ValueError("non-0/1 characters found in cube")
    if len(rows) % m != 0:
        raise ValueError(f"{len(rows)} rows is not a multiple of width {m}")
    k = len(rows) // m          # number of layers
    n = m                       # for a proper cube we require square layers
    if k != n:
        raise ValueError(f"not a cube: {k} layers of {n}x{n}")
    layers = [[[int(c) for c in rows[z * n + y]] for y in range(n)]
              for z in range(n)]
    return layers


def check(layers):
    """Return (filled, bad_box) where bad_box is None if GOOD."""
    n = len(layers)
    filled = sum(v for layer in layers for row in layer for v in row)
    xs = range(n)
    for x1, x2 in combinations(xs, 2):
        for y1, y2 in combinations(range(n), 2):
            for z1, z2 in combinations(range(n), 2):
                corners = [layers[z][y][x]
                           for z in (z1, z2) for y in (y1, y2)
                           for x in (x1, x2)]
                if all(c == 1 for c in corners):
                    bad = ((x1, y1, z1), (x2, y2, z2))
                    return filled, bad
    return filled, None


def main():
    if len(sys.argv) != 2:
        print("usage: python3 check_cube.py CUBE_FILE   ('-' for stdin)")
        sys.exit(2)
    layers = read_cube(sys.argv[1])
    n = len(layers)
    filled, bad = check(layers)
    print(f"n = {n}")
    print(f"filled = {filled}")
    if bad is None:
        print("GOOD")
    else:
        (x1, y1, z1), (x2, y2, z2) = bad
        print("BAD")
        print(f"bad box corners (x,y,z): "
              f"({x1},{y1},{z1}) ({x1},{y1},{z2}) ({x1},{y2},{z1}) "
              f"({x1},{y2},{z2}) ({x2},{y1},{z1}) ({x2},{y1},{z2}) "
              f"({x2},{y2},{z1}) ({x2},{y2},{z2})")


if __name__ == "__main__":
    main()
