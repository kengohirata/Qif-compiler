#!/usr/bin/env python3
"""Finite check of the marker-order lemma in forward-closure.tex.

python3 check_marker_saturation.py          # two UNSAT checks for k=6
python3 check_marker_saturation.py 5 --emit # write two SMT-LIB files instead
python3 check_marker_saturation.py 6 --sanity # SAT with the blockedness constraints removed
Requires the z3 executable or the Z3 shared library for solving. Only a
theory check. No quantum compiler or matrix representation is used.
"""
import argparse
import ctypes
import ctypes.util
import itertools
from pathlib import Path
import shutil
import subprocess


def instance(k, kind, sanity=False):
    """Search for an incomplete family in which every hole is blocked."""
    # S_i = i, J_i = k+i. Bit i of an integer indexes the setting.
    markers = range(2*k)
    worlds = range(1 << k)
    stmts = ['(set-logic QF_BV)']
    names = set()

    def declare(key, ty='Bool'):
        if key not in names:
            stmts.append(f'(declare-const {key} {ty})')
            names.add(key)
        return key

    def require(formula):
        stmts.append(f'(assert {formula})')

    def index(x, y, s):
        return s & ~((1 << (x % k)) | (1 << (y % k)))

    def rel(x, y, s):
        if x % k == y % k:
            return 'true' if x < k <= y else 'false'
        return declare(f'r{x}_{y}_{index(x,y,s)}')

    def dist(x, y, s):
        return declare(f'd{x}_{y}_{index(x,y,s)}', f'(_ BitVec {k-2})')

    # Final step of a blocked path. Dualise and rename to make the
    # missing guard S_2 < y. Complement coordinates to put the hole at 0.
    x, y = 0, k+1 if kind == 'SJ' else 1
    require(f'(not (or {rel(x,y,0)} {rel(y,x,0)}))')
    require(rel(y,x,4))
    require(rel(2,x,0))
    require(rel(y,k+2,0))
    require(f'(not {rel(2,y,0)})')

    for x,y in itertools.permutations(markers, 2):
        if x % k == y % k:
            continue
        if kind == 'SS' and x < k <= y:
            for s in worlds:
                require(f'(or {rel(x,y,s)} {rel(y,x,s)})')
        if not sanity:
            # Redundant consequence of saturation. If x<y never holds,
            # then one may add y<x everywhere unless it already holds.
            some = ' '.join(rel(x,y,s) for s in worlds)
            all_rev = ' '.join(rel(y,x,s) for s in worlds)
            require(f'(or {some} (and {all_rev}))')
        for s in worlds:
            if s != index(x,y,s):
                continue
            a, b = rel(x,y,s), rel(y,x,s)
            require(f'(not (and {a} {b}))')
            descent = []
            variants = [t for t in worlds if index(x,y,t) == s]
            for i in range(k):
                if i in (x % k, y % k):
                    continue
                t = s ^ (1 << i)
                # A change must be allowed at ALL four endpoint settings.
                # One failing setting already connects the two fibres.
                guards = [f'(and {rel(x,k+i,u)} {rel(i,y,u)})' for u in variants]
                guard = '(and ' + ' '.join(dict.fromkeys(guards)) + ')'
                if s < t:
                    require(f'(=> (xor {a} {rel(x,y,t)}) {guard})')
                if not sanity:
                    descent.append(f'(and (not {guard}) (bvult {dist(x,y,t)} {dist(x,y,s)}))')
            if not sanity:
                require(f'(or {a} {b} ' + ' '.join(descent) + ')')

    for x,y,z in itertools.permutations(markers, 3):
        for s in worlds:
            a,b,t = rel(x,y,s), rel(y,z,s), rel(x,z,s)
            if 'false' not in (a,b) and t != 'true':
                require(f'(=> (and {a} {b}) {t})')
    return '\n'.join(stmts + ['(check-sat)', ''])


def solve(problem):
    if shutil.which('z3'):
        return subprocess.run(['z3', '-in'], input=problem, text=True,
                              capture_output=True, check=True).stdout.strip()
    name = ctypes.util.find_library('z3')
    if not name:
        raise RuntimeError('Install Z3 or use --emit to run a separate solver.')
    lib = ctypes.CDLL(name)
    ptr = ctypes.c_void_p

    def call(symbol, result, args, *values):
        fn = getattr(lib, 'Z3_' + symbol)
        fn.argtypes = args
        fn.restype = result
        return fn(*values)

    cfg = call('mk_config', ptr, [])
    ctx = call('mk_context', ptr, [ptr], cfg)
    call('del_config', None, [ptr], cfg)
    try:
        return call('eval_smtlib2_string', ctypes.c_char_p,
                    [ptr,ctypes.c_char_p],ctx,problem.encode()).decode().strip()
    finally:
        call('del_context', None, [ptr], ctx)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('k', nargs='?', type=int, default=6)
    parser.add_argument('--emit', action='store_true')
    parser.add_argument('--sanity', action='store_true')
    args = parser.parse_args()
    if args.k < 3:
        parser.error('need at least three distinct control names')
    for kind in ('SS','SJ'):
        problem = instance(args.k, kind, args.sanity)
        if args.emit:
            extra = '-sanity' if args.sanity else ''
            Path(f'markers-{args.k}-{kind}{extra}.smt2').write_text(problem)
        else:
            outcome = solve(problem)
            print(args.k, kind, outcome, flush=True)
            if outcome != ('sat' if args.sanity else 'unsat'):
                raise SystemExit('Unexpected solver result. Inspect the --emit output.')
