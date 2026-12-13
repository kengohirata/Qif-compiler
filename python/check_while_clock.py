"""Exact finite checks for the `while` SWAP-clock benchmarks (docs/operational-semantics.tex §5). Python 3, standard library only.

These are small hand-written, already dilated examples. The state simulator
uses a sparse basis only to verify the translation. No program analysis or
scheduling decision depends on a quantum state or amplitude.
"""
from fractions import Fraction as F
from collections import defaultdict

# a + b sqrt(2). Data wires named by strings, initially zero.
ZERO = (F(0), F(0))
ONE = (F(1), F(0))
RUN = ''
INITIAL = {(RUN, frozenset()): ONE}


def norm(psi, predicate=lambda bits: True):
    p = q = F(0)
    for (_, bits), (a, b) in psi.items():
        if predicate(bits):
            p += a*a + 2*b*b
            q += 2*a*b
    assert not q
    return p


def step(psi, program, polynomial=False, degree=0):
    """One pass with one-hot modes, or ordinary formal polynomial evaluation."""
    for op, wire, cond in program:
        out = defaultdict(lambda: ZERO)

        def add(pos, bits, a, b):
            u, v = out[pos, bits]
            out[pos, bits] = (a+u, b+v)

        for (pos, bits), (a, b) in psi.items():
            selected = all((w in bits) == bool(value) for w, value in cond)
            high = wire in bits
            if not selected:
                add(pos, bits, a, b)
            elif op == 'delay':
                if polynomial:
                    if pos < degree:
                        add(pos+1, bits, a, b)
                else:
                    # Swap the run mode with this site. Other modes are idle.
                    add(wire if pos == RUN else RUN if pos == wire else pos, bits, a, b)
            elif not polynomial and pos != RUN:
                add(pos, bits, a, b)
            elif op == 'H':
                add(pos, bits - {wire}, b, a/2)
                sign = -1 if high else 1
                add(pos, bits | {wire}, sign*b, sign*a/2)
            elif op == 'X':
                add(pos, bits ^ {wire}, a, b)
            elif op == 'Z':
                add(pos, bits, -a if high else a, -b if high else b)
            else:
                raise ValueError(op)
        psi = {k: v for k, v in out.items() if v != ZERO}
    return psi


def example(kind, depth):
    """Each logical coin is shared across the two physical orders."""
    code = []
    def loop(physical, logical, op, guard, budget):
        code.append(('delay', physical, guard))
        if budget == 0:
            return
        coin = 'coin.' + logical
        code.append(('H', coin, guard))
        again = guard + ((coin, 1),)
        code.append((op, 't', again))
        loop(physical + '.', logical + '.', op, again, budget-1)

    def nested(j, guard, budget):
        code.append(('delay', 'outer.' + str(j), guard))
        if budget == 0:
            return
        loop('inside.' + str(j), 'F.' + str(j), 'X', guard, budget-1)
        coin = 'outercoin.' + str(j)
        code.append(('H', coin, guard))
        nested(j+1, guard + ((coin, 1),), budget-1)

    if kind == 'nested':
        nested(0, (), depth)
    elif kind == 'mixed':
        code.append(('H', 'choice', ()))
        for j in range(depth+1):
            code.append(('delay', 'diverge.' + str(j), (('choice', 1),)))
    elif kind in ('switch', 'two'):
        code.append(('H', 'q', ()))
        for arm, order in enumerate(('FG', 'GF')):
            for name in order:
                guard = (('q', arm),)
                if name == 'G' and kind == 'switch':
                    code.append(('Z', 't', guard))
                else:
                    loop(str(arm)+name, name, 'X' if name == 'F' else 'Z', guard, depth)
        # Recombine the arms. The test observes the X basis on q.
        code.append(('H', 'q', ()))
    else:
        raise ValueError(kind)
    sites = [w for op, w, _ in code if op == 'delay']
    assert len(set(sites)) == len(sites)
    return code


def run(kind, n):
    state = INITIAL
    total = plus = F(0)
    mass = []
    # Independent reference: evaluate the final polynomial up to degree n.
    finite = example(kind, n)
    exact = step({(0, frozenset()): ONE}, finite, True, n)
    fixed = INITIAL
    for r in range(n+1):
        program = example(kind, r)
        live = step(state, program)
        fixed = step(fixed, finite)
        assert live == fixed, (kind, r, 'extension')
        assert norm(live) == norm(state)
        done = {k: a for k, a in live.items() if k[0] == RUN}
        state = fixed = {k: a for k, a in live.items() if k[0] != RUN}
        ref = {(RUN, bits): a for (j, bits), a in exact.items() if j == r}
        assert done == ref, (kind, r, 'coefficient')
        p = norm(done)
        x = norm(done, lambda bits: 'q' not in bits)
        if kind == 'switch':
            assert p == (F(1, 2**r) if r else 0)
            assert x == (p if r % 2 else 0)
        elif kind == 'two':
            assert p == F(max(r-1, 0), 2**r)
            good = sum((a*(r-2-a)) % 2 == 0 for a in range(r-1))
            assert x == F(good, 2**r)
        elif kind == 'nested':
            assert p == ((2*mass[-1] + mass[-2] + int(r == 2))/4 if r >= 2 else 0)
        elif kind == 'mixed':
            assert p == (F(1, 2) if r == 0 else 0)
        mass.append(p)
        total += p
        plus += x
        assert total + norm(state) == 1
    print(f'{kind:7} rounds 0..{n}: returned {total}, pending {1-total}' +
          (f', returned and + {plus}' if kind in ('switch', 'two') else ''))


if __name__ == '__main__':
    for case in ('switch', 'two', 'nested', 'mixed'):
        run(case, 8)
