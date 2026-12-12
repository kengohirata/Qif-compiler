"""A gate-emitting machine for Figure 4 and the qudit extension of arXiv:2607.15926v1.

Python >= 3.10, NumPy. Run 'python qif_machine.py' for the regression suite.
Construct derivations with the public term constructors, then call compile_term.
The circuit is a list of local gates and basis permutations. Only the optional
test harness applies that list to a matrix of sample states. It is unnecessary
to construct the denotation of a term to compile it.

Conventions: positive integer = atomic type, None = unit, ('*',a,b) = tensor,
('<',a,b) = seq, ('->',a,b) = arrow. Free variables are sorted by name, followed
by the result ports and auxiliary register. Each register is big-endian.
Use distinct identifier names for binders. Use Python without -O for checks.
"""
from dataclasses import dataclass
from math import prod, lcm
import numpy as np


# The gate language. An environment is a stack of tensor and control contexts
# around one primitive. Examples are I_l (x) g (x) I_r, g (+) I and I (+) g.
@dataclass(frozen=True)
class Step:
    name: str
    size: int
    action: object     # a local unitary or (input radices, output order)
    env: tuple = ()
    backwards: bool = False

    def within(self, frame):
        return Step(self.name, self.size, self.action, (frame,) + self.env, self.backwards)

    def adjoint(self):
        return Step(self.name, self.size, self.action, self.env, not self.backwards)

    def apply(self, columns):
        """Reference state-vector simulator, vectorized over state columns."""
        def visit(v, layers):
            if layers:
                kind, a, b = layers[0]
                if kind == "ctrl":
                    blocks = v.reshape(2, -1, v.shape[-1]).copy()
                    blocks[a] = visit(blocks[a], layers[1:])
                    return blocks.reshape(v.shape)
                if kind == "sector":
                    result = v.copy()
                    result[a:b] = visit(v[a:b], layers[1:])
                    return result
                w = v.reshape(a, -1, b, v.shape[1]).transpose(1, 0, 2, 3)
                t = visit(w.reshape(w.shape[0], -1), layers[1:])
                return t.reshape(w.shape).transpose(1, 0, 2, 3).reshape(v.shape)
            assert v.shape[0] == self.size
            if isinstance(self.action, tuple):
                dims, axes = self.action
                if self.backwards:
                    dims = tuple(dims[i] for i in axes)
                    axes = tuple(np.argsort(axes))
                return v.reshape(*dims, -1).transpose(*axes, len(dims)).reshape(v.shape)
            g = self.action
            return (g.conj().T if self.backwards else g) @ v
        return visit(columns, self.env)

    def __str__(self):
        op = self.name + ("†" if self.backwards else "")
        for kind, a, b in reversed(self.env):
            if kind == "ctrl": op = f"C{a}({op})"
            elif kind == "sector": op = f"sector[{a}:{b}]({op})"
            else: op = f"I{a} ⊗ ({op}) ⊗ I{b}"
        return op


@dataclass(frozen=True)
class Circuit:
    n: int
    steps: tuple = ()

    def then(self, other):
        assert self.n == other.n
        return Circuit(self.n, self.steps + other.steps)

    def dagger(self):
        return Circuit(self.n, tuple(g.adjoint() for g in reversed(self.steps)))

    def idle(self, left=1, right=1):
        if left == right == 1:
            return self
        return Circuit(left * self.n * right,
                       tuple(g.within(("tensor", left, right)) for g in self.steps))

    def controlled(self, b):
        assert b in (0, 1)
        return Circuit(2 * self.n, tuple(g.within(("ctrl", b, None)) for g in self.steps))

    def direct_sum(self, other):
        total = self.n + other.n
        first = tuple(g.within(("sector", 0, self.n)) for g in self.steps)
        last = tuple(g.within(("sector", self.n, total)) for g in other.steps)
        return Circuit(total, first + last)

    def run(self, columns):
        v = np.asarray(columns, dtype=complex)
        assert v.shape[0] == self.n
        t = v.reshape(self.n, -1)
        for g in self.steps:
            t = g.apply(t)
        return t.reshape(v.shape)


def perm(dims, order):
    dims, order = tuple(dims), tuple(order)
    assert sorted(order) == list(range(len(dims)))
    n = prod(dims)
    live = [i for i, d in enumerate(dims) if d != 1]
    if [i for i in order if dims[i] != 1] == live:
        return Circuit(n)
    name = f"perm{dims}->{order}"
    return Circuit(n, (Step(name, n, (dims, order)),))


def close_first(u, w):
    """Close the leading w port. Output layout is [rest, s, t].

    The swaps used to place t first for U† and U are layout changes.
    The middle swap is the logical SWAP of the macro on page 5.
    """
    assert u.n % w == 0
    d = u.n // w
    # data s t -> s data t -> (U) -> s data t -> t data s
    s_first = perm((d, w, w), (1, 0, 2))
    outer = perm((w, d, w), (2, 1, 0))
    on_first = u.idle(right=w)
    return (s_first.then(on_first).then(outer).then(on_first.dagger())
            .then(outer).then(on_first).then(perm((w, d, w), (1, 2, 0))))


class Layout:
    """A linear wire context. Every stage consumes its inputs exactly once."""
    def __init__(self, ports):
        self.ports = dict(ports)
        self.circuit = Circuit(prod(self.ports.values()))

    def order(self, names):
        names = list(names)
        keys = list(self.ports)
        assert len(names) == len(keys) and set(names) == set(keys)
        p = perm(self.ports.values(), [keys.index(i) for i in names])
        self.circuit = self.circuit.then(p)
        self.ports = {k: self.ports[k] for k in names}
        return self.circuit

    def stage(self, names, gate, outputs):
        tail = [k for k in self.ports if k not in names]
        assert set(tail).isdisjoint(outputs)
        assert gate.n == prod(outputs.values()) == prod(self.ports[k] for k in names)
        self.order(list(names) + tail)
        carry = {k: self.ports[k] for k in tail}
        self.circuit = self.circuit.then(gate.idle(right=prod(carry.values())))
        self.ports = {**outputs, **carry}


# Source type and term constructors. Only these functions build derivations.
def arrow(a, b): return ("->", a, b)
def tensor(a, b): return ("*", a, b)
def seq(a, b): return ("<", a, b)


def leaves(t, positive):
    if t is None:
        return ()
    if type(t) is int:
        assert t >= 1
        return (t,) if positive else ()
    op, a, b = t
    assert op in ("*", "<", "->")
    return leaves(a, positive != (op == "->")) + leaves(b, positive)


def pos(t): return prod(leaves(t, True))
def neg(t): return prod(leaves(t, False))
def fo(t): return not isinstance(t, tuple) or (t[0] != "->" and fo(t[1]) and fo(t[2]))


def normal(t):
    if t is None: return 1
    if type(t) is int:
        assert t > 0
        return t
    op, a, b = t
    assert op in ("*", "<", "->")
    a, b = normal(a), normal(b)
    if op == "*" and type(a) is int and type(b) is int: return a*b
    return (op, a, b)


def merge(*contexts):
    result = {}
    for ctx in contexts:
        assert result.keys().isdisjoint(ctx), "linear contexts must be disjoint"
        result.update(ctx)
    return dict(sorted(result.items()))


def remove(ctx, *names):
    assert len(set(names)) == len(names) and all(x in ctx for x in names)
    return {k: t for k, t in ctx.items() if k not in names}


@dataclass(frozen=True)
class Term:
    op: str
    ctx: dict
    ty: object
    kids: tuple = ()
    data: object = None


def var(x, a):
    assert x.isidentifier()
    normal(a)
    return Term("var", {x: a}, a)


def unit(): return Term("unit", {}, None)


def gate(name, matrix):
    u = np.array(matrix, dtype=complex)
    n = u.shape[0]
    assert n > 0 and u.shape == (n, n)
    assert np.allclose(u.conj().T @ u, np.eye(n), atol=1e-12, rtol=1e-12)
    u.setflags(write=False)
    return Term("gate", {}, arrow(n, n), data=(name, u))


def inj(n, m):
    """Embedding from dimension n to dimension m, for m >= n."""
    assert 0 < n <= m
    return Term("inj", {}, arrow(n, m))


def cast(a, b):
    assert normal(a) == normal(b)
    return Term("cast", {}, arrow(a, b))


def lam(x, body):
    return Term("lam", remove(body.ctx, x), arrow(body.ctx[x], body.ty), (body,), x)


def app(f, x):
    op, a, b = f.ty
    assert op == "->" and a == x.ty
    return Term("app", merge(f.ctx, x.ctx), b, (f, x))


def pair(a, b, op="*"):
    assert op in ("*", "<")
    return Term(op, merge(a.ctx, b.ctx), (op, a.ty, b.ty), (a, b))


def let_unit(m, n):
    assert m.ty is None
    return Term("let_unit", merge(m.ctx, n.ctx), n.ty, (m, n))


def let_pair(m, x, y, n):
    assert m.ty == tensor(n.ctx[x], n.ctx[y])
    return Term("let_pair", merge(m.ctx, remove(n.ctx, x, y)), n.ty, (m, n), (x, y))


def let_seq(m, x, y, a, b):
    assert x != y and m.ty == seq(a.ctx[x], b.ctx[y])
    assert y not in a.ctx and x not in b.ctx
    return Term("let_seq", merge(m.ctx, remove(a.ctx, x), remove(b.ctx, y)),
                seq(a.ty, b.ty), (m, a, b), (x, y))


def await_(m):
    op, a, b = m.ty
    assert op == "<" and fo(a)
    return Term("await", m.ctx, tensor(a, b), (m,))


def expose(m):
    op, a, (s, b, c) = m.ty
    assert op == "->" and s == "<" and fo(c)
    return Term("expose", m.ctx, seq(arrow(a, b), c), (m,))


def assoc_l(m):
    op, (s, a, b), c = m.ty
    assert op == s == "<"
    return Term("assoc_l", m.ctx, seq(a, seq(b, c)), (m,))


def assoc_r(m):
    op, a, (s, b, c) = m.ty
    assert op == s == "<"
    return Term("assoc_r", m.ctx, seq(seq(a, b), c), (m,))


def interch(m):
    op, (s, a, c), (t, b, d) = m.ty
    assert op == "*" and s == t == "<"
    return Term("interch", m.ctx, seq(tensor(a, b), tensor(c, d)), (m,), (a, c, b, d))


def qif(c, a, b):
    assert c.ty == 2 and a.ctx == b.ctx and a.ty == b.ty
    return Term("qif", merge(c.ctx, a.ctx), seq(a.ty, 2), (c, a, b))


def qcase(c, x0, a, x1, b):
    """Control sectors in increasing basis order. Arm i returns A seq dim(x_i)."""
    delta = remove(a.ctx, x0)
    assert delta == remove(b.ctx, x1)
    m, n = a.ctx[x0], b.ctx[x1]
    assert type(m) is type(n) is int and c.ty == m+n
    op, result, out = a.ty
    assert op == "<" and out == m and b.ty == seq(result, n)
    return Term("qcase", merge(c.ctx, delta), seq(result, m+n),
                (c,a,b), (x0,x1))


# A value packs all auxiliary registers, including identity factors, at the end.
@dataclass(frozen=True)
class Value:
    u: Circuit
    r: int = 1
    s: int = 1

    def check(self, term):
        assert self.u.n == prod(pos(t) for t in term.ctx.values()) * neg(term.ty) * self.r
        assert self.u.n == prod(neg(t) for t in term.ctx.values()) * pos(term.ty) * self.s
        return self

    def run_clean(self, states):
        """Test: initialise work at zero and verify that work returns to zero."""
        x = np.asarray(states, dtype=complex)
        assert x.shape[0] * self.r == self.u.n
        v = np.zeros((self.u.n, *x.shape[1:]), complex)
        v[::self.r] = x
        y = self.u.run(v).reshape(-1, self.s, *x.shape[1:])
        assert np.linalg.norm(y[:, 1:]) < 1e-10
        return y[:, 0]


def dims(ctx, sign=pos):
    return {x: sign(t) for x, t in ctx.items()}


def leaf(d):
    if d.op == "unit": return Value(Circuit(1))
    if d.op == "gate":
        name, u = d.data
        return Value(Circuit(len(u), (Step(name, len(u), u),)))
    if d.op == "inj":
        _, n, m = d.ty
        return Value(perm((n, m), (1, 0)).then(perm((n, m), (1, 0))), m, n)
    assert d.op in ("var", "cast")
    a = d.ty if d.op == "var" else d.ty[1]
    return Value(perm((pos(a), neg(a)), (1, 0)))


def abstract(d, v, names):
    # The bound context moves immediately before the old result block.
    keys = list(remove(d.ctx, *names)) + list(names) + [".", "$"]
    i = Layout({**dims(d.ctx), ".": neg(d.ty), "$": v.r}).order(keys)
    o = Layout({**dims(d.ctx, neg), ".": pos(d.ty), "$": v.s}).order(keys)
    return Value(i.dagger().then(v.u).then(o), v.r, v.s)


def parallel(a, b, va, vb):
    ctx = merge(a.ctx, b.ctx)
    keys = list(ctx) + [".0", ".1", "$0", "$1"]
    l = Layout({**dims(ctx), ".0": neg(a.ty), ".1": neg(b.ty), "$0": va.r, "$1": vb.r})
    for i, d, v in (("0", a, va), ("1", b, vb)):
        l.stage(list(d.ctx) + ["."+i, "$"+i], v.u,
                {**dims(d.ctx, neg), "."+i: pos(d.ty), "$"+i: v.s})
    return Value(l.order(keys), va.r * vb.r, va.s * vb.s)


def controlled(d, values):
    c, a, b = d.kids
    vc, va, vb = values
    r = lcm(va.r, vb.r)
    s = va.s * (r // va.r)
    assert s == vb.s * (r // vb.r)
    _, result, q = d.ty
    if d.op == "qif":
        delta = a.ctx
        left = va.u.idle(right=r // va.r).controlled(0)
        right = vb.u.idle(right=r // vb.r).controlled(1)
        mux = left.then(right)
    else:
        x0, x1 = d.data
        delta = remove(a.ctx, x0)
        keys = ["#"] + list(delta) + [".", "$"]
        def sector(term, v, x):
            incoming = {("#" if k == x else k): pos(t) for k,t in term.ctx.items()}
            outgoing = dims(delta, neg)
            i = Layout({**incoming, ".": neg(result), "$": v.r}).order(keys)
            o = Layout({**outgoing, ".": pos(result), "#": term.ctx[x], "$": v.s}).order(keys)
            return i.dagger().then(v.u).then(o).idle(right=r // v.r)
        mux = sector(a, va, x0).direct_sum(sector(b, vb, x1))
    lay = Layout({**dims(d.ctx), ".": neg(result), "$0": vc.r, "$1": r})
    lay.stage(list(c.ctx) + ["$0"], vc.u, {**dims(c.ctx, neg), "#": q, "$0": vc.s})
    lay.stage(["#"] + list(delta) + [".", "$1"], mux,
              {"#": q, **dims(delta, neg), ".": pos(result), "$1": s})
    return Value(lay.order(list(d.ctx) + [".", "#", "$0", "$1"]), vc.r*r, vc.s*s)


def start_cut(d, values):
    # Q has the boundary of a curried consumer in all three cases.
    if d.op == "app":
        f, p = d.kids
        vq, vp = values
        qctx = f.ctx
    else:
        p, body, *more = d.kids
        vp, vb, *rest = values
        if d.op == "let_seq":
            vb = parallel(body, more[0], vb, rest[0])
            body = pair(body, more[0], "<")
        qctx = remove(body.ctx, *d.data)
        vq = abstract(body, vb, d.data)
    t = p.ty
    layout = Layout({"w!": neg(t), **dims(d.ctx), ".": neg(d.ty), "$0": vp.r, "$1": vq.r})
    layout.stage(list(p.ctx) + ["w!", "$0"], vp.u,
                 {**dims(p.ctx, neg), "f!": pos(t), "$0": vp.s})
    layout.stage(list(qctx) + ["f!", ".", "$1"], vq.u,
                 {**dims(qctx, neg), "w!": neg(t), ".": pos(d.ty), "$1": vq.s})
    u = layout.order(["w!"] + list(d.ctx) + [".", "$0", "$1"])
    return Value(u, vp.r*vq.r, vp.s*vq.s), leaves(t, False)


def noncut(d, values):
    a, *others = values
    if d.op in ("await", "expose", "assoc_l", "assoc_r"): return a
    if d.op == "lam": return abstract(d.kids[0], a, [d.data])
    if d.op in ("*", "<", "let_unit"): return parallel(*d.kids, *values)
    if d.op in ("qif", "qcase"): return controlled(d, values)
    assert d.op == "interch"
    def cross(sign, context_sign, extra):
        p = perm([sign(t) for t in d.data], [0, 2, 1, 3])
        return p.idle(left=prod(dims(d.ctx, context_sign).values()), right=extra)
    i = cross(neg, pos, a.r)
    o = cross(pos, neg, a.s)
    return Value(i.dagger().then(a.u).then(o), a.r, a.s)


def compile_term(root, trace=None):
    """Page 3 machine. trace, when provided, receives a log of commands."""
    stack = []
    cmd, d = "eval", root
    while True:
        if trace is not None:
            trace.append((cmd, d.op, len(stack), pending if cmd == "link" else ()))
        if cmd == "eval":
            if d.kids:
                stack.append((d, []))
                d = d.kids[0]
            else:
                v, cmd = leaf(d), "ret"
        elif cmd == "ret":
            v.check(d)
            if not stack:
                return v
            d, vs = stack[-1]
            vs.append(v)
            if len(vs) < len(d.kids):
                d, cmd = d.kids[len(vs)], "eval"
            else:
                stack.pop()
                cmd = "build"
        elif cmd == "build":
            if d.op in ("app", "let_pair", "let_seq"):
                v, pending = start_cut(d, vs)
                cmd = "link"
            else:
                v, cmd = noncut(d, vs), "ret"
        else:
            assert cmd == "link"
            if pending:
                w, *tail = pending
                pending = tuple(tail)
                v = Value(close_first(v.u, w), v.r*w*w, v.s*w*w)
            else:
                cmd = "ret"


def regression():
    rng = np.random.default_rng(20261212)
    def unitary(n):
        return np.linalg.qr(rng.normal(size=(n,n)) + 1j*rng.normal(size=(n,n)))[0]

    def check(label, term, target, *, all_work=False):
        log = []
        value = compile_term(term, log)
        assert log[-1][:3] == ("ret", term.op, 0)
        assert log[:-1].count(log[-1]) == 0
        assert compile_term(term).u.n == value.u.n
        if all_work:
            assert value.r == value.s
            computed = value.u.run(np.eye(value.u.n))
            expected = np.kron(target, np.eye(value.r))
        else:
            computed = value.run_clean(np.eye(target.shape[1]))
            expected = target
        err = np.max(np.abs(computed-expected))
        assert err < 1e-10, (label, err)
        links = [p[0] for op, _, _, p in log if op == "link" and p]
        print(f"{label:30}  steps={len(log)-1:3}  gates={len(value.u.steps):3}"
              f"  close={str(links):10}  error={err:.2e}")
        return value

    f, g = unitary(2), unitary(2)
    F, G = gate("F", f), gate("G", g)
    x, y, c = var("x", 2), var("y", 2), var("c", 2)
    t = arrow(2, 2)
    fx, gx = var("f", t), var("g", t)
    check("higher-order beta", app(lam("f", app(fx, x)), G), g, all_work=True)
    check("injection 2 to 3", app(inj(2, 3), x), np.eye(3, 2))
    check("cast and unit", let_unit(unit(), app(cast(tensor(2, 2), 4), pair(x,y))), np.eye(4))
    check("cast below arrow", cast(arrow(tensor(2,2),3), arrow(4,3)),
          perm((3,4),(1,0)).run(np.eye(12)))

    # Input axes (control,target), output axes (target,control).
    def mux(a, b):
        return np.stack([np.kron(a[:,i], [1,0]) for i in range(a.shape[1])] +
                        [np.kron(b[:,i], [0,1]) for i in range(b.shape[1])], axis=1)

    arms = qif(c, lam("y", app(G, app(F, y))), lam("y", app(F, app(G, y))))
    switch = await_(let_seq(arms, "f", "q", app(fx, x), var("q", 2)))
    check("function-valued SWITCH", switch, mux(g@f, f@g), all_work=True)
    open_switch = qif(c, lam("x",app(gx,app(fx,x))), lam("x",app(fx,app(gx,x))))
    routes = np.zeros((16,16))
    for i, (bit,fo_,go_,target) in enumerate(np.ndindex(2,2,2,2)):
        row = (target,fo_,go_,0) if bit == 0 else (go_,target,fo_,1)
        routes[np.ravel_multi_index(row,(2,2,2,2)), i] = 1
    check("open SWITCH / 16 inputs", open_switch, routes)
    order = qif(c, app(gx, app(fx, x)), app(fx, app(gx, x)))
    two = let_pair(pair(F, G), "f", "g", await_(order))
    check("SWITCH / two pending ports", two, mux(g@f, f@g), all_work=True)
    check("relative phase", qif(c, app(F,x), app(gate("iF", 1j*f), x)), mux(f, 1j*f))
    check("unequal branch work", qif(c, app(inj(2,4), x), app(inj(3,4), app(inj(2,3),x))),
          mux(np.eye(4,2), np.eye(4,2)))
    padded = qif(c, inj(2,4), lam("x",app(inj(3,4),app(inj(2,3),app(G,x)))))
    higher = await_(let_seq(padded, "j", "q", app(var("j",arrow(2,4)),x),var("q",2)))
    check("higher-order padded arms", higher, mux(np.eye(4,2),np.eye(4,2)@g))
    qd = qcase(var("c",3), "z0", pair(app(F,x), var("z0",1), "<"),
               "z1", pair(x, app(G,var("z1",2)), "<"))
    expected_qd = np.zeros((6,6), dtype=complex)
    expected_qd[::3,:2] = f
    expected_qd[[1,2,4,5],2:] = np.kron(np.eye(2),g) @ perm((2,2),(1,0)).run(np.eye(4))
    check("qudit / 1+2 sectors", qd, expected_qd)

    # Expose a genuine second output of an entangling gate, then consume it.
    two_gate = unitary(4)
    z = app(cast(4, tensor(2,2)), app(gate("V",two_gate),
            app(cast(tensor(2,2),4),pair(x,y))))
    body = let_pair(z, "p", "q", pair(var("p",2),var("q",2),"<"))
    exposed = expose(lam("x",body))
    call = await_(let_seq(exposed, "f", "q", app(fx,x),app(G,var("q",2))))
    check("expose with memory", call, np.kron(np.eye(2),g)@two_gate, all_work=True)

    a, b, d = var("a", 2), var("b", 3), var("d", 2)
    check("assoc / await",await_(assoc_r(assoc_l(pair(pair(a,b,"<"),d,"<")))), np.eye(12))
    shuffled = interch(pair(pair(a,c,"<"),pair(b,d,"<")))
    check("interchange", shuffled, np.eye(24))

    # A returned function that accepts a function. Arrow polarity flips twice.
    ho = lam("f", app(fx, x))
    h = var("h", ho.ty)
    check("nested arrow", app(lam("h", app(h, G)), ho), g, all_work=True)
    check("rectangular function cut", app(lam("j",app(var("j",arrow(2,3)),x)),
          inj(2,3)), np.eye(3,2))

    # Generic no-signalling U formed from two unitaries with an intermediate memory.
    # U has external input and output dimensions w * mem; s and t are arbitrary.
    for w, mem in [(2,2),(3,2)]:
        n = w*mem
        before, after = unitary(n), unitary(n)
        u = (perm((w,n),(1,0))
             .then(Circuit(n, (Step("pre",n,before),)).idle(right=w))
             .then(Circuit(n, (Step("post",n,after),)).idle(left=w)))
        out = close_first(u,w)
        actual = out.run(np.eye(out.n))
        expected = np.kron(after @ perm((w,mem),(1,0)).run(before), np.eye(w*w))
        err = np.max(abs(actual-expected))
        assert err < 1e-10
        print(f"generic closure w={w} mem={mem}      full borrowed-space error={err:.2e}")

    try:
        await_(qif(c, F, G))
    except AssertionError:
        print("premature await on a function: rejected")
    else:
        raise AssertionError("invalid await passed the type checker")


if __name__ == "__main__":
    regression()

