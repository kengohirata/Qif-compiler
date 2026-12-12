"""Executable integration test for the proposed QC-QC / lambda-qif compiler.

Put qif_machine.py from the preceding note next to this file. Run with
Python 3.10+ and NumPy, with assertions enabled. The translation is supplied
by hand here. compile_term is the original, unchanged gate-emitting machine.
The Kraus and Choi matrices below are an independent test oracle only.
"""
import numpy as np
from qif_machine import (
    app, arrow, await_, cast, compile_term, gate, lam, let_pair, let_seq,
    let_unit, pair, qif, tensor, var,
)

Q, I = 2, None
Q2 = tensor(Q, Q)
END = arrow(Q, Q)
SINK = arrow(Q, I)
H = np.array([[1, 1], [1, -1]], dtype=complex) / np.sqrt(2)
CX = np.eye(4)[[0, 1, 3, 2]]
had = gate("H", H)


def dephaser(tag, x_basis=False, env_basis=None):
    """A white-box dilation of measurement and re-preparation.

    The single-environment implementation copies the basis index using CX
    into |1>. The record is consequently complemented. This is equivalent
    to recording the index, up to a common permutation of the Kraus family.
    """
    x = var("u" + tag, Q)
    basis_in = app(had, x) if x_basis else x
    data = pair(basis_in, var("a" + tag, Q))
    tmp = app(gate("CX", CX), app(cast(Q2, 4), data))
    outputs = app(cast(4, Q2), tmp)
    y, e = var("v" + tag, Q), var("e" + tag, Q)
    if env_basis is not None:
        e = app(gate("env_" + tag, env_basis), e)
    write_env = app(var("z" + tag, SINK), e)
    body = let_unit(write_env, app(had, y) if x_basis else y)
    return lam("u" + tag, let_pair(outputs, "v" + tag, "e" + tag, body))


def switched(vf=None, vg=None, simplify=False):
    # Local linear names are bound ONCE outside the coherent conditional.
    f, g = var("f", END), var("g", END)
    c, y, x = var("c", Q), var("y", Q), var("x", Q)
    df, dg = dephaser("f", False, vf), dephaser("g", True, vg)
    if simplify:
        # Hand-written result of pushing the application through qif, then
        # substituting the definitions with exactly the same environment IDs.
        return await_(qif(c, app(df, app(dg,x)), app(dg,app(df,x))))
    then = lam("y", app(g, app(f, y)))
    otherwise = lam("y", app(f, app(g, y)))
    # Source QC-QC (arXiv paper) then = 1, target qif arguments are ordered 0, 1.
    hq = qif(c, otherwise, then)
    call = let_seq(hq, "h", "q", app(var("h", END), x), var("q", Q))
    result = await_(call)
    bindings = pair(df, dg)
    return let_pair(bindings, "f", "g", result)


def extract(vf=None, vg=None, verbose=False, simplify=False):
    term = switched(vf, vg, simplify)
    assert list(term.ctx) == ["af", "ag", "c", "x", "zf", "zg"]
    log = []
    value = compile_term(term, log)
    if verbose:
        print("Compiler transitions:", len(log)-1)
        print("Closed leaf dimensions:", [p[0] for op,_,_,p in log if op=="link" and p])
        print("Gate records including permutations:", len(value.u.steps))
    # Input layout (af, ag, c, x). Both auxiliary inputs are |1>.
    # The clean work of the pure backend is separate and initialised to |0>.
    inputs = np.zeros((16, 4), dtype=complex)
    inputs[12:16] = np.eye(4)
    # Machine outputs (zf, zg, target, control). Restore control-first ABI.
    return value.run_clean(inputs).reshape(2,2,2,2,4).transpose(0,1,3,2,4).reshape(2,2,4,4)


def reference():
    z = [np.diag([1,0]), np.diag([0,1])]
    x = [H @ p @ H for p in z]
    return np.array([[np.kron(z[0], f @ g) + np.kron(z[1], g @ f)
                      for g in x] for f in z])


def choi(k):
    vectors = k.reshape(4, 16)
    return vectors.T @ vectors.conj()


def plus_probability(k):
    psi = np.kron(H[:,0], np.array([1,0]))
    plus = np.kron(H[0,:], np.eye(2))
    return sum(np.linalg.norm(plus @ t @ psi)**2 for t in k.reshape(-1,4,4))


def run():
    compiled = extract(verbose=True)
    simplified = extract(verbose=True, simplify=True)
    assert np.allclose(compiled, simplified, rtol=0, atol=1e-10)
    spec = reference()
    # Change each channel's environment basis consistently across the two arms.
    rotation = np.diag([1, 1j]) @ H
    rotated = extract(H, rotation)
    # Deliberate corruption. Store results by call time in the zero arm.
    bad = compiled.copy()
    bad[:,:,0:2,:] = compiled.swapaxes(0,1)[:,:,0:2,:]
    for name, ks in [("compiled", compiled), ("simplified", simplified),
                     ("new bases", rotated), ("wrong order", bad)]:
        err = np.max(np.abs(choi(ks) - choi(spec)))
        p = plus_probability(ks)
        print(f"{name:12}  Choi max error = {err:.3g}   P(+) = {p:.8f}")
        assert np.allclose(sum(k.conj().T @ k for k in ks.reshape(4,4,4)), np.eye(4))
        if name == "wrong order":
            assert err > 1e-3 and abs(p - 0.5) < 1e-10
        else:
            assert err < 1e-10 and abs(p - 0.75) < 1e-10


if __name__ == "__main__":
    run()
