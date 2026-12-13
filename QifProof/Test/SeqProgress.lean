import QifProof.Machine.Root

/-!
# Worked higher-order finite compilation examples (`docs/operational-semantics.tex` §4)

Each example is compiled by the executable machine compiler and the resulting flat circuit is
checked by the kernel (`decide +kernel`).  The generic theorem `compileQ_lower` then shows,
for **every** scalar type with the standard Clifford+T interpretation, that the displayed flat
circuit computes the denotational semantics of the source derivation.

Opaque unary names are instantiated by distinct non-self-adjoint gates (`F₀ = S`, `F₁ = T`,
`U = H`, `G₀ = X`, `G₁ = Y`); the flat circuits contain exactly these symbols, in the time order
of the notes, and nothing else (no inverses, no extra qubits, no closure ancillas).

* **Trace I** (p. 15): `assocR (letSeq(qif(c;F₀,F₁); h.h, q.qif(Uq;G₀,G₁)))` reads, in time
  order, as `case_c(F₀,F₁)(x)`, `c' ← U(c)`, `case_{c'}(G₀,G₁)(y)`.
* **Trace II** (p. 16): `g : D ⊸ Q ⊢ await(letSeq(expose(f); h.g h, q.q))` with
  `f = λx.qif(Ux;F₀,F₁)` reads as `(x,y,z) ↦ (v; z, c)`; instantiating `g = λh.(h x) y` gives
  `(x,y) ↦ (v, c)`.
* **Trace III** (p. 17): `assocL (qif(c; [F₀|G₀], [F₁|G₁]))` reads as
  `[case(L₀,L₁) | [case(R₀,R₁) | J_Q]]`: both stages stay controlled by the same wire `c`.
-/

namespace Qif.Test.SeqProgress

open Term Basis

abbrev H : Ty := .arr Q Q
abbrev D : Ty := .arr Q H

/-- Fuel used by the tests (far more than needed). -/
abbrev fuel : Nat := 100000

/-- Executable check: the derivation compiles and lowers to `f`. -/
def compilesTo {Γ : Ctx} {a : Ty} (t : Term .q Γ a) (f : FlatCircuit) : Bool :=
  match compileQ fuel t with
  | .error _ => false
  | .ok c =>
    match lower c.circ with
    | .ok f' => decide (f' = f)
    | .error _ => false

theorem compilesTo_spec {Γ : Ctx} {a : Ty} {t : Term .q Γ a} {f : FlatCircuit}
    (h : compilesTo t f = true) : ∃ c, compileQ fuel t = .ok c ∧ lower c.circ = .ok f := by
  unfold compilesTo at h
  split at h
  · cases h
  · rename_i c hc
    split at h
    · rename_i f' hf
      exact ⟨c, hc, by rw [hf, of_decide_eq_true h]⟩
    · cases h

/-- A kernel-checked flat circuit computes the semantics of the source derivation. -/
theorem flat_sem {K : Type} [Scalar K] [CliffordT K] {Γ : Ctx} {a : Ty} {t : Term .q Γ a}
    {f : FlatCircuit} (h : compilesTo t f = true) :
    ∃ c : Compiled Γ a, compileQ fuel t = .ok c ∧ ∀ (γ : CAsn Γ) (β : Asn a),
      (f.denote : Mat K _ _)
        (FlatCircuit.place f.nQubits f.outputs (append (CAsn.outB Γ γ) β.1 : Basis (outputs Γ a)))
        (FlatCircuit.place f.nQubits f.inputs
          (append (append (CAsn.inB Γ γ) β.2 : Basis (inputs Γ a)) (zeroIn c.z) :
            Basis (inputs Γ a ++ qs c.z))) = sem t γ β := by
  obtain ⟨c, hc, hf⟩ := compilesTo_spec h
  obtain ⟨f', hf', hsem⟩ := compileQ_lower (K := K) hc
  rw [hf] at hf'
  cases hf'
  exact ⟨c, hc, hsem⟩

/-- A flat gate with an optional `(qubit, polarity)` control. -/
abbrev fg (g : QGate) (ctrls : List (Nat × Bool)) (target : Nat) : FlatGate := ⟨g, ctrls, [target]⟩

/-! ## Trace I (p. 15): the changing control under right association -/

/-- `c : Q ⊢ letSeq(qif(c;F₀,F₁); h.h, q.qif(Uq;G₀,G₁)) : H ◁ (H ◁ Q)`. -/
def traceI : Term .q [Q] (.seq H (.seq H Q)) :=
  letSeq' (mux' (varQ Q) (gate .s) (gate .t)) (varQ H)
    (mux' (app' (gate .h) (varQ Q)) (gate .x) (gate .y))

/-- Wires: `c = q0`, `x = q1`, `y = q2`; outputs `(x', y', c')`. -/
def traceIFlat : FlatCircuit :=
  { nQubits := 3,
    gates := [fg .s [(0, false)] 1, fg .t [(0, true)] 1,   -- case_c(F₀,F₁)(x)
              fg .h [] 0,                                   -- c' ← U(c)
              fg .x [(0, false)] 2, fg .y [(0, true)] 2],   -- case_{c'}(G₀,G₁)(y)
    inputs := [0, 1, 2], outputs := [1, 2, 0], inDims := [2, 2, 2], outDims := [2, 2, 2] }

theorem traceI_compiles : compilesTo (.assocR traceI) traceIFlat = true := by decide +kernel

theorem traceI_sem {K : Type} [Scalar K] [CliffordT K] :
    ∃ c, compileQ fuel (.assocR traceI) = .ok c ∧ ∀ γ β,
      (traceIFlat.denote : Mat K _ _)
        (FlatCircuit.place 3 [1, 2, 0] (append (CAsn.outB [Q] γ) β.1 : Basis (outputs [Q] _)))
        (FlatCircuit.place 3 [0, 1, 2]
          (append (append (CAsn.inB [Q] γ) β.2 : Basis (inputs [Q] _)) (zeroIn c.z) :
            Basis (inputs [Q] _ ++ qs c.z))) = sem (.assocR traceI) γ β :=
  flat_sem traceI_compiles

/-! ## Trace II (p. 16): exposure through an unknown client -/

/-- `f = λx. qif(Ux; F₀, F₁) : Q ⊸ (H ◁ Q)`. -/
def traceIIf : Term .q [] (.arr Q (.seq H Q)) :=
  .lam (mux' (app' (gate .h) (varQ Q)) (gate .s) (gate .t))

/-- `g : D ⊸ Q ⊢ await(letSeq(expose(f); h. g h, q. q)) : Q ⊗ Q`. -/
def traceII : Term .q [.arr D Q] (.tensor Q Q) :=
  .awaitQ (by decide)
    (letSeq' (.expose (by decide) traceIIf) (.exch .swap (app' (varQ (.arr D Q)) (varQ D)))
      (varQ Q))

/-- Wires: the client's `D⁻ = (x, y)` and `Q⁺ = z` are `q0, q1, q2`.  `U` runs on `x` (giving
the control `c`), `F₀/F₁` are guarded on `y` (giving `v`).  Outputs: the client's `D⁺ = v`,
then the result `(z, c)`. -/
def traceIIFlat : FlatCircuit :=
  { nQubits := 3,
    gates := [fg .h [] 0, fg .s [(0, false)] 1, fg .t [(0, true)] 1],
    inputs := [0, 1, 2], outputs := [1, 2, 0], inDims := [2, 2, 2], outDims := [2, 2, 2] }

theorem traceII_compiles : compilesTo traceII traceIIFlat = true := by decide +kernel

theorem traceII_sem {K : Type} [Scalar K] [CliffordT K] :
    ∃ c, compileQ fuel traceII = .ok c ∧ ∀ γ β,
      (traceIIFlat.denote : Mat K _ _)
        (FlatCircuit.place 3 [1, 2, 0] (append (CAsn.outB _ γ) β.1 : Basis (outputs [.arr D Q] _)))
        (FlatCircuit.place 3 [0, 1, 2]
          (append (append (CAsn.inB _ γ) β.2 : Basis (inputs [.arr D Q] _)) (zeroIn c.z) :
            Basis (inputs [.arr D Q] _ ++ qs c.z))) = sem traceII γ β :=
  flat_sem traceII_compiles

/-- The client `g = λh. (h x) y` on two ordinary input wires. -/
def traceIIg : Term .q [Q, Q] (.arr D Q) := .lam (app' (app' (varQ D) (varQ Q)) (varQ Q))

/-- Trace II with the client instantiated: `x, y ⊢ (λg. …) (λh. (h x) y) : Q ⊗ Q`. -/
def traceIIInst : Term .q [Q, Q] (.tensor Q Q) := app' (.lam traceII) traceIIg

/-- Wires `x = q0`, `y = q1`; outputs `(v, c)`. -/
def traceIIInstFlat : FlatCircuit :=
  { nQubits := 2,
    gates := [fg .h [] 0, fg .s [(0, false)] 1, fg .t [(0, true)] 1],
    inputs := [0, 1], outputs := [1, 0], inDims := [2, 2], outDims := [2, 2] }

theorem traceIIInst_compiles : compilesTo traceIIInst traceIIInstFlat = true := by decide +kernel

theorem traceIIInst_sem {K : Type} [Scalar K] [CliffordT K] :
    ∃ c, compileQ fuel traceIIInst = .ok c ∧ ∀ γ β,
      (traceIIInstFlat.denote : Mat K _ _)
        (FlatCircuit.place 2 [1, 0] (append (CAsn.outB _ γ) β.1 : Basis (outputs [Q, Q] _)))
        (FlatCircuit.place 2 [0, 1]
          (append (append (CAsn.inB _ γ) β.2 : Basis (inputs [Q, Q] _)) (zeroIn c.z) :
            Basis (inputs [Q, Q] _ ++ qs c.z))) = sem traceIIInst γ β :=
  flat_sem traceIIInst_compiles

/-! ## Trace III (p. 17): a split inside a coherent choice -/

/-- `c : Q ⊢ qif(c; [F₀|G₀], [F₁|G₁]) : (H ◁ H) ◁ Q`. -/
def traceIII : Term .q [Q] (.seq (.seq H H) Q) :=
  mux' (varQ Q) (seq' (gate .s) (gate .x)) (seq' (gate .t) (gate .y))

/-- Wires `c = q0`, `x = q1`, `y = q2`: `case_c(L₀,L₁)` then `case_c(R₀,R₁)`, the control
released only at the end. -/
def traceIIIFlat : FlatCircuit :=
  { nQubits := 3,
    gates := [fg .s [(0, false)] 1, fg .t [(0, true)] 1, fg .x [(0, false)] 2, fg .y [(0, true)] 2],
    inputs := [0, 1, 2], outputs := [1, 2, 0], inDims := [2, 2, 2], outDims := [2, 2, 2] }

theorem traceIII_compiles : compilesTo (.assocL traceIII) traceIIIFlat = true := by decide +kernel

theorem traceIII_sem {K : Type} [Scalar K] [CliffordT K] :
    ∃ c, compileQ fuel (.assocL traceIII) = .ok c ∧ ∀ γ β,
      (traceIIIFlat.denote : Mat K _ _)
        (FlatCircuit.place 3 [1, 2, 0] (append (CAsn.outB [Q] γ) β.1 : Basis (outputs [Q] _)))
        (FlatCircuit.place 3 [0, 1, 2]
          (append (append (CAsn.inB [Q] γ) β.2 : Basis (inputs [Q] _)) (zeroIn c.z) :
            Basis (inputs [Q] _ ++ qs c.z))) = sem (.assocL traceIII) γ β :=
  flat_sem traceIII_compiles

/-! ## Zero preparation: an injection uses one `|0⟩` wire and no gate -/

/-- `x : Q ⊢ inj 1 2 x : qreg 2` (zero extension). -/
def injEx : Term .q [Q] (.qreg 2) := app' (inj' 1 2) (varQ Q)

theorem injEx_zero : (compileQ fuel injEx).toOption.map Compiled.z = some 1 := by decide +kernel

end Qif.Test.SeqProgress
