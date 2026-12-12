import Qif.Circuit

/-!
# `compile`: pure derivations to reversible circuits (`docs/architecture-plan.md` §8.1)

A value of `Γ ⊢ A` is a unitary `C : Γ⁺ A⁻ R → Γ⁻ A⁺ S` with one packed work register on each
side (tex eq. 1: `C(ψ ⊗ |0⟩_R) = V ψ ⊗ |0⟩_S`).  `compile` is a total structural recursion that
follows the fixed post-order of `qif-machine.tex` p. 3 (premises left to right; `mux`: control,
arm 0, arm 1), mirroring `compile_term` of `python/qif_machine.py`:

* leaves: `var` (routing), `unit` (empty), `gate`, `inj` (`R = N`, `S = n`), `cast` (regroup);
* `lam`, `exch`, `awaitQ`, `expose`, `assoc*`, `interch`: routing before and after;
* `pair`, `seq`, `letUnit`: parallel composition, work `r₁ r₂`;
* `mux`: control first, both arms padded to `lcm`, `Circuit.mux` with the control **last**;
* cuts `app`, `letPair`, `letSeq`: all positive ports of the cut formula `T` are connected by
  ordinary composition (producer first), then the pending negative leaves `T⁻` are closed one at a
  time, in leaf order, by `closeAll` (tex eq. 4).  The borrowed wires join the work register.
-/

namespace Qif

/-- A compiled value: `circ : Γ⁺ A⁻ ++ [r] → Γ⁻ A⁺ ++ [s]`. -/
structure Compiled (Γ : Ctx) (a : Ty) where
  /-- Packed work input dimension (`R`). -/
  r : Nat
  /-- Packed work output dimension (`S`). -/
  s : Nat
  circ : Circuit (inputs Γ a ++ [r]) (outputs Γ a ++ [s])

namespace Compiled

open Circuit

/-- The work input register as a port list. -/
def workIn (v : Compiled Γ a) : Ports := [v.r]
/-- The work output register as a port list. -/
def workOut (v : Compiled Γ a) : Ports := [v.s]

/-- A value without work. -/
def ofCore (c : Circuit (inputs Γ a) (outputs Γ a)) : Compiled Γ a :=
  ⟨1, 1, par c (id [1])⟩

/-- Route the program ports before and after, keeping the work register. -/
def reshape {Δ : Ctx} {b : Ty} (pre : Circuit (inputs Δ b) (inputs Γ a))
    (post : Circuit (outputs Γ a) (outputs Δ b)) (v : Compiled Γ a) : Compiled Δ b :=
  ⟨v.r, v.s, par pre (id [v.r]) ⨾ v.circ ⨾ par post (id [v.s])⟩

end Compiled

namespace Circuit

/-- `[a·b] → [a, b]` (big-endian unpacking of a work register). -/
def unpack (a b : Nat) : Circuit [a * b] [a, b] := regroup _ _ (by simp)
/-- `[a, b] → [a·b]`. -/
def pack (a b : Nat) : Circuit [a, b] [a * b] := regroup _ _ (by simp)

/-- Parallel composition of two values whose contexts are interleaved by `s` (Python
`parallel`). -/
def parallel {Γ Γ₁ Γ₂ : Ctx} (s : Split Γ Γ₁ Γ₂) {An Ap Bn Bp : Ports} {r₁ s₁ r₂ s₂ : Nat}
    (c₁ : Circuit ((ctxPorts true Γ₁ ++ An) ++ [r₁]) ((ctxPorts false Γ₁ ++ Ap) ++ [s₁]))
    (c₂ : Circuit ((ctxPorts true Γ₂ ++ Bn) ++ [r₂]) ((ctxPorts false Γ₂ ++ Bp) ++ [s₂])) :
    Circuit ((ctxPorts true Γ ++ (An ++ Bn)) ++ [r₁ * r₂])
      ((ctxPorts false Γ ++ (Ap ++ Bp)) ++ [s₁ * s₂]) :=
  par (par (routeSplit true s) (id (An ++ Bn))) (unpack r₁ r₂) ⨾
  shuffle [ctxPorts true Γ₁, ctxPorts true Γ₂, An, Bn, [r₁], [r₂]] [0, 1, 2]
    (by blocks) (by blocks) ⨾
  par c₁ c₂ ⨾
  shuffle [ctxPorts false Γ₁, Ap, [s₁], ctxPorts false Γ₂, Bp, [s₂]] [0, 2, 0, 1]
    (by blocks) (by blocks) ⨾
  par (par (routeSplitInv false s) (id (Ap ++ Bp))) (pack s₁ s₂)

/-- A cut on `T` (tex p. 3, Python `start_cut` + `link`).  `s` splits the conclusion's context
into the consumer's (first) and the producer's.  The consumer has the boundary of a curried
`T ⊸ Z`.  Returns `U` with the pending block `T⁻` first, before closure. -/
def cutOpen {Γ Γq Γp : Ctx} (s : Split Γ Γq Γp) {Tn Tp Zn Zp : Ports} {rp sp rq sq : Nat}
    (P : Circuit ((ctxPorts true Γp ++ Tn) ++ [rp]) ((ctxPorts false Γp ++ Tp) ++ [sp]))
    (Qc : Circuit ((ctxPorts true Γq ++ (Tp ++ Zn)) ++ [rq]) ((ctxPorts false Γq ++ (Tn ++ Zp)) ++ [sq])) :
    Circuit (Tn ++ ((ctxPorts true Γ ++ Zn) ++ [rp, rq])) (Tn ++ ((ctxPorts false Γ ++ Zp) ++ [sp, sq])) :=
  par (id Tn) (par (par (routeSplit true s) (id Zn)) (id [rp, rq])) ⨾
  shuffle [Tn, ctxPorts true Γq, ctxPorts true Γp, Zn, [rp], [rq]] [2, 0, 2]
    (by blocks) (by blocks) ⨾
  par P (id ((ctxPorts true Γq ++ Zn) ++ [rq])) ⨾
  shuffle [ctxPorts false Γp, Tp, [sp], ctxPorts true Γq, Zn, [rq]] [3, 1, 2, 2]
    (by blocks) (by blocks) ⨾
  par Qc (id (ctxPorts false Γp ++ [sp])) ⨾
  shuffle [ctxPorts false Γq, Tn, Zp, [sq], ctxPorts false Γp, [sp]] [1, 0, 2, 0, 1]
    (by blocks) (by blocks) ⨾
  par (id Tn) (par (par (routeSplitInv false s) (id Zp)) (id [sp, sq]))

end Circuit

open Circuit

/-- Pack the work registers and the borrowed wires of a closed cut into one register each. -/
def Compiled.ofClosed {Γ : Ctx} {Z : Ty} {Tn : Ports} {rp sp rq sq : Nat}
    (C : Circuit (((ctxPorts true Γ ++ Z.ports false) ++ [rp, rq]) ++ borrow Tn)
      (((ctxPorts false Γ ++ Z.ports true) ++ [sp, sq]) ++ borrow Tn)) : Compiled Γ Z :=
  ⟨rp * rq * (borrow Tn).prod, sp * sq * (borrow Tn).prod,
    regroup _ (((ctxPorts true Γ ++ Z.ports false) ++ [rp, rq]) ++ borrow Tn)
        (by simp [inputs, List.prod_append, Nat.mul_assoc]) ⨾
      C ⨾
      regroup (((ctxPorts false Γ ++ Z.ports true) ++ [sp, sq]) ++ borrow Tn) _
        (by simp [outputs, List.prod_append, Nat.mul_assoc])⟩

/-- Close the pending leaves of a cut (`closeAll`, one leaf per link step) and pack all work
into one register. -/
def Compiled.ofCut {Γ : Ctx} {Z : Ty} {Tn : Ports} {rp sp rq sq : Nat}
    (U : Circuit (Tn ++ ((ctxPorts true Γ ++ Z.ports false) ++ [rp, rq]))
      (Tn ++ ((ctxPorts false Γ ++ Z.ports true) ++ [sp, sq]))) : Compiled Γ Z :=
  Compiled.ofClosed (closeAll Tn U)

/-- Work dimensions of padded `mux` arms agree (tex §4: `s = s_b k_b` is independent of `b`). -/
theorem mux_work_eq {X Y : Ports} {r₀ s₀ r₁ s₁ : Nat} (hY : 0 < Y.prod)
    (c₀ : Circuit (X ++ [r₀]) (Y ++ [s₀])) (c₁ : Circuit (X ++ [r₁]) (Y ++ [s₁])) :
    s₁ * (Nat.lcm r₀ r₁ / r₁) = s₀ * (Nat.lcm r₀ r₁ / r₀) := by
  have h₀ := Circuit.prod_eq c₀
  have h₁ := Circuit.prod_eq c₁
  simp only [List.prod_append, List.prod_cons, List.prod_nil, Nat.mul_one] at h₀ h₁
  have d₀ : r₀ * (Nat.lcm r₀ r₁ / r₀) = Nat.lcm r₀ r₁ := Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)
  have d₁ : r₁ * (Nat.lcm r₀ r₁ / r₁) = Nat.lcm r₀ r₁ := Nat.mul_div_cancel' (Nat.dvd_lcm_right _ _)
  apply Nat.eq_of_mul_eq_mul_left hY
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← h₀, ← h₁, Nat.mul_assoc, Nat.mul_assoc, d₀, d₁]

/-- Pad an arm to the common work dimension `lcm r₀ r₁`. -/
def padArm {X Y : Ports} {rb sb : Nat} (r : Nat) (hr : rb * (r / rb) = r)
    (B : Circuit (X ++ [rb]) (Y ++ [sb])) : Circuit (X ++ [r]) (Y ++ [sb * (r / rb)]) :=
  recast (by rw [hr]) ⨾ pad B (r / rb)

/-- Coherent control of two compiled arms by a compiled control (tex §4, Python `controlled`). -/
def Compiled.muxV {Γ Γ₀ Δ : Ctx} {a : Ty} (sp : Split Γ Γ₀ Δ) (vc : Compiled Γ₀ Q)
    (v₀ v₁ : Compiled Δ a) : Compiled Γ (.seq a Q) :=
  let r := Nat.lcm v₀.r v₁.r
  let arm₀ := padArm r (Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)) v₀.circ
  let arm₁ := padArm r (Nat.mul_div_cancel' (Nat.dvd_lcm_right _ _)) v₁.circ
  let arm₁' : Circuit (inputs Δ a ++ [r]) (outputs Δ a ++ [v₀.s * (r / v₀.r)]) :=
    arm₁ ⨾ recast (by rw [mux_work_eq (outputs_prod_pos Δ a) v₀.circ v₁.circ])
  ⟨vc.r * r, vc.s * (v₀.s * (r / v₀.r)),
    par (par (routeSplit true sp) (Circuit.id (a.ports false ++ []))) (unpack vc.r r) ⨾
    shuffle [ctxPorts true Γ₀, ctxPorts true Δ, a.ports false, [vc.r], [r]] [0, 2]
      (by blocks) (by blocks) ⨾
    par vc.circ (Circuit.id ((ctxPorts true Δ ++ a.ports false) ++ [r])) ⨾
    shuffle [ctxPorts false Γ₀, [2], [vc.s], ctxPorts true Δ, a.ports false, [r]] [0, 1, 1, 1, 1]
      (by blocks) (by blocks) ⨾
    par (Circuit.id (ctxPorts false Γ₀ ++ [vc.s])) (mux arm₀ arm₁') ⨾
    shuffle [ctxPorts false Γ₀, [vc.s], ctxPorts false Δ, a.ports true, [v₀.s * (r / v₀.r)], [2]]
      [0, 1, 1, 2] (by blocks) (by blocks) ⨾
    par (par (routeSplitInv false sp) (Circuit.id (a.ports true ++ [2]))) (pack vc.s (v₀.s * (r / v₀.r)))⟩

/-- `cast a b`: regroup the positive and the negative ports (Python `perm((P,N),(1,0))`). -/
def castCore (a b : Ty) (h : a.norm = b.norm) :
    Circuit (inputs [] (.arr a b)) (outputs [] (.arr a b)) :=
  regroup _ [(a.ports true).prod, (b.ports false).prod] (by simp [inputs, ctxPorts, Ty.ports, List.prod_append]) ⨾
  bswap [(a.ports true).prod] [(b.ports false).prod] ⨾
  regroup [(b.ports false).prod, (a.ports true).prod] _
    (by simp [outputs, ctxPorts, Ty.ports, List.prod_append, Ty.ports_prod_of_norm h])

/-! ## One combinator per typing rule

`compileM` (below) and the small-step machine (`Qif/Machine.lean`) both use exactly these
combinators, so the machine's `build` steps produce the same values as `compile`
(`QifProof/Machine.lean`, `Machine.run_eq_compile`). -/

namespace Compiled

/-- `var`: straight routing `a⁺ a⁻ → a⁻ a⁺`. -/
def varV (a : Ty) : Compiled [a] a :=
  .ofCore (shuffle [a.ports true, a.ports false] [1] (by simp [inputs, ctxPorts]; blocks)
    (by simp [outputs, ctxPorts]; blocks))

/-- `unit`: the empty circuit. -/
def unitV : Compiled [] .one := .ofCore (Circuit.id [])

/-- A gate is its own gate list. -/
def gateV (g : Gate) : Compiled [] (.arr g.ty g.ty) :=
  .ofCore (recast (by cases g <;> rfl) ⨾ gate g ⨾ recast (by cases g <;> rfl))

/-- `inj n N`: `R = N`, `S = n`. -/
def injV (n N : Nat) (hn : 0 < n) (h : n ≤ N) :
    Compiled [] (.arr (.qudit n hn) (.qudit N (Nat.lt_of_lt_of_le hn h))) :=
  ⟨N, n, injCircuit n N⟩

/-- `cast a b`: mixed-radix regrouping. -/
def castV (a b : Ty) (h : a.norm = b.norm) : Compiled [] (.arr a b) := .ofCore (castCore a b h)

/-- `exch e`: permute the context ports. -/
def exchV {Γ Δ : Ctx} {a : Ty} (e : Exchange Γ Δ) (v : Compiled Γ a) : Compiled Δ a :=
  v.reshape (par (adjoint (routeExch true e)) (Circuit.id (a.ports false)))
    (par (routeExch false e) (Circuit.id (a.ports true)))

/-- `λ`: the bound ports become domain ports. -/
def lamV {Γ : Ctx} {a b : Ty} (v : Compiled (a :: Γ) b) : Compiled Γ (.arr a b) :=
  v.reshape
    (shuffle [ctxPorts true Γ, a.ports true, b.ports false] [1]
      (by simp [inputs, Ty.ports]; blocks) (by simp [inputs, ctxPorts]; blocks))
    (shuffle [a.ports false, ctxPorts false Γ, b.ports true] [1]
      (by simp [outputs, ctxPorts]; blocks) (by simp [outputs, Ty.ports]; blocks))

/-- `await`: a relabelling (same ports). -/
def awaitV {Γ : Ctx} {a b : Ty} (v : Compiled Γ (.seq a b)) : Compiled Γ (.tensor a b) :=
  ⟨v.r, v.s, v.circ⟩

/-- `expose`: a relabelling. -/
def exposeV {Γ : Ctx} {a b c : Ty} (v : Compiled Γ (.arr a (.seq b c))) :
    Compiled Γ (.seq (.arr a b) c) :=
  v.reshape (recast (by simp [inputs, Ty.ports])) (recast (by simp [outputs, Ty.ports]))

/-- Associator `(a ◁ b) ◁ c → a ◁ (b ◁ c)`: a relabelling. -/
def assocLV {Γ : Ctx} {a b c : Ty} (v : Compiled Γ (.seq (.seq a b) c)) :
    Compiled Γ (.seq a (.seq b c)) :=
  v.reshape (recast (by simp [inputs, Ty.ports])) (recast (by simp [outputs, Ty.ports]))

/-- Associator `a ◁ (b ◁ c) → (a ◁ b) ◁ c`: a relabelling. -/
def assocRV {Γ : Ctx} {a b c : Ty} (v : Compiled Γ (.seq a (.seq b c))) :
    Compiled Γ (.seq (.seq a b) c) :=
  v.reshape (recast (by simp [inputs, Ty.ports])) (recast (by simp [outputs, Ty.ports]))

/-- Interchange: permute the ports of both lists. -/
def interchV {Γ : Ctx} {a b c d : Ty} (v : Compiled Γ (.tensor (.seq a c) (.seq b d))) :
    Compiled Γ (.seq (.tensor a b) (.tensor c d)) :=
  v.reshape
    (shuffle [ctxPorts true Γ, a.ports false, b.ports false, c.ports false, d.ports false]
      [0, 0, 1] (by simp [inputs, Ty.ports]; blocks) (by simp [inputs, Ty.ports]; blocks))
    (shuffle [ctxPorts false Γ, a.ports true, c.ports true, b.ports true, d.ports true]
      [0, 0, 1] (by simp [outputs, Ty.ports]; blocks) (by simp [outputs, Ty.ports]; blocks))

/-- Tensor introduction: parallel composition. -/
def pairV {Γ Γ₁ Γ₂ : Ctx} {a b : Ty} (s : Split Γ Γ₁ Γ₂) (v₁ : Compiled Γ₁ a)
    (v₂ : Compiled Γ₂ b) : Compiled Γ (.tensor a b) :=
  ⟨v₁.r * v₂.r, v₁.s * v₂.s, parallel s v₁.circ v₂.circ⟩

/-- Seq introduction: parallel composition. -/
def seqV {Γ Γ₁ Γ₂ : Ctx} {a b : Ty} (s : Split Γ Γ₁ Γ₂) (v₁ : Compiled Γ₁ a)
    (v₂ : Compiled Γ₂ b) : Compiled Γ (.seq a b) :=
  ⟨v₁.r * v₂.r, v₁.s * v₂.s, parallel s v₁.circ v₂.circ⟩

/-- Unit elimination: parallel composition. -/
def letUnitV {Γ Γ₁ Γ₂ : Ctx} {c : Ty} (s : Split Γ Γ₁ Γ₂) (v₁ : Compiled Γ₁ .one)
    (v₂ : Compiled Γ₂ c) : Compiled Γ c :=
  ⟨v₁.r * v₂.r, v₁.s * v₂.s, parallel s v₁.circ v₂.circ⟩

/-- The open cut of an application `M N` (cut formula: the argument type `A`); the pending
block `A⁻` comes first. -/
def appU {Γ Γ₁ Γ₂ : Ctx} {A B : Ty} (s : Split Γ Γ₁ Γ₂) (vf : Compiled Γ₁ (.arr A B))
    (vx : Compiled Γ₂ A) :
    Circuit (A.ports false ++ ((ctxPorts true Γ ++ B.ports false) ++ [vx.r, vf.r]))
      (A.ports false ++ ((ctxPorts false Γ ++ B.ports true) ++ [vx.s, vf.s])) :=
  cutOpen s vx.circ vf.circ

/-- The curried consumer of `let x ⊗ y = M in N`. -/
def letPairQ {Γ₂ : Ctx} {A B C : Ty} (vn : Compiled (A :: B :: Γ₂) C) :
    Circuit ((ctxPorts true Γ₂ ++ ((A.ports true ++ B.ports true) ++ C.ports false)) ++ [vn.r])
      ((ctxPorts false Γ₂ ++ ((A.ports false ++ B.ports false) ++ C.ports true)) ++ [vn.s]) :=
  shuffle [ctxPorts true Γ₂, A.ports true, B.ports true, C.ports false, [vn.r]] [1, 1]
    (by blocks) (by simp [inputs, ctxPorts]; blocks) ⨾
  vn.circ ⨾
  shuffle [A.ports false, B.ports false, ctxPorts false Γ₂, C.ports true, [vn.s]] [2]
    (by simp [outputs, ctxPorts]; blocks) (by blocks)

/-- The open cut of `let x ⊗ y = M in N` (cut formula `A ⊗ B`). -/
def letPairU {Γ Γ₁ Γ₂ : Ctx} {A B C : Ty} (s : Split Γ Γ₁ Γ₂) (vm : Compiled Γ₁ (.tensor A B))
    (vn : Compiled (A :: B :: Γ₂) C) :
    Circuit ((A.ports false ++ B.ports false) ++
        ((ctxPorts true Γ ++ C.ports false) ++ [vm.r, vn.r]))
      ((A.ports false ++ B.ports false) ++
        ((ctxPorts false Γ ++ C.ports true) ++ [vm.s, vn.s])) :=
  cutOpen s.comm vm.circ (letPairQ vn)

/-- The curried consumer of `let x ◁ y = M in (N₁ ◁ N₂)`: both bodies in parallel. -/
def letSeqQ {Γ₂ Δ Θ : Ctx} {A B C D : Ty} (s' : Split Γ₂ Δ Θ) (v₁ : Compiled (A :: Δ) C)
    (v₂ : Compiled (B :: Θ) D) :
    Circuit ((ctxPorts true Γ₂ ++ ((A.ports true ++ B.ports true) ++
          (C.ports false ++ D.ports false))) ++ [v₁.r * v₂.r])
        ((ctxPorts false Γ₂ ++ ((A.ports false ++ B.ports false) ++
          (C.ports true ++ D.ports true))) ++ [v₁.s * v₂.s]) :=
  par (par (routeSplit true s') (Circuit.id _)) (unpack v₁.r v₂.r) ⨾
  shuffle [ctxPorts true Δ, ctxPorts true Θ, A.ports true, B.ports true, C.ports false,
      D.ports false, [v₁.r], [v₂.r]] [2, 0, 2, 3, 1] (by blocks)
    (by simp [inputs, ctxPorts]; blocks) ⨾
  par v₁.circ v₂.circ ⨾
  shuffle [A.ports false, ctxPorts false Δ, C.ports true, [v₁.s], B.ports false,
      ctxPorts false Θ, D.ports true, [v₂.s]] [1, 4, 0, 2, 0, 1]
    (by simp [outputs, ctxPorts]; blocks) (by blocks) ⨾
  par (par (routeSplitInv false s') (Circuit.id _)) (pack v₁.s v₂.s)

/-- The open cut of `let x ◁ y = M in (N₁ ◁ N₂)` (cut formula `A ◁ B`). -/
def letSeqU {Γ Γ₁ Γ₂ Δ Θ : Ctx} {A B C D : Ty} (s : Split Γ Γ₁ Γ₂) (s' : Split Γ₂ Δ Θ)
    (vm : Compiled Γ₁ (.seq A B)) (v₁ : Compiled (A :: Δ) C) (v₂ : Compiled (B :: Θ) D) :
    Circuit ((A.ports false ++ B.ports false) ++
        ((ctxPorts true Γ ++ (C.ports false ++ D.ports false)) ++ [vm.r, v₁.r * v₂.r]))
      ((A.ports false ++ B.ports false) ++
        ((ctxPorts false Γ ++ (C.ports true ++ D.ports true)) ++ [vm.s, v₁.s * v₂.s])) :=
  cutOpen s.comm vm.circ (letSeqQ s' v₁ v₂)

/-- Application: open cut, then close `A⁻` leaf by leaf. -/
def appV {Γ Γ₁ Γ₂ : Ctx} {A B : Ty} (s : Split Γ Γ₁ Γ₂) (vf : Compiled Γ₁ (.arr A B))
    (vx : Compiled Γ₂ A) : Compiled Γ B :=
  ofCut (appU s vf vx)

/-- Tensor elimination. -/
def letPairV {Γ Γ₁ Γ₂ : Ctx} {A B C : Ty} (s : Split Γ Γ₁ Γ₂) (vm : Compiled Γ₁ (.tensor A B))
    (vn : Compiled (A :: B :: Γ₂) C) : Compiled Γ C :=
  ofCut (Z := C) (letPairU s vm vn)

/-- Seq elimination. -/
def letSeqV {Γ Γ₁ Γ₂ Δ Θ : Ctx} {A B C D : Ty} (s : Split Γ Γ₁ Γ₂) (s' : Split Γ₂ Δ Θ)
    (vm : Compiled Γ₁ (.seq A B)) (v₁ : Compiled (A :: Δ) C) (v₂ : Compiled (B :: Θ) D) :
    Compiled Γ (.seq C D) :=
  ofCut (Z := .seq C D) (letSeqU s s' vm v₁ v₂)

end Compiled

/-- The compiler, structurally recursive (kernel-evaluable); the mode equation rules out
the C-only rules.  Each clause is one combinator of the namespace `Compiled`. -/
def compileM : {m : Mode} → {Γ : Ctx} → {a : Ty} → Term m Γ a → m = .q → Compiled Γ a
  | _, _, _, .var a _, rfl => Compiled.varV a
  | _, _, _, .unit, rfl => Compiled.unitV
  | _, _, _, .gate g, rfl => Compiled.gateV g
  | _, _, _, .inj n N hn h, rfl => Compiled.injV n N hn h
  | _, _, _, .cast a b h _ _, rfl => Compiled.castV a b h
  | _, _, _, .exch e t, rfl => Compiled.exchV e (compileM t rfl)
  | _, _, _, .lam t, rfl => Compiled.lamV (compileM t rfl)
  | _, _, _, .awaitQ _ t, rfl => Compiled.awaitV (compileM t rfl)
  | _, _, _, .expose _ t, rfl => Compiled.exposeV (compileM t rfl)
  | _, _, _, .assocL t, rfl => Compiled.assocLV (compileM t rfl)
  | _, _, _, .assocR t, rfl => Compiled.assocRV (compileM t rfl)
  | _, _, _, .interch t, rfl => Compiled.interchV (compileM t rfl)
  | _, _, _, .pair s t u, rfl => Compiled.pairV s (compileM t rfl) (compileM u rfl)
  | _, _, _, .seq s t u, rfl => Compiled.seqV s (compileM t rfl) (compileM u rfl)
  | _, _, _, .letUnit s t u, rfl => Compiled.letUnitV s (compileM t rfl) (compileM u rfl)
  | _, _, _, .mux s c t e, rfl => Compiled.muxV s (compileM c rfl) (compileM t rfl) (compileM e rfl)
  | _, _, _, .app s f x, rfl => Compiled.appV s (compileM f rfl) (compileM x rfl)
  | _, _, _, .letPair s M N, rfl => Compiled.letPairV s (compileM M rfl) (compileM N rfl)
  | _, _, _, .letSeq s s' M N₁ N₂, rfl =>
    Compiled.letSeqV s s' (compileM M rfl) (compileM N₁ rfl) (compileM N₂ rfl)

/-- The compiler (Q-mode derivations only; C-mode terms are first dilated). -/
def compile {Γ : Ctx} {a : Ty} (t : Term .q Γ a) : Compiled Γ a := compileM t rfl

/-- Number of negative-port closures performed by `compile` (one per pending leaf of each cut). -/
def Term.closures {m : Mode} {Γ : Ctx} {a : Ty} : Term m Γ a → Nat
  | .var .. | .unit | .gate _ | .inj .. | .cast .. | .meas | .bconst _ | .ket _ => 0
  | .exch _ t | .lam t | .awaitQ _ t | .expose _ t | .assocL t | .assocR t | .interch t
  | .embed _ _ t | .glob _ t => t.closures
  | .pair _ t u | .seq _ t u | .letUnit _ t u => t.closures + u.closures
  | .mux _ c t e | .cif _ _ c t e => c.closures + t.closures + e.closures
  | .app (a := A) _ f x => f.closures + x.closures + (A.ports false).length
  | .letPair (a := A) (b := B) _ M N =>
    M.closures + N.closures + (A.ports false ++ B.ports false).length
  | .letSeq (a := A) (b := B) _ _ M N₁ N₂ =>
    M.closures + N₁.closures + N₂.closures + (A.ports false ++ B.ports false).length

end Qif
