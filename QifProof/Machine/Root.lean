import QifProof.Machine.SoundEval
import QifProof.Machine.SoundPlan
import QifProof.Machine.SoundAp
import QifProof.Machine.SoundInvoke
import QifProof.Machine.Good
import QifProof.Machine.Exec
import QifProof.Machine.Bridge
import QifProof.Semantics.Adequacy
import QifProof.Semantics.Simplify
import QifProof.Circuit.Lower

/-!
# Correctness of the machine compiler

* `Cmd.rule_wp` / `Cmd.sound`: every rule of the machine meets its witness specification, so
  every terminating run does (`Runs.sound`);
* `normalize_sound`: the normal list of a derivation has the amplitudes of its (prepared)
  tensor; `normalize_correct` removes the preparation qubits (initialised to `|0⟩`);
* `compileQ_total` (termination: the executable compiler succeeds for every well-typed
  derivation once the step budget is large enough), `compileQ_unique` (the result does not
  depend on the budget), `compileQ_sem` / `compileQ_denote` (**semantics preservation** for
  every Q-mode derivation, including higher-order open ones), `compileQ_lower` (the flat
  lowering succeeds and denotes the same amplitudes);
* `pipeline_adequate` / `pipeline_lower_adequate`: **CPM adequacy** of the C-mode pipeline
  `dilate → (simplify) → compile → lower`.
-/

namespace Qif

open Basis Circ

/-- The all-zero basis state of `k` preparation qubits. -/
def zeroIn (k : Nat) : Basis (qs k) :=
  PrepSem.zeroB (qs k) (fun d hd => by rw [List.eq_of_mem_replicate hd]; decide)

theorem bits_zeroIn (k : Nat) : bits (zeroIn k) = List.replicate k false := by
  rw [zeroIn, bits_zeroB, List.length_replicate]

section
variable {K : Type} [Scalar K] [GateInterp K]

/-! ## Every rule meets its specification -/

theorem Cmd.rule_wp : (c : Cmd) → c.rule.WP (K := K) (Cmd.Spec (K := K) c)
  | .eval t h ρ => evalRule_wp t h ρ
  | .ap f v => apRule_wp f v
  | .bind T κ => bindRule_wp T κ
  | .invoke κ v => invokeRule_wp κ v
  | .split T => splitRule_wp T
  | .read T => readRule_wp T

/-- **Soundness of the machine**: the reply of every terminating run of a rule meets the
rule's specification. -/
theorem Cmd.sound {c : Cmd} {r : c.Reply} (h : Runs c.rule r) : Cmd.Spec (K := K) c r :=
  Runs.sound (K := K) Cmd.rule_wp h _ (Cmd.rule_wp c)

/-! ## The normal list -/

/-- **The normal list of a derivation** has the amplitudes of the prepared derivation, on the
wires `Γ⁺ Z a⁻ → a⁺ Γ⁻`. -/
theorem normalize_sound {Γ : Ctx} {A : Ty} (t : Term .q Γ A) {D : Circ (normWidth t)}
    (h : Runs (normalize t) D) (δ : CAsn (Γ ++ t.zctx)) (β : Asn A) :
    (D.amp (bits β.1 ++ bits (CAsn.outB _ δ)) (bits (CAsn.inB _ δ) ++ bits β.2) : K) =
      sem t.prep δ β := by
  refine Runs.sound (K := K) Cmd.rule_wp h
    (fun D => (Circ.amp D (bits β.1 ++ bits (CAsn.outB _ δ)) (bits (CAsn.inB _ δ) ++ bits β.2) : K) =
      sem t.prep δ β) ?_
  intro T hT D hD
  have hi := bits_inB_length _ δ
  have ho := bits_outB_length _ δ
  refine (hD _ _ β hi ho).trans ?_
  refine (hT _ _ β hi ho).trans ?_
  rw [← csum_ite_eq (Γ ++ t.zctx) δ (fun δ' => sem (K := K) t.prep δ' β)]
  refine csum_congr fun δ' => ?_
  rw [Env.W_quote _ hi ho]
  by_cases e : δ' = δ
  · subst e; simp
  · have : ¬ (bits (CAsn.inB _ δ') = bits (CAsn.inB _ δ) ∧
        bits (CAsn.outB _ δ') = bits (CAsn.outB _ δ)) :=
      fun ⟨h₁, h₂⟩ => e (CAsn.eq_of_bits h₁ h₂)
    simp [e, this]

/-- The normal list with its preparation qubits initialised to `|0⟩` has the amplitudes of the
source derivation. -/
theorem normalize_correct {Γ : Ctx} {A : Ty} (t : Term .q Γ A) {D : Circ (normWidth t)}
    (h : Runs (normalize t) D) (γ : CAsn Γ) (β : Asn A) :
    (D.amp (bits β.1 ++ bits (CAsn.outB Γ γ))
      (bits (CAsn.inB Γ γ) ++ List.replicate t.zctx.length false ++ bits β.2) : K) =
      sem t γ β := by
  have e := normalize_sound (K := K) t h (Split.join (Split.cat Γ t.zctx) γ (zeroAsn t.zctx)) β
  rw [bits_inB_cjoin, bits_outB_cjoin, bits_inB_zeroAsn, bits_outB_zeroAsn, t.zctx_cnt true,
    t.zctx_cnt false, sem_prep] at e
  simpa using e

/-! ## The executable compiler -/

/-- A successful compilation is the arranged normal list of a terminating run. -/
theorem compileQ_runs {fuel : Nat} {Γ : Ctx} {a : Ty} {t : Term .q Γ a} {c : Compiled Γ a}
    (h : compileQ fuel t = .ok c) :
    ∃ D, Runs (normalize t) D ∧ c = ⟨t.zctx.length, arrange t D, t.zctx_length⟩ := by
  unfold compileQ at h
  split at h
  · cases h
  · rename_i D hD
    obtain ⟨D', hD'⟩ := normalize_runs t
    have e := exec_eq_of_runs hD' hD
    subst e
    cases h
    exact ⟨_, hD', rfl⟩

/-- **Termination**: for every well-typed derivation the compiler succeeds once the step
budget is large enough. -/
theorem compileQ_total {Γ : Ctx} {a : Ty} (t : Term .q Γ a) :
    ∃ N, ∀ fuel, N ≤ fuel → ∃ c, compileQ fuel t = .ok c := by
  obtain ⟨D, hD⟩ := normalize_runs t
  obtain ⟨N, hN⟩ := exec_of_runs hD
  refine ⟨N, fun fuel hf => ⟨⟨t.zctx.length, arrange t D, t.zctx_length⟩, ?_⟩⟩
  unfold compileQ normalizeExec
  rw [hN fuel hf]

/-- **Determinism**: the compiled list does not depend on the step budget. -/
theorem compileQ_unique {fuel fuel' : Nat} {Γ : Ctx} {a : Ty} {t : Term .q Γ a}
    {c c' : Compiled Γ a} (h : compileQ fuel t = .ok c) (h' : compileQ fuel' t = .ok c') :
    c = c' := by
  obtain ⟨D, hD, rfl⟩ := compileQ_runs h
  obtain ⟨D', hD', rfl⟩ := compileQ_runs h'
  rw [Runs.unique hD hD']

/-- **Semantics preservation** (assignment form): with the preparation qubits initialised to
`|0⟩`, the compiled circuit has the amplitudes of the source derivation. -/
theorem compileQ_sem {fuel : Nat} {Γ : Ctx} {a : Ty} {t : Term .q Γ a} {c : Compiled Γ a}
    (h : compileQ fuel t = .ok c) (γ : CAsn Γ) (β : Asn a) :
    (c.circ.denote : Mat K _ _) (append (CAsn.outB Γ γ) β.1)
      (append (append (CAsn.inB Γ γ) β.2) (zeroIn c.z)) = sem t γ β := by
  obtain ⟨D, hD, rfl⟩ := compileQ_runs h
  refine (Compiled.circ_denote (K := K) _ _ _).trans ?_
  have e₁ : ∀ (u : Basis (ctxPorts false Γ)) (v : Basis (a.ports true)),
      bits (xs := outputs Γ a) (append u v) = bits u ++ bits v := fun u v => bits_append u v
  have e₂ : ∀ (k : Nat) (u : Basis (ctxPorts true Γ)) (v : Basis (a.ports false)) (w : Basis (qs k)),
      bits (xs := inputs Γ a ++ qs k) (append (append u v) w) = bits u ++ bits v ++ bits w :=
    fun k u v w => (bits_append (append u v) w).trans (by rw [bits_append])
  dsimp only
  rw [e₁, e₂, bits_zeroIn]
  rw [arrange_amp t D (bits_inB_length Γ γ) (bits_neg_length β.2) (List.length_replicate ..)
    (bits_pos_length β.1) (bits_outB_length Γ γ)]
  exact normalize_correct t hD γ β

/-- **Semantics preservation** (matrix form): the compiled circuit, with its preparation
qubits initialised to `|0⟩`, denotes the matrix of the source derivation. -/
theorem compileQ_denote {fuel : Nat} {Γ : Ctx} {a : Ty} {t : Term .q Γ a} {c : Compiled Γ a}
    (h : compileQ fuel t = .ok c) (y : Basis (outputs Γ a)) (x : Basis (inputs Γ a)) :
    (c.circ.denote : Mat K _ _) y (append x (zeroIn c.z)) = (denoteQ t : Mat K _ _) y x := by
  obtain ⟨y₁, y₂, rfl⟩ : ∃ y₁ y₂, y = append (xs := ctxPorts false Γ) (ys := a.ports true) y₁ y₂ :=
    ⟨_, _, (append_split (xs := ctxPorts false Γ) (ys := a.ports true) y).symm⟩
  obtain ⟨x₁, x₂, rfl⟩ : ∃ x₁ x₂, x = append (xs := ctxPorts true Γ) (ys := a.ports false) x₁ x₂ :=
    ⟨_, _, (append_split (xs := ctxPorts true Γ) (ys := a.ports false) x).symm⟩
  have e := compileQ_sem (K := K) h (CAsn.ofB Γ x₁ y₁) (y₂, x₂)
  have e' := denoteQ_apply (K := K) t (CAsn.ofB Γ x₁ y₁) (y₂, x₂)
  simp only [CAsn.inB_ofB, CAsn.outB_ofB] at e e'
  exact e.trans e'.symm

/-- The Q-mode pipeline (optional simplification, then compilation) preserves semantics. -/
theorem pipelineQ_sem {opts : Options} {Γ : Ctx} {a : Ty} {t : Term .q Γ a} {c : Compiled Γ a}
    (h : pipelineQ opts t = .ok c) (γ : CAsn Γ) (β : Asn a) :
    (c.circ.denote : Mat K _ _) (append (CAsn.outB Γ γ) β.1)
      (append (append (CAsn.inB Γ γ) β.2) (zeroIn c.z)) = sem t γ β := by
  unfold pipelineQ at h
  rw [compileQ_sem h]
  split
  · exact sem_simplify _ t γ β
  · rfl

end

/-! ## The standard interpretation: CPM adequacy and lowering -/

section
variable {K : Type} [Scalar K] [CliffordT K]

/-! ## CPM adequacy of the C-mode pipeline -/

/-- **CPM adequacy**: the CPM semantics of a C-mode derivation is the environment-weighted
doubled amplitude of the compiled circuit of its dilation. -/
theorem pipeline_adequate {opts : Options} {Γ : Ctx} {a : Ty} {t : Term .c Γ a}
    {art : CompiledProgram Γ a} (h : pipeline opts t = .ok art) (ρ ρ' : CAsn (Γ.map Ty.eraseBit))
    (β β' : Asn a.eraseBit) :
    (cpm t ρ ρ' β β' : K) = csum (env art.nIn art.nOut) (fun σ => cwt _ σ *
      ((art.compiled.circ.denote : Mat K _ _)
          (append (CAsn.outB _ (Split.cjoin _ _ ρ σ)) β.1)
          (append (append (CAsn.inB _ (Split.cjoin _ _ ρ σ)) β.2) (zeroIn art.compiled.z)) *
        star ((art.compiled.circ.denote : Mat K _ _)
          (append (CAsn.outB _ (Split.cjoin _ _ ρ' σ)) β'.1)
          (append (append (CAsn.inB _ (Split.cjoin _ _ ρ' σ)) β'.2) (zeroIn art.compiled.z))))) := by
  unfold pipeline at h
  dsimp only at h
  generalize hb : (if opts.simplify then simplify opts.budget (dilate t).body else (dilate t).body) = b
    at h
  have hsem : ∀ γ β, (sem b γ β : K) = sem (dilate t).body γ β := by
    intro γ β; subst hb; split
    · exact sem_simplify _ _ γ β
    · rfl
  split at h
  · cases h
  · rename_i c hc
    cases h
    rw [cpm_eq_dilate]
    unfold Dilated.tensor
    refine csum_congr fun σ => ?_
    rw [compileQ_sem hc, compileQ_sem hc, hsem, hsem]

/-- **Lowering**: the compiled circuit always lowers to a flat qubit circuit, which denotes the
same amplitudes on the placed wires. -/
theorem compileQ_lower {fuel : Nat} {Γ : Ctx} {a : Ty} {t : Term .q Γ a} {c : Compiled Γ a}
    (h : compileQ fuel t = .ok c) :
    ∃ f, lower c.circ = .ok f ∧ ∀ (γ : CAsn Γ) (β : Asn a),
      (f.denote : Mat K _ _)
        (FlatCircuit.place f.nQubits f.outputs (append (CAsn.outB Γ γ) β.1 : Basis (outputs Γ a)))
        (FlatCircuit.place f.nQubits f.inputs
          (append (append (CAsn.inB Γ γ) β.2 : Basis (inputs Γ a)) (zeroIn c.z) :
            Basis (inputs Γ a ++ qs c.z))) = sem t γ β := by
  obtain ⟨f, hf⟩ := c.lower_ok
  exact ⟨f, hf, fun γ β => (lower_denote hf _ _).trans (compileQ_sem h γ β)⟩

/-- **CPM adequacy** through `dilate → (simplify) → compile → lower`. -/
theorem pipeline_lower_adequate {opts : Options} {Γ : Ctx} {a : Ty} {t : Term .c Γ a}
    {art : CompiledProgram Γ a} (h : pipeline opts t = .ok art) :
    let Γ' := Γ.map Ty.eraseBit ++ env art.nIn art.nOut
    ∃ f, lower art.compiled.circ = .ok f ∧
      ∀ (ρ ρ' : CAsn (Γ.map Ty.eraseBit)) (β β' : Asn a.eraseBit),
        (cpm t ρ ρ' β β' : K) = csum (env art.nIn art.nOut) (fun σ => cwt _ σ *
          ((f.denote : Mat K _ _)
              (FlatCircuit.place f.nQubits f.outputs
                (append (CAsn.outB _ (Split.cjoin _ _ ρ σ)) β.1 : Basis (outputs Γ' a.eraseBit)))
              (FlatCircuit.place f.nQubits f.inputs
                (append (append (CAsn.inB _ (Split.cjoin _ _ ρ σ)) β.2 : Basis (inputs Γ' a.eraseBit))
                  (zeroIn art.compiled.z) : Basis (inputs Γ' a.eraseBit ++ qs art.compiled.z))) *
            star ((f.denote : Mat K _ _)
              (FlatCircuit.place f.nQubits f.outputs
                (append (CAsn.outB _ (Split.cjoin _ _ ρ' σ)) β'.1 : Basis (outputs Γ' a.eraseBit)))
              (FlatCircuit.place f.nQubits f.inputs
                (append (append (CAsn.inB _ (Split.cjoin _ _ ρ' σ)) β'.2 :
                    Basis (inputs Γ' a.eraseBit))
                  (zeroIn art.compiled.z) : Basis (inputs Γ' a.eraseBit ++ qs art.compiled.z)))))) := by
  intro Γ'
  obtain ⟨f, hf⟩ := art.compiled.lower_ok
  refine ⟨f, hf, fun ρ ρ' β β' => ?_⟩
  rw [pipeline_adequate h]
  refine csum_congr fun σ => ?_
  erw [lower_denote hf, lower_denote hf]

end

end Qif
