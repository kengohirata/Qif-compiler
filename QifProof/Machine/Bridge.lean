import QifProof.Machine.Circ
import QifProof.Machine.PrepSem
import QifProof.Machine.LowerOk

/-!
# From machine lists to compiled circuits

* bit images of context assignments: concatenation (`bits_inB_cjoin`), the zero assignment of
  the preparation qubits (`bits_inB_zeroAsn`), injectivity (`CAsn.eq_of_bits`);
* `arrange_amp`: the arranged list `Γ⁺ a⁻ Z → Γ⁻ a⁺` has the amplitudes of the machine's normal
  list `Γ⁺ Z a⁻ → a⁺ Γ⁻`;
* `Compiled.circ_denote`: the structured circuit of a compiled list denotes its amplitudes.
-/

namespace Qif

open Basis Circ

/-! ## Bit images of context assignments -/

theorem bits_inB_cjoin : (Γ Δ : Ctx) → (γ : CAsn Γ) → (δ : CAsn Δ) →
    bits (CAsn.inB (Γ ++ Δ) (Split.join (Split.cat Γ Δ) γ δ)) =
      bits (CAsn.inB Γ γ) ++ bits (CAsn.inB Δ δ)
  | [], Δ, (), δ => by rw [Split.cat_nil_join]; rfl
  | a :: Γ, Δ, (x, γ), δ => by
    rw [Split.cat_cons_join]
    show bits (append x.1 (CAsn.inB (Γ ++ Δ) (Split.join (Split.cat Γ Δ) γ δ))) =
      bits (append x.1 (CAsn.inB Γ γ)) ++ _
    rw [bits_append, bits_append, bits_inB_cjoin Γ Δ γ δ, List.append_assoc]

theorem bits_outB_cjoin : (Γ Δ : Ctx) → (γ : CAsn Γ) → (δ : CAsn Δ) →
    bits (CAsn.outB (Γ ++ Δ) (Split.join (Split.cat Γ Δ) γ δ)) =
      bits (CAsn.outB Γ γ) ++ bits (CAsn.outB Δ δ)
  | [], Δ, (), δ => by rw [Split.cat_nil_join]; rfl
  | a :: Γ, Δ, (x, γ), δ => by
    rw [Split.cat_cons_join]
    show bits (append x.2 (CAsn.outB (Γ ++ Δ) (Split.join (Split.cat Γ Δ) γ δ))) =
      bits (append x.2 (CAsn.outB Γ γ)) ++ _
    rw [bits_append, bits_append, bits_outB_cjoin Γ Δ γ δ, List.append_assoc]

theorem bits_zeroB : (xs : Ports) → (h : ∀ d ∈ xs, 0 < d) →
    bits (PrepSem.zeroB xs h) = List.replicate xs.length false
  | [], _ => rfl
  | d :: xs, h => by
    simp only [PrepSem.zeroB, bits_cons, bits_zeroB xs, List.length_cons, List.replicate_succ]
    rfl

theorem bits_inB_zeroAsn : (Γ : Ctx) →
    bits (CAsn.inB Γ (zeroAsn Γ)) = List.replicate (ctxCnt true Γ) false
  | [] => rfl
  | a :: Γ => by
    show bits (append (PrepSem.zeroB _ (Ty.ports_pos a true)) (CAsn.inB Γ (zeroAsn Γ))) = _
    rw [bits_append, bits_zeroB, bits_inB_zeroAsn Γ, len_ports, ctxCnt, List.replicate_append_replicate]

theorem bits_outB_zeroAsn : (Γ : Ctx) →
    bits (CAsn.outB Γ (zeroAsn Γ)) = List.replicate (ctxCnt false Γ) false
  | [] => rfl
  | a :: Γ => by
    show bits (append (PrepSem.zeroB _ (Ty.ports_pos a false)) (CAsn.outB Γ (zeroAsn Γ))) = _
    rw [bits_append, bits_zeroB, bits_outB_zeroAsn Γ, len_ports, ctxCnt, List.replicate_append_replicate]

theorem bits_inB_length (Γ : Ctx) (γ : CAsn Γ) : (bits (CAsn.inB Γ γ)).length = ctxCnt true Γ := by
  rw [bits_length, len_ctxPorts]

theorem bits_outB_length (Γ : Ctx) (γ : CAsn Γ) :
    (bits (CAsn.outB Γ γ)).length = ctxCnt false Γ := by
  rw [bits_length, len_ctxPorts]

/-- A context assignment is determined by the bits of its inputs and outputs. -/
theorem CAsn.eq_of_bits {Γ : Ctx} {γ γ' : CAsn Γ}
    (h₁ : bits (CAsn.inB Γ γ) = bits (CAsn.inB Γ γ'))
    (h₂ : bits (CAsn.outB Γ γ) = bits (CAsn.outB Γ γ')) : γ = γ' := by
  have e₁ := bits_inj (ctxPorts_allTwo true Γ) h₁
  have e₂ := bits_inj (ctxPorts_allTwo false Γ) h₂
  rw [← CAsn.ofB_inB_outB Γ γ, ← CAsn.ofB_inB_outB Γ γ', e₁, e₂]

/-! ## Arranging the normal list -/

section
variable {K : Type} [Scalar K] [GateInterp K]

/-- The arranged list reads the machine's normal list on the reordered wires. -/
theorem arrange_amp {Γ : Ctx} {a : Ty} (t : Term .q Γ a) (D : Circ (normWidth t))
    {g n z p q : List Bool} (hg : g.length = ctxCnt true Γ) (hn : n.length = a.neg)
    (hz : z.length = t.zctx.length) (hp : p.length = a.pos) (hq : q.length = ctxCnt false Γ) :
    ((arrange t D).amp (q ++ p) (g ++ n ++ z) : K) = D.amp (p ++ q) (g ++ z ++ n) := by
  have hb := t.zctx_length
  have hW : (g ++ n ++ z).length = cwidth Γ a t.zctx.length := by
    simp only [List.length_append, cwidth]; omega
  have hY : (q ++ p).length = cwidth Γ a t.zctx.length := by
    simp only [List.length_append, cwidth]; omega
  have hk₁ : ctxCnt true Γ + (a.neg + t.zctx.length) = cwidth Γ a t.zctx.length := by
    simp only [cwidth]; omega
  have hk₂ : a.pos + ctxCnt false Γ = cwidth Γ a t.zctx.length := by simp only [cwidth]; omega
  have hPin := IsPerm.par (K := K) hk₁ (IsPerm.id (ctxCnt true Γ))
    (IsPerm.swap a.neg t.zctx.length _ rfl)
  have hPout := IsPerm.swap (K := K) a.pos (ctxCnt false Γ) _ hk₂
  unfold arrange
  rw [amp_seq, hPin.sum_out' hW]
  simp only [List.append_assoc]
  rw [List.take_left' hg, List.drop_left' hg, List.drop_left' hn, List.take_left' hn, amp_seq,
    hPout.sum_in hY, List.drop_left' hq, List.take_left' hq, amp_cast]

/-- The structured circuit of a compiled derivation denotes the amplitudes of its list. -/
theorem Compiled.circ_denote {Γ : Ctx} {a : Ty} (c : Compiled Γ a) (y : Basis (outputs Γ a))
    (x : Basis (inputs Γ a ++ qs c.z)) :
    (c.circ.denote : Mat K _ _) y x = c.list.amp (bits y) (bits x) := by
  have hin : AllTwo (inputs Γ a ++ qs c.z) := by rw [c.inputs_eq]; exact allTwo_qs _
  have hout : AllTwo (outputs Γ a) := by rw [← c.outputs_eq]; exact allTwo_qs _
  unfold Compiled.circ
  refine denote_recast_comp c.inputs_eq hin _ (allTwo_qs _) y x
    (F := fun l => c.list.amp (bits y) l) (fun w => ?_)
  refine denote_comp_recast _ c.outputs_eq (allTwo_qs _) y w
    (F := fun l => c.list.amp l (bits w)) (fun v => ?_)
  exact denote_toCircuit c.list v w

end

end Qif
