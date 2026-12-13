import QifProof.Causal.LeafRules
import QifProof.Causal.Rules
import QifProof.Causal.Par
import QifProof.Causal.Cut
import QifProof.Compile.Sound

/-!
# The fundamental lemma of causality (T9–T11)

* `fundamental`: every pure derivation compiles to a causal circuit, and every closure step of
  every cut of it is non-signalling — simultaneously, by induction on the derivation.  At a cut
  the two premises are causal (induction hypothesis), so the loop through arbitrary per-leaf
  trace-preserving kernels is trace preserving (`loopTP_cut`), hence every closure step is legal
  (`closesLegal_of_loopTP`), and the closed cut is causal again (`causC_ofCut`).
* `linksLegal_all`: the hypothesis of compile soundness holds for **every** derivation.
-/

namespace Qif
namespace Caus

section
variable {K : Type} [Scalar K] [CliffordT K]

/-- **Fundamental lemma.** -/
theorem fundamental : {m : Mode} → {Γ : Ctx} → {a : Ty} → (t : Term m Γ a) → (h : m = .q) →
    linksLegal K t h ∧ CausC K (compileM t h).circ
  | _, _, _, .var a _, rfl => ⟨trivial, causC_varV a⟩
  | _, _, _, .unit, rfl => ⟨trivial, causC_unitV⟩
  | _, _, _, .gate g, rfl => ⟨trivial, causC_gateV g⟩
  | _, _, _, .inj n N hn h, rfl => ⟨trivial, causC_injV n N hn h⟩
  | _, _, _, .cast a b h _ _, rfl => ⟨trivial, causC_castV a b h⟩
  | _, _, _, .exch e t, rfl =>
    have ih := fundamental t rfl
    ⟨ih.1, causC_exchV e ih.2⟩
  | _, _, _, .lam t, rfl =>
    have ih := fundamental t rfl
    ⟨ih.1, causC_lamV ih.2⟩
  | _, _, _, .awaitQ ha t, rfl =>
    have ih := fundamental t rfl
    ⟨ih.1, causC_awaitV ha ih.2⟩
  | _, _, _, .expose hc t, rfl =>
    have ih := fundamental t rfl
    ⟨ih.1, causC_exposeV hc ih.2⟩
  | _, _, _, .assocL t, rfl =>
    have ih := fundamental t rfl
    ⟨ih.1, causC_assocLV ih.2⟩
  | _, _, _, .assocR t, rfl =>
    have ih := fundamental t rfl
    ⟨ih.1, causC_assocRV ih.2⟩
  | _, _, _, .interch t, rfl =>
    have ih := fundamental t rfl
    ⟨ih.1, causC_interchV ih.2⟩
  | _, _, _, .pair s t u, rfl =>
    have ih₁ := fundamental t rfl
    have ih₂ := fundamental u rfl
    ⟨⟨ih₁.1, ih₂.1⟩, causC_pairV s ih₁.2 ih₂.2⟩
  | _, _, _, .seq s t u, rfl =>
    have ih₁ := fundamental t rfl
    have ih₂ := fundamental u rfl
    ⟨⟨ih₁.1, ih₂.1⟩, causC_seqV s ih₁.2 ih₂.2⟩
  | _, _, _, .letUnit s t u, rfl =>
    have ih₁ := fundamental t rfl
    have ih₂ := fundamental u rfl
    ⟨⟨ih₁.1, ih₂.1⟩, causC_letUnitV s ih₁.2 ih₂.2⟩
  | _, _, _, .mux s c t e, rfl =>
    have ihc := fundamental c rfl
    have ih₀ := fundamental t rfl
    have ih₁ := fundamental e rfl
    ⟨⟨ihc.1, ih₀.1, ih₁.1⟩, causC_muxV s ihc.2 ih₀.2 ih₁.2⟩
  | _, _, _, .app s f x, rfl =>
    have ihf := fundamental f rfl
    have ihx := fundamental x rfl
    have hL := closesLegal_of_loopTP _ _ (loopTP_cut s _ _ ihx.2 ihf.2)
    ⟨⟨ihf.1, ihx.1, hL⟩, causC_ofCut s _ _ ihx.2 ihf.2 hL⟩
  | _, _, _, .letPair s M N, rfl =>
    have ihM := fundamental M rfl
    have ihN := fundamental N rfl
    have hQ := causC_letPairQ _ ihN.2
    have hL := closesLegal_of_loopTP _ _ (loopTP_cut s.comm _ _ ihM.2 hQ)
    ⟨⟨ihM.1, ihN.1, hL⟩, causC_ofCut s.comm _ _ ihM.2 hQ hL⟩
  | _, _, _, .letSeq s s' M N₁ N₂, rfl =>
    have ihM := fundamental M rfl
    have ih₁ := fundamental N₁ rfl
    have ih₂ := fundamental N₂ rfl
    have hQ := causC_letSeqQ s' _ _ ih₁.2 ih₂.2
    have hL := closesLegal_of_loopTP _ _ (loopTP_cut s.comm _ _ ihM.2 hQ)
    ⟨⟨ihM.1, ih₁.1, ih₂.1, hL⟩, causC_ofCut s.comm _ _ ihM.2 hQ hL⟩

end

end Caus

/-- **Every cut of every pure derivation closes legally** (T9–T11): the non-signalling
hypothesis of Lemma 1 holds at every closure step. -/
theorem linksLegal_all {K : Type} [Scalar K] [CliffordT K] {Γ : Ctx} {a : Ty}
    (t : Term .q Γ a) : linksLegal K t rfl :=
  (Caus.fundamental t rfl).1

end Qif
