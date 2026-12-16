import P.CurvesOverFunctionFields.SemistableReduction.Subring

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

section Local
variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

private theorem valuationIdentityEqMax (hC : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {g : F} (hg : g ≠ 0) (Q : k → Prop)
    (hQ : Q 0) : (if P.oneLeFinrank 0 g⁻¹ ∧ Q (P.val g⁻¹) then P.valuationIdentity g⁻¹ else 0) = max 0 (-P.valuationIdentity g) := by
  have hi : P.valuationIdentity g⁻¹ = -P.valuationIdentity g := P.orderIdentity hC.unfoldVAdd hg
  have hg' : g⁻¹ ≠ 0 := inv_ne_zero hg
  rcases lt_trichotomy (P.valuationIdentity g) 0 with h | h | h
  · have h1 : P.oneLeFinrank 1 g⁻¹ := (P.valuationIdentityIff hg').2 (by omega)
    have h0 : P.oneLeFinrank 0 g⁻¹ := P.leTransInProof (by norm_num) h1
    have hvImpl : P.val g⁻¹ = 0 := (P.iffAlgebraMap hC h0).2 h1
    simp only [hvImpl, h0, hQ, and_self, ite_true]
    rw [hi, max_eq_right (by omega)]
  · rw [h]
    split_ifs <;> simp [hi, h]
  · have hn : ¬P.oneLeFinrank 0 g⁻¹ := by rw [P.valuationIdentityIff hg']; omega
    simp only [hn, false_and, ite_false]
    rw [max_eq_left (by omega)]

private theorem placeIdentity_8 (hC : CardInjectiveSupportMonomialPrimes) {g : F} (hg : g ≠ 0) :
    (evalLePow k g).sumMax = ∑ᶠ P : PlaceImpl k F, max 0 (-P.valuationIdentity g) := by
  unfold EqnLocallyOpensToBaseData.sumMax Finsupp.sum
  rw [finsum_eq_sum_of_support_subset _ (s := (evalLePow k g).support) ?_]
  · exact Finset.sum_congr rfl fun P _ => by rw [valuationIdentityIdentity_4 hC.ratFunc_4 hg]
  · intro P hP
    rw [Function.mem_support] at hP
    rw [Finset.mem_coe, Finsupp.mem_support_iff, valuationIdentityIdentity_4 hC.ratFunc_4 hg]
    intro h
    apply hP
    rw [h]
    simp

private theorem supportGtMax_2 (hC : CardInjectiveSupportMonomialPrimes) {g : F} (hg : g ≠ 0) :
    (Function.support fun P : PlaceImpl k F => max 0 (-P.valuationIdentity g)).Finite := by
  refine (hC.ratFunc_4 k F g hg).subset fun P hP => ?_
  rw [Function.mem_support] at hP
  intro h
  apply hP
  rw [h]
  simp

end Local

private theorem sumIdentity_748 {ι : Type} [Fintype ι] {P : ι → Type} (ψ : (Σ i, P i) → ℤ)
    (h : ∀ i, (Function.support fun p : P i => ψ ⟨i, p⟩).Finite) :
    ∑ᶠ β, ψ β = ∑ i, ∑ᶠ p : P i, ψ ⟨i, p⟩ := by
  rw [finsum_eq_sum_of_support_subset ψ (s := Finset.univ.sigma fun i => (h i).toFinset) ?_,
    Finset.sum_sigma]
  · refine Finset.sum_congr rfl fun i _ => (finsum_eq_sum_of_support_subset _ ?_).symm
    intro p hp
    simpa using hp
  · rintro ⟨i, p⟩ hβ
    simpa using hβ

theorem valuationAlgebraMap_2 : ArithmeticCondition_303 := by
  intro hC hG hK hCompInProof_9 L Ω F _ _ _ _ _ _ b S V hb hV f hf
  have K := hK L Ω F b S V hb hV
  have hG2Impl : ∀ (w : Valuation F ℝ≥0) (z : F), ContinuousOnPtsCondition b w z → w z = 1 ∧ ContinuousOnPtsCondition b w z⁻¹ ∧
      (∀ c : Ω, z ≠ algebraMap Ω F c) ∧ ∀ u e : Ω, b u = 1 → b e ≤ 1 →
        ContinuousOnPtsCondition b w (algebraMap Ω F u * z + algebraMap Ω F e) :=
    fun w z => (hG L Ω F b hb w z).2
  have mvPolynomialInProof_1021 : ∀ i, ContinuousOnPtsCondition b (V.v i) f := fun i => (hf (V.v i)).2 ⟨i, rfl⟩
  have honeImpl : ∀ i, V.v i f = 1 := fun i => (hG2Impl _ _ (mvPolynomialInProof_1021 i)).1
  obtain ⟨i0⟩ := S.pos
  have rEqZero : f ≠ 0 := by
    have := (hG2Impl _ _ (mvPolynomialInProof_1021 i0)).2.2.1 0
    rwa [map_zero] at this
  have hlist : GroundBasisCondition b V.v f⁻¹ := by
    intro w
    rw [← hf w]
    constructor
    · intro h
      have := (hG2Impl w f⁻¹ h).2.1
      rwa [inv_inv] at this
    · intro h
      exact (hG2Impl w f h).2.1
  have hinv1 : ∀ i, V.v i f⁻¹ = 1 := fun i => by rw [map_inv₀, honeImpl i, inv_one]
  have key := hCompInProof_9 L Ω F b S V hb hV f⁻¹ f⁻¹ 0 hlist hinv1
  have hL : ∑ᶠ (x : PlaceImpl Ω F) (_ : x.oneLeFinrank 0 f⁻¹ ∧ b (x.val f⁻¹ - algebraMap L Ω 0) < 1), x.valuationIdentity f⁻¹ =
      ∑ᶠ x : PlaceImpl Ω F, max 0 (-x.valuationIdentity f) := by
    refine finsum_congr fun x => ?_
    rw [finsum_eq_if]
    exact valuationIdentityEqMax hC x rEqZero (fun c => b (c - algebraMap L Ω 0) < 1) (by simp)
  have hred : ∀ i, V.red i f⁻¹ = (V.red i f)⁻¹ := fun i => K.inv i f (honeImpl i)
  have hg0 : ∀ i, V.red i f ≠ 0 := fun i h => by
    have := (hV.polynomialIdentityEqZero i f (le_of_eq (honeImpl i))).1 h
    rw [honeImpl i] at this
    exact lt_irrefl _ this
  have hR : ∑ᶠ (β : S.endInProof) (_ : V.CoeffEvalCondition f⁻¹ β ∧ V.ev β f⁻¹ = 0), β.2.valuationIdentity (V.red β.1 f⁻¹) =
      ∑ᶠ β : S.endInProof, max 0 (-β.2.valuationIdentity (V.red β.1 f)) := by
    refine finsum_congr fun β => ?_
    rw [finsum_eq_if]
    unfold ValuationRedRedData.CoeffEvalCondition ValuationRedRedData.ev
    rw [hred β.1]
    exact valuationIdentityEqMax hC β.2 (hg0 β.1) (fun c => c = 0) rfl
  rw [placeIdentity_8 hC rEqZero, ← hL, key, hR,
    sumIdentity_748 _ fun i => supportGtMax_2 hC (hg0 i)]
  exact Finset.sum_congr rfl fun i _ => (placeIdentity_8 hC (hg0 i)).symm

end Arithmetic.FunctionFieldCurves.NodalReduction
