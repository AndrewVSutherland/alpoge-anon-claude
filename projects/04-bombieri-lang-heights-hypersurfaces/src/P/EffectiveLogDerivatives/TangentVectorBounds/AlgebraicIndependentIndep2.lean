module
public import P.EffectiveLogDerivatives.TangentVectorBounds.DualConditionEtaleCoordinates

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.RenameSubfieldTheory
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition

open Classical in
private theorem inlMembership_7 (X : EtaleCoordinates) {τ : Type} [Fintype τ] (S : MvPolynomialSmallAevalIsLeftData (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ)
    (j : S.U) (h : ¬∃ k, a k = j.1) : (Sum.inl j.1 : S.γ ⊕ τ) ∈ mvPolynomialElimInr X S a := by
  push Not at h
  simp [mvPolynomialElimInr, Finset.mem_disjSum, Finset.mem_filter, j.2, h]

private theorem inrMembership_9 (X : EtaleCoordinates) {τ : Type} [Fintype τ] (S : MvPolynomialSmallAevalIsLeftData (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ)
    (t : τ) (h : (Sum.inr t : Fin X.s ⊕ τ) ∈ S.T) : (Sum.inr t : S.γ ⊕ τ) ∈ mvPolynomialElimInr X S a := by
  simp [mvPolynomialElimInr, Finset.mem_disjSum, Finset.mem_filter, h]

open Classical in
private def castSuccInProof (X : EtaleCoordinates) {τ : Type} [Fintype τ] (S : MvPolynomialSmallAevalIsLeftData (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ) :
    S.U ⊕ S.T → mvPolynomialElimInr X S a ⊕ (Fin X.m ⊕ Fin X.s)
  | .inl j => if h : ∃ k, a k = j.1 then .inr (.inl h.choose) else .inl ⟨.inl j.1, inlMembership_7 X S a j h⟩
  | .inr ⟨.inl i, _⟩ => .inr (.inr i)
  | .inr ⟨.inr t, ht⟩ => .inl ⟨.inr t, inrMembership_9 X S a t ht⟩

private theorem injectiveCastSucc (X : EtaleCoordinates) {τ : Type} [Fintype τ] (S : MvPolynomialSmallAevalIsLeftData (Fin X.s ⊕ τ))
    (a : Fin X.m → S.γ) : Function.Injective (castSuccInProof X S a) := by
  rintro (j | ⟨i | t, hi⟩) (j' | ⟨i' | t', hi'⟩) he <;> simp only [castSuccInProof] at he
  · by_cases h : ∃ k, a k = j.1 <;> by_cases h' : ∃ k, a k = j'.1 <;> simp only [h, h', dite_true, dite_false,
      reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq, Subtype.mk.injEq] at he
    · exact congrArg Sum.inl (Subtype.ext (h.choose_spec.symm.trans (he ▸ h'.choose_spec)))
    · exact congrArg Sum.inl (Subtype.ext he)
  · by_cases h : ∃ k, a k = j.1 <;> simp [h] at he
  · by_cases h : ∃ k, a k = j.1 <;> simp [h] at he
  · by_cases h' : ∃ k, a k = j'.1 <;> simp [h'] at he
  · simp only [Sum.inr.injEq] at he
    subst he; rfl
  · simp at he
  · by_cases h' : ∃ k, a k = j'.1 <;> simp [h'] at he
  · simp at he
  · simp only [Sum.inl.injEq, Subtype.mk.injEq, Sum.inr.injEq] at he
    subst he; rfl

theorem algebraicIndependentIndep_2 : EtaleCoordinatesCharZeroCondition_4 := by
  intro X g τ _ S a K' _ _ _ x' hX _ _ heq hind
  have hy : AlgebraicIndependent ℚ X.y := hX.indep
  have hsum := AlgebraicIndependent.sumElim_comp hy hind
  have hcomp := hsum.comp (castSuccInProof X S a) (injectiveCastSucc X S a)
  convert hcomp using 1
  funext l
  rcases l with j | ⟨i | t, hi⟩
  · by_cases h : ∃ k, a k = j.1
    · have hnot : Sum.inl j.1 ∉ mvPolynomialElimInr X S a := by
        intro hm
        simp only [mvPolynomialElimInr, Finset.inl_mem_disjSum, Finset.mem_filter] at hm
        obtain ⟨k, hk⟩ := h
        exact hm.2 k hk
      have h0 := heq _ hnot
      simp only [mvPolynomialInProof_183, Sum.elim_inl, Sum.elim_inr, h, dite_true, map_sub, aeval_X,
        Function.comp_apply, EtaleCoordinates.y, sub_eq_zero] at h0
      simpa [elimInl_4, inlInProof_34, castSuccInProof, h, EtaleCoordinates.y] using h0
    · simp [elimInl_4, inlInProof_34, castSuccInProof, h]
  · simp [elimInl_4, elimAlgebraMap_2, castSuccInProof, EtaleCoordinates.y]
  · simp [elimInl_4, elimAlgebraMap_2, castSuccInProof]

end Arithmetic.Variants.LogDerivativeLemmas.RenameSubfieldTheory
