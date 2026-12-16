import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

theorem hpreimageSubFunction : ModelConditionFilterCondition_2 := by
  intro _ iSupConstZero lKCondition hpreimageSub hdInProof M Γ Γ'
  by_contra hNeInProof
  obtain ⟨t, ht, hfd⟩ := M.function.1
  obtain ⟨Z⟩ := hpreimageSub M Γ t ht
  obtain ⟨Z'⟩ := hpreimageSub M Γ' t ht
  have h1 := (hdInProof M Γ t Z ht).1
  have h2 := (hdInProof M Γ' t Z' ht).1
  let elimInProof_175 : (Z.S ⊕ Z'.S) → ModelValuationSubringFieldAdjoinData M := Sum.elim (fun _ => Γ) (fun _ => Γ')
  let matrixInProof_56 : ∀ i, ValuationSubring (elimInProof_175 i).L := fun i =>
    Sum.rec (motive := fun i => ValuationSubring (elimInProof_175 i).L) (fun q => q.1) (fun q => q.1) i
  let Af : (Z.S ⊕ Z'.S) → Subalgebra M.O M.K := Sum.elim (fun q => Z.A q.1) (fun q => Z'.A q.1)
  let aevalMemSubmodule_2 : ∀ i, (elimInProof_175 i).V := fun i =>
    Sum.rec (motive := fun i => (elimInProof_175 i).V) (fun q => Z.t q.1) (fun q => Z'.t q.1) i
  have hgerm : ∀ i, ValuationSubringAbsoluteValueData (elimInProof_175 i) (matrixInProof_56 i) (Af i) ∧ GroundMvPolynomialMonicDownData t (Af i) (aevalMemSubmodule_2 i).1 := by
    rintro (q | q)
    · exact Z.germ q.1 (Z.divisor.1 q.1 q.2)
    · exact Z'.germ q.1 (Z'.divisor.1 q.1 q.2)
  have hinj : Function.Injective Af := by
    rintro (q | q) (q' | q') h
    · have e1 := (Z.germ q.1 (Z.divisor.1 q.1 q.2)).1.image
      have e2 := (Z.germ q'.1 (Z.divisor.1 q'.1 q'.2)).1.image
      have : Z.A q.1 = Z.A q'.1 := h
      rw [this, e2] at e1
      exact congrArg Sum.inl (Subtype.ext (SetLike.coe_injective e1.symm))
    · exact absurd ((iSupConstZero M Γ Γ' _ _ _ _ (Z.germ q.1 (Z.divisor.1 q.1 q.2)).1
        (Z'.germ q'.1 (Z'.divisor.1 q'.1 q'.2)).1).2 h) hNeInProof
    · exact absurd ((iSupConstZero M Γ' Γ _ _ _ _ (Z'.germ q.1 (Z'.divisor.1 q.1 q.2)).1
        (Z.germ q'.1 (Z.divisor.1 q'.1 q'.2)).1).2 h).symm hNeInProof
    · have e1 := (Z'.germ q.1 (Z'.divisor.1 q.1 q.2)).1.image
      have e2 := (Z'.germ q'.1 (Z'.divisor.1 q'.1 q'.2)).1.image
      have : Z'.A q.1 = Z'.A q'.1 := h
      rw [this, e2] at e1
      exact congrArg Sum.inr (Subtype.ext (SetLike.coe_injective e1.symm))
  have hle := lKCondition M (Z.S ⊕ Z'.S) elimInProof_175 matrixInProof_56 Af t (fun i => (hgerm i).1) hinj ht aevalMemSubmodule_2
    (fun i => (hgerm i).2)
  rw [Fintype.sum_sum_type] at hle
  have s1 : (∑ q : Z.S, finrankEqA M.AlgebraicClosureMvPolynomialCarrier (matrixInProof_56 (Sum.inl q)) ((elimInProof_175 (Sum.inl q)).ρ (aevalMemSubmodule_2 (Sum.inl q))))
      = ∑ Q ∈ Z.S, finrankEqA M.AlgebraicClosureMvPolynomialCarrier Q (Γ.ρ (Z.t Q)) :=
    Finset.sum_coe_sort Z.S (fun Q => finrankEqA M.AlgebraicClosureMvPolynomialCarrier Q (Γ.ρ (Z.t Q)))
  have s2 : (∑ q : Z'.S, finrankEqA M.AlgebraicClosureMvPolynomialCarrier (matrixInProof_56 (Sum.inr q)) ((elimInProof_175 (Sum.inr q)).ρ (aevalMemSubmodule_2 (Sum.inr q))))
      = ∑ Q ∈ Z'.S, finrankEqA M.AlgebraicClosureMvPolynomialCarrier Q (Γ'.ρ (Z'.t Q)) :=
    Finset.sum_coe_sort Z'.S (fun Q => finrankEqA M.AlgebraicClosureMvPolynomialCarrier Q (Γ'.ρ (Z'.t Q)))
  rw [s1, s2, h1, h2] at hle
  have hpos : 0 < Module.finrank (IntermediateField.adjoin M.F {t}) M.K := Module.finrank_pos
  omega

end Arithmetic.SmoothCurve
