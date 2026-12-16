module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.GaussValuationResidues.DifferentiableCountable

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.Dual

open MvPolynomial Filter FilterCondition

namespace ArithmeticAbelianHeightsCondition_41

theorem aevalEqAlgebraMap_3 {σ A : Type} [CommRing A] [Algebra AlgebraicClosureCarrier A] {P : MvPolynomial σ AlgebraicClosureCarrier} {d : ℕ}
    (hP : P.IsHomogeneous d) (a : A) (v : σ → A) :
    aeval (fun c => a * v c) P = a ^ d * aeval v P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hP.degree_eq_sum_deg_support hs]
  ring

end ArithmeticAbelianHeightsCondition_41

open ArithmeticAbelianHeightsCondition_41 in
public theorem hEvenHz : FilterConditionCondition_13 := by
  intro hP _ g M hM τ hEven hτ
  obtain ⟨-, -, -, -, -, hθ⟩ := hP g M hM τ hEven hτ
  obtain ⟨z, hz'⟩ := (dense_of_mem_residual (residualInProof (J := Unit) τ fun c => (hθ c).1)).nonempty
  have hz : MvPolynomialAevalCondition_35 M τ z := hz'
  have h0 : expInProof_2 M τ (z ()) (arithmeticAbelianHeights_5 hM) ≠ 0 := hz.valueNeZero_186 (hθ _).2 ()
  let F := IntermediateField.adjoin AlgebraicClosureCarrier (Set.range (FilterCondition.expInProof_10 hM τ (z ())))
  let x : CharZeroDerivationRankGermData g M → F := fun c => ⟨FilterCondition.expInProof_10 hM τ (z ()) c, IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩
  refine ⟨F, inferInstance, inferInstance, x, ?_, ?_, ?_⟩
  · apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  · apply Subtype.ext
    rw [OneMemClass.coe_one]
    exact div_self h0
  · intro P d hNatDegreeLeN
    have hcoe := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := AlgebraicClosureCarrier) (f := x) F.val) P
    have infinitePlaceInProof_41 : (fun c => F.val (x c)) =
        fun c => (expInProof_2 M τ (z ()) (arithmeticAbelianHeights_5 hM))⁻¹ * expInProof_2 M τ (z ()) c := by
      funext c
      exact div_eq_inv_mul _ _
    rw [infinitePlaceInProof_41, aevalEqAlgebraMap_3 hNatDegreeLeN] at hcoe
    rw [← map_eq_zero_iff F.val Subtype.val_injective, AlgHom.comp_apply] at *
    rw [show F.val (aeval x P) = _ from hcoe, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero h0)),
      algebraMapIffAeval]
    constructor
    · intro h w
      rcases hz (rename (fun c => ((), c)) P) with h' | h'
      · simpa [aeval_rename, Function.comp_def, FilterCondition.expInProof_61] using h' fun _ => w
      · exact absurd (by simpa [aeval_rename, Function.comp_def, FilterCondition.expInProof_61] using h) h'
    · intro h
      exact h (z ())

end Arithmetic.AbelianHeights.Dual
