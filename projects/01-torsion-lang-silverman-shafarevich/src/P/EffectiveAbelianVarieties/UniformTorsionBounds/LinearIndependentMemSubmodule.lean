import P.EffectiveAbelianVarieties.UniformTorsionBounds.HImageDisjoint

set_option autoImplicit false
noncomputable section

namespace TorsionPoints.P.MvPolynomialMemEvalIsPrimeData
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma mulIdentity_14 {R : Type} [Ring R] (a b : Matrix ι ι ℤ) : adjoinEqA R (a * b) = adjoinEqA R a * adjoinEqA R b := by
  ext i k; simp [adjoinEqA, mul_apply]

lemma singleIdentity_12 {R : Type} [Ring R] : adjoinEqA R (1 : Matrix ι ι ℤ) = 1 := by
  ext i k; by_cases h : i = k <;> simp [adjoinEqA, one_apply, h]

lemma castInProof_20 (a : Matrix ι ι ℤ) (x : ι → ℝ) :
    (adjoinEqA ℂ a *ᵥ fun i => (x i : ℂ)) = fun i => ((adjoinEqA ℝ a *ᵥ x) i : ℂ) := by
  ext i; simp [mulVec, dotProduct, adjoinEqA]

lemma mulVecDotProductGt_11 (a : Matrix ι ι ℤ) (m : ι → ℤ) :
    (adjoinEqA ℂ a *ᵥ fun i => (m i : ℂ)) = fun i => ((a *ᵥ m) i : ℂ) := by
  ext i; simp [mulVec, dotProduct, adjoinEqA]

lemma castIdentity_3 (a : Matrix ι ι ℤ) (b : Matrix ι ι ℝ) :
    (adjoinEqA ℝ a * b).map Complex.ofReal = adjoinEqA ℂ a * b.map Complex.ofReal := by
  ext i k; simp [adjoinEqA, mul_apply]

lemma ofRealIdentity_28 (b : Matrix ι ι ℝ) (a : Matrix ι ι ℤ) :
    (b * adjoinEqA ℝ a).map Complex.ofReal = b.map Complex.ofReal * adjoinEqA ℂ a := by
  ext i k; simp [adjoinEqA, mul_apply]

lemma bijectiveGtSmoothCurve (γ : GL ι ℤ) : Function.Bijective fun x : ι → ℝ => adjoinEqA ℝ γ.1 *ᵥ x := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun x => adjoinEqA ℝ (γ⁻¹).1 *ᵥ x, fun x => ?_, fun x => ?_⟩
  · simp only [mulVec_mulVec, ← mulIdentity_14, Units.inv_mul, singleIdentity_12, one_mulVec]
  · simp only [mulVec_mulVec, ← mulIdentity_14, Units.mul_inv, singleIdentity_12, one_mulVec]

end TorsionPoints.P.MvPolynomialMemEvalIsPrimeData

open TorsionPoints.P.MvPolynomialMemEvalIsPrimeData Matrix in
theorem TorsionPoints.P.linearIndependentMemSubmodule : TorsionPoints.NumberFieldMulVecCondition := by
  intro ι _ _ g Λ P j j₁ γ hB hc
  unfold TorsionPoints.IsPeriodBasis at hB ⊢
  obtain ⟨hb, hl, hj⟩ := hB
  refine ⟨?_, fun z => ?_, ?_⟩
  · have e : (fun x : ι → ℝ => (P * TorsionPoints.adjoinEqA ℂ γ.1) *ᵥ fun i => (x i : ℂ)) =
        (fun x : ι → ℝ => P *ᵥ fun i => (x i : ℂ)) ∘ (fun x => TorsionPoints.adjoinEqA ℝ γ.1 *ᵥ x) := by
      funext x; simp only [Function.comp, ← mulVec_mulVec, castInProof_20]
    rw [e]; exact hb.comp (bijectiveGtSmoothCurve γ)
  · rw [hl z]; constructor
    · rintro ⟨m, rfl⟩
      refine ⟨(γ⁻¹).1 *ᵥ m, ?_⟩
      rw [← mulVec_mulVec, mulVecDotProductGt_11, mulVec_mulVec, Units.mul_inv, one_mulVec]
    · rintro ⟨m, rfl⟩
      exact ⟨γ.1 *ᵥ m, by rw [← mulVec_mulVec, mulVecDotProductGt_11]⟩
  · rw [Matrix.mul_assoc, ← castIdentity_3, hc, ofRealIdentity_28, ← Matrix.mul_assoc, hj, Matrix.smul_mul]
