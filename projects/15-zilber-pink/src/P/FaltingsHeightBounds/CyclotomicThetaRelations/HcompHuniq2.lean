module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

private theorem siegelIff_2 {g M : ℕ} (hM : 0 < M)
    (hfin : MatrixMatrixCondition_9 g M) (hexpImpl : MvPolynomialMatrixCondition_8 g M)
    (huniq : MatrixIsSymmCondition_3 g) (submoduleSpanInProof_52 : MatrixSubfieldCondition_2 g M)
    (R : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ) :
    (∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), SiegelImpl τ →
      eval (elimInProof_34 M τ z) R = 0) ↔ ∀ A v, supportCoeff_8 R A v = 0 := by
  constructor
  · intro h A v
    have hc := huniq (M ^ 2) (fun AlgebraicNumbersAddMonoidEndData => supportCoeff_8 R AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2) (pow_pos hM 2) ?_ ?_
    · exact congrFun hc (A, v)
    · rintro ⟨A', v'⟩ hNeInProof
      have hne' : ∑ m ∈ R.support, R.coeff m * matrixExpElim m A' v' ≠ 0 := hNeInProof
      obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
      exact (submoduleSpanInProof_52 hfin hM m A' v').2 (right_ne_zero_of_mul hm)
    · intro τ z hτ
      have hs := hexpImpl hM R τ z hτ
      rw [h τ z hτ] at hs
      exact hs
  · intro h τ z hτ
    obtain ⟨-, hs⟩ := hexpImpl hM R τ z hτ
    have h0 : HasSum (fun AlgebraicNumbersAddMonoidEndData : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        supportCoeff_8 R AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 * expInProof_31 AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 τ z) 0 := by
      simp [h]
    exact hs.unique h0

theorem hcompHuniq : ArithmeticAbelianHeightsCondition_141 := by
  intro g M hM hcomp hfin hexpImpl huniq submoduleSpanInProof_52 hcoefImpl htc φ k hk hφ σ hσ P hADistinct_4
  have key := fun R => siegelIff_2 hM hfin hexpImpl huniq submoduleSpanInProof_52 R
  calc P ∈ idealMvPolynomial_10 g M
      ↔ ∀ d e A v, supportCoeff_8 (mvPolynomialInProof_166 d e P) A v = 0 := by
        rw [hcomp]
        exact forall₂_congr fun d e => key _
    _ ↔ ∀ d e A v, supportCoeff_8 (mvPolynomialInProof_166 d e
          (mvPolynomialInProof_207 σ (expInProof_14 M k) (P.map (φ : ℂ →+* ℂ)))) A v = 0 := by
        refine forall₄_congr fun d e A v => ?_
        rw [htc, hcoefImpl φ k hk hφ σ hσ, map_eq_zero_iff φ φ.injective]
    _ ↔ mvPolynomialInProof_207 σ (expInProof_14 M k) (P.map (φ : ℂ →+* ℂ)) ∈ idealMvPolynomial_10 g M := by
        rw [hcomp]
        exact (forall₂_congr fun d e => key _).symm

end Arithmetic.AbelianHeights

end
