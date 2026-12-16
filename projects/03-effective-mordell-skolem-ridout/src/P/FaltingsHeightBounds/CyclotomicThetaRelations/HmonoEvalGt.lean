module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private theorem evalGt_28 (hM : 0 < M) (hexpImpl : MatrixSiegelCondition_107 g M)
    (m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (hτ : SiegelImpl τ) :
    Summable (fun AlgebraicNumbersAddMonoidEndData : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        ‖matrixExpElim m AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 * expInProof_31 AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 τ z‖) ∧
      HasSum (fun AlgebraicNumbersAddMonoidEndData : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          matrixExpElim m AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 * expInProof_31 AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 τ z)
        (eval (elimInProof_34 M τ z) (monomial m 1)) := by
  obtain ⟨hs, hh⟩ := hexpImpl hM m τ z hτ
  set f : (ArithmeticAbelianHeightsCarrier m → Fin g → ℤ) → ℂ := fun n =>
    expElim n * expInProof_31 (matrixInProof_267 n) (isRightElim n) τ z with hf
  let F : (ArithmeticAbelianHeightsCarrier m → Fin g → ℤ) → Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) :=
    fun n => (matrixInProof_267 n, isRightElim n)
  have key : ∀ AlgebraicNumbersAddMonoidEndData : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
      ∑' b : F ⁻¹' {AlgebraicNumbersAddMonoidEndData}, f b =
        matrixExpElim m AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 * expInProof_31 AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 τ z := by
    intro AlgebraicNumbersAddMonoidEndData
    let e : F ⁻¹' {AlgebraicNumbersAddMonoidEndData} ≃
        {n : ArithmeticAbelianHeightsCarrier m → Fin g → ℤ //
          matrixInProof_267 n = AlgebraicNumbersAddMonoidEndData.1 ∧ isRightElim n = AlgebraicNumbersAddMonoidEndData.2} :=
      Equiv.subtypeEquivRight fun n => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, F, Prod.ext_iff]
    rw [matrixExpElim, ← tsum_mul_right]
    calc ∑' b : F ⁻¹' {AlgebraicNumbersAddMonoidEndData}, f b
        = ∑' b : F ⁻¹' {AlgebraicNumbersAddMonoidEndData}, expElim (e b).1 * expInProof_31 AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 τ z := by
          refine tsum_congr fun b => ?_
          have hb : F b.1 = AlgebraicNumbersAddMonoidEndData := b.2
          simp only [hf, e, Equiv.subtypeEquivRight_apply_coe]
          rw [show matrixInProof_267 b.1 = AlgebraicNumbersAddMonoidEndData.1 from congrArg Prod.fst hb,
            show isRightElim b.1 = AlgebraicNumbersAddMonoidEndData.2 from congrArg Prod.snd hb]
      _ = _ := e.tsum_eq fun n => expElim n.1 * expInProof_31 AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 τ z
  have hsum := hh.tsum_fiberwise F
  have hnorm := hs.hasSum.tsum_fiberwise F
  simp only [key] at hsum
  refine ⟨?_, hsum⟩
  refine hnorm.summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun AlgebraicNumbersAddMonoidEndData => ?_
  rw [← key]
  exact norm_tsum_le_tsum_norm (hs.subtype _)

private theorem evalEqSupport_5 {σ : Type*} (x : σ → ℂ) (P : MvPolynomial σ ℂ) :
    eval x P = ∑ m ∈ P.support, P.coeff m * eval x (monomial m 1) := by
  rw [eval_eq]
  simp [eval_monomial, Finsupp.prod]

theorem hmonoEvalGt : ArithmeticAbelianHeightsCondition_150 := by
  intro g M finiteSet_13 hexpImpl hM P τ z hτ
  have hmono := fun m => evalGt_28 hM hexpImpl m τ z hτ
  have htermImpl : ∀ AlgebraicNumbersAddMonoidEndData : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
      supportCoeff_8 P AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 * expInProof_31 AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 τ z =
        ∑ m ∈ P.support,
          P.coeff m * (matrixExpElim m AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 * expInProof_31 AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 τ z) := by
    intro AlgebraicNumbersAddMonoidEndData
    simp only [supportCoeff_8, Finset.sum_mul, mul_assoc]
  simp only [htermImpl]
  rw [evalEqSupport_5]
  refine ⟨?_, hasSum_sum fun m _ => (hmono m).2.mul_left (P.coeff m)⟩
  refine (summable_sum (s := P.support) fun m _ =>
    ((hmono m).1.mul_left ‖P.coeff m‖)).of_nonneg_of_le (fun _ => norm_nonneg _) fun AlgebraicNumbersAddMonoidEndData => ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul]

end Arithmetic.AbelianHeights
