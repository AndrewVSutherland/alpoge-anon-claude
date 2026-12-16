module

public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.LoBlock
public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.AddIdentity2
public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.IicRexpIdentity
public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.CardLeMul
public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.ValueNonneg

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ArtinLSeries

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem iicRexpLeAdd (sh : G → ℕ → ℝ) (hsh : ∀ c p, 0 ≤ sh c p) (K₀ : ℕ) (C : ℝ)
    (hC : ∀ σ : G, ∀ ξ : ℝ, 1 ≤ ξ → |iicPrime sh K₀ σ ξ - ξ / Fintype.card G| ≤ C * ξ ^ (9 / 10 : ℝ))
    {η' l L Z : ℝ} {n J : ℕ} (hη : 0 < η') (hl : 0 ≤ l) (hAlgebraMapEqLL : l < L) (hZImpl : Real.exp (2 * L) ≤ Z)
    (F P : G → ℝ → ℝ) (hF0 : ∀ τ u, 0 ≤ F τ u) (hFn : ∀ τ u, F τ u ≤ n)
    (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0) (intervalIntegrableInProof : ∀ τ, LiftIndicatorBaseCondition η' (F τ))
    (hJImpl : ∀ τ, valuationConditionEffectiveForm η' (F τ) (-1) (⌈l / η'⌉ + 1) ≤ J)
    (hP0 : ∀ τ u, 0 ≤ P τ u) (hSumMemRange : ∀ τ u, P τ u ≤ n) (hPs : ∀ τ u, u < L ∨ 2 * L ≤ u → P τ u = 0)
    (intervalIntegrableInProof_2 : ∀ τ, LiftIndicatorBaseCondition η' (P τ)) :
    iicRexp sh K₀ l F + rexpInProof l F * (∑ τ : G, ∫ u in L..2 * L, P τ u) / Fintype.card G -
        2 * |C| * (Fintype.card G : ℝ) ^ 2 * (n : ℝ) ^ 2 * (J + 1) * L * Real.exp (-(L - l) / 10) ≤
      iicPrime_2 sh K₀ Z (2 * L) (F + P) (F + P) := by
  have hL0Impl : 0 < L := lt_of_le_of_lt hl hAlgebraMapEqLL
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have modelInProof_49 : ∀ τ u, |F τ u| ≤ n := fun τ u => abs_le.2 ⟨by linarith [hF0 τ u], hFn τ u⟩
  have hPb : ∀ τ u, |P τ u| ≤ n := fun τ u => abs_le.2 ⟨by linarith [hP0 τ u], hSumMemRange τ u⟩
  rw [IntervalIntegralFloorMonoTheory.addIdentity_497 sh K₀ Z (2 * L) hη F P F P intervalIntegrableInProof intervalIntegrableInProof_2 intervalIntegrableInProof intervalIntegrableInProof_2 modelInProof_49 hPb modelInProof_49 hPb]
  have hZ' : Real.exp l ≤ Z := (Real.exp_le_exp.2 (by linarith)).trans hZImpl
  have logHeightInProof_9 := IntervalIntegralFloorMonoTheory.iicRexpIdentity sh K₀ (U := 2 * L) hη hl (by linarith) hZ' F hF0 hFn hFs intervalIntegrableInProof
  have hFPImpl := IntervalIntegralFloorMonoTheory.cardLeMul_11 sh hsh K₀ C hC hη hl hAlgebraMapEqLL hZImpl F P hF0 hFn hFs intervalIntegrableInProof hJImpl hP0 hSumMemRange hPs
    intervalIntegrableInProof_2
  have overInProof_24 := IntervalIntegralFloorMonoTheory.valueEqZero_659 sh K₀ Z (2 * L) hAlgebraMapEqLL.le P F
    (fun τ u hu => hPs τ u (Or.inl hu)) (fun τ u hu => hFs τ u (Or.inr hu))
  have logHeightInProof_11 := IntervalIntegralFloorMonoTheory.valueNonneg_215 sh hsh K₀ Z (2 * L) (by linarith) P hP0
  rw [logHeightInProof_9, overInProof_24]
  linarith

theorem iicIdentity_3 (sh : G → ℕ → ℝ) (K₀ : ℕ) (Z U : ℝ) (f : G → ℝ → ℝ) :
    iicPrime_2 sh K₀ Z U f f =
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p, Real.log p * ∑ c : G, sh c p * iccLog_3 p c Z U f := by
  simp only [iicPrime_2, iccLog_3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]

end ArtinLSeries
