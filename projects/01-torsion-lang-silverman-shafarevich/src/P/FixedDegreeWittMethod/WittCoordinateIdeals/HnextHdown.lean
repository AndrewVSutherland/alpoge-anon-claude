import P.FixedDegreeWittMethod.WittCoordinateIdeals.FactorialConditionCondition2

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.AllDegreesForm.UniformVojtaSteps Arithmetic.RelativeForm
open AbcStatement (ht)

namespace ArithmeticFixedDegreeCondition_4

private theorem valueNonneg_2 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem heightNonneg {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) :
    0 ≤ heightImpl c := by
  unfold heightImpl
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => valueNonneg_2 (c j)]

private theorem powBoundInProof_695 (g d : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    h + ((g : ℝ) + 1) ^ d * (g * h) ≤ (((g + 1) ^ (d + 1) : ℕ) : ℝ) * h := by
  have h1 : (1 : ℝ) ≤ ((g : ℝ) + 1) ^ d := one_le_pow₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  push_cast
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right h1 hh]

private theorem powBoundInProof_645 (hlev : ArithmeticFixedDegreeCondition_8) (d L : ℕ) : 2 ^ 2 ^ L ≤ arithmeticFixedDegree_5 d L :=
  (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))).trans
    (hlev d _)

end ArithmeticFixedDegreeCondition_4

open ArithmeticFixedDegreeCondition_4 in
theorem hnextHdown : ArithmeticFixedDegreeCondition_4 := by
  intro _ hnext hdownImpl hlev hHsizeIdentity hmono k F _ _ _ _ _ d n L s x₀ 𝓛 c hd h0 h1 hs hsize ofPowerSeriesInProof hL hexc hFieldTermLeMul
  have hrel : MvPolynomialAevalCondition_2 (arithmeticFixedDegree_5 d L) (arithmeticFixedDegree_5 d L * heightImpl c) (lmulCharpoly k d x₀ ∘ 𝓛.e) :=
    hdownImpl k F d n L x₀ 𝓛 c hd h0 h1 hsize ofPowerSeriesInProof (by omega) hL hexc hFieldTermLeMul
  obtain ⟨renameInProof_8, c', hsz', hst', hs', hFinrankIdentity⟩ :=
    hnext k d _ 𝓛 c _ _ (hmono _ _ 𝓛 _ _ (powBoundInProof_645 hlev d L) hsize) ofPowerSeriesInProof hrel
  refine ⟨renameInProof_8, c', by omega, hmono _ _ renameInProof_8 _ _ (hHsizeIdentity d L) hsz', hst', ?_⟩
  exact hFinrankIdentity.trans (powBoundInProof_695 _ d (heightNonneg c))

end Arithmetic.FixedDegree
