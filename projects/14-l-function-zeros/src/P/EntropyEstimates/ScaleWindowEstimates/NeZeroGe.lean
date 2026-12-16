module
public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ScaleWindowEstimates.CoeffConditionFam
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.MeasureTheoryRpowLeRpowTheory.OneLeDivCoeNatCastTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem neZeroGe : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ) (C : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ (N₁ : ℕ) [NeZero N₁], ∃ R₀ : ℕ, ∀ v : SpecAlgebraicClosureCarrier,
      FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (FamImpl.filterLocal (w := w) (Γ := matrixInProof_2 κ m → ZMod N₁) (m : ℝ≥0))) ((R₀ : ℝ) / ϖ) (sc.T)⁻¹ := by
  refine ⟨0, ?_⟩
  intro c _ w sc g _ ε Θ r κ m N _ ϖ i₀ kl hMap C hLogLeZ N₁ _
  have hLeTransIdentity_9 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hϖ : 0 < (ϖ : ℝ) := by
    rw [hLogLeZ.hExpIdentity]
    have := g.hValuePos
    positivity
  set L : ℝ := Real.log (Fintype.card (matrixInProof_2 κ m → ZMod N₁)) with hLdef
  have hL0Impl : 0 ≤ L := Real.log_natCast_nonneg _
  set σ : ℝ := 1 + L with hRoots_5
  have hσ : 1 ≤ σ := by linarith
  have hLogIdentity_74 : L ≤ σ ^ 2 := by nlinarith
  set δ : ℝ := (sc.T)⁻¹ / (4 * ((m : ℝ) + 1)) with hAddIdentity_8
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 := by
    rw [hAddIdentity_8, div_le_one (by positivity)]
    have : (sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have kInProof : 0 ≤ 20 * σ * (1 + Real.log (σ / δ)) := by
    have : 0 ≤ Real.log (σ / δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
    positivity
  refine ⟨⌈(ϖ : ℝ) * (4 * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ)))))⌉₊, fun v => ?_⟩
  have algebraMapInProof_149 : ((padicIntDistinct v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [padicIntDistinct]
  intro X hX
  obtain ⟨y, hy, distInProof_13, -⟩ := isRatLePrimes w.bGt (Z := X) hX.1 hσ hδ hδ₁ ((logBound_3 hX.1).trans hLogIdentity_74)
  refine ⟨padicIntDistinct v • ((m : ℝ≥0) • y), ?_, ?_⟩
  · have h1 := (hy.range.smul (m : ℝ≥0)).smul (padicIntDistinct v)
    refine StepCondition.mono h1 ?_
    rw [NNReal.coe_natCast, le_div_iff₀ hϖ]
    have hc := Nat.le_ceil ((ϖ : ℝ) * (4 * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))))))
    have hLogEqMulNonneg_7 : 0 ≤ (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) := mul_nonneg hm0 kInProof
    calc ((padicIntDistinct v : ℝ≥0) : ℝ) * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ)))) * ϖ
        ≤ 4 * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ)))) * ϖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right algebraMapInProof_149 hLogEqMulNonneg_7) hϖ.le
      _ = (ϖ : ℝ) * (4 * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))))) := by ring
      _ ≤ _ := hc
  · show dist (padicIntDistinct v • ((m : ℝ≥0) • y)) (padicIntDistinct v • ((m : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X)) ≤ (sc.T)⁻¹
    rw [RadialMetricAction.distIdentity, RadialMetricAction.distIdentity]
    have hMinEqMinLeLeft : ((m : ℝ≥0) : ℝ) * dist y (entropyFiltration w.A.toGaussianGeometry X) ≤ (m : ℝ) * δ := by
      rw [NNReal.coe_natCast]
      exact mul_le_mul_of_nonneg_left distInProof_13 hm0
    have hMulEqBy_239 : (m : ℝ) * δ ≤ (sc.T)⁻¹ / 4 := by
      rw [hAddIdentity_8, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (0 : ℝ) ≤ (sc.T)⁻¹ := by positivity
      nlinarith
    calc ((padicIntDistinct v : ℝ≥0) : ℝ) * (((m : ℝ≥0) : ℝ) * dist y (entropyFiltration w.A.toGaussianGeometry X))
        ≤ 4 * ((sc.T)⁻¹ / 4) := mul_le_mul algebraMapInProof_149 (hMinEqMinLeLeft.trans hMulEqBy_239) (by positivity) (by norm_num)
      _ = (sc.T)⁻¹ := by ring

end ArtinLSeries.Filter.MeasureTheoryRpowLeRpowTheory.OneLeDivCoeNatCastTheory
