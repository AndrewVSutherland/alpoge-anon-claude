module

public import P.ResidueBoxFamilies.OrderReduction.BoxNatCastZmodVal
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.OrderReduction.EvalIffEqMove

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.LieSubNormalizerClsData

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

theorem existsMatrixNeZero_7 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → MatrixInProof} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ realInProof_39 : ℝ}
    (κ : ℝ≥0),
    ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.e ≤ (sc.T ^ c)⁻¹ → NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).SubringLamCondition m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → FamilyOperations.ElimBoundHRData S S₁ realInProof_39 → κ * R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → κ * D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ κ → κ ≤ 100 → (∀ α j k, κ * P α j k ≤ 1) →
    ∀ s : mvPolynomialInProof_2 w sc h η P q D R o ε,
      ∃ s' : mvPolynomialInProof_2 w sc h η (matrixInProof_119 κ P) q (κ * D + S₁ ^ 6 * Real.log S) (κ * R + realInProof_39) (κ * o + realInProof_39)
          (κ * ε + o₁ sc),
        s'.y = s.y.smul κ ∧ ∀ δ : ℝ, ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η P) s.y lo U δ →
          ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_119 κ P)) s'.y lo (U - 10 * Real.log sc.T) (κ * δ + o₁ sc) := by
  obtain ⟨c, hc⟩ := ArtinLSeries.BoxShearEstimates.evalIffEqMove
  refine ⟨c, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ realInProof_39 κ hT he hSup hP hzcImpl hz hz1Impl hcard hr hR hcardImpl
    hD hq hlo hLogBound_56 cardInProof_127 hU h1 hmarkedImpl hExpIdentity_19 s
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.hPowBound_6
  have hS : (100 : ℝ) ≤ S := hr.hPowLeS
  have hOneStrictBound_3 : (1 : ℝ) ≤ κ := by exact_mod_cast h1
  have hPowEqBy_213 : (κ : ℝ) ≤ 100 := by exact_mod_cast hmarkedImpl
  have hR' : R ≤ S₁ / 2 := by
    rcases le_or_gt 0 R with h0 | h0
    · nlinarith
    · linarith
  have hD' : D ≤ S / 10 ^ 10 := by
    rcases le_or_gt 0 D with h0 | h0
    · nlinarith
    · have : (0 : ℝ) ≤ S / 10 ^ 10 := by positivity
      linarith
  have epInProof_3 : ∀ α, (matrixInProof_119 κ P α).SubringLamCondition m k₀ k₁ := by
    intro α
    obtain ⟨h1Impl, h2', h3Impl, h4Impl⟩ := hP α
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k a b hab
      show κ * P α b k ≤ κ * P α a k
      exact mul_le_mul_of_nonneg_left (h1Impl k hab) (by positivity)
    · intro j k
      exact hExpIdentity_19 α j k
    · intro j k hj
      show κ * P α j k = 0
      rw [h3Impl j k hj, mul_zero]
    · intro j k hNeInProof
      refine h4Impl j k fun h0 => hNeInProof ?_
      show κ * P α j k = 0
      rw [h0, mul_zero]
  have hIntermediateFieldEqTop_4 : (κ : ℝ) ≤ S₁ := by linarith
  have hMulLeOne_3 : 1 + (κ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have hLamEqZeroLe : ((10 : ℝ) ^ (5000 : ℕ)) ^ (1 / 100 : ℝ) = (10 : ℝ) ^ (50 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
      norm_num
    have hle := Real.rpow_le_rpow (by positivity) hT.1 (by norm_num : (0 : ℝ) ≤ 1 / 100)
    rw [hLamEqZeroLe] at hle
    have hmarkedIff : (101 : ℝ) ≤ (10 : ℝ) ^ (50 : ℕ) := by norm_num
    linarith
  exact hc κ hT he hSup hP hzcImpl hz hz1Impl hcard hr hR' hcardImpl hD' hq hlo hLogBound_56 hU epInProof_3 hIntermediateFieldEqTop_4 hMulLeOne_3 cardInProof_127 s

end ArtinLSeries.CutOutInWeightImpl.LieSubNormalizerClsData
