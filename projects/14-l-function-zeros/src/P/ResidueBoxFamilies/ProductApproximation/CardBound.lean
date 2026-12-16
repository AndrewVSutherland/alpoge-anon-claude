module

public import P.ResidueBoxFamilies.ProductApproximation.CardLeSqrt
public import P.ResidueBoxFamilies.ProductApproximation.RLePow

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.CutOutInWeightImpl.LieSubNormalizerClsData

theorem artinLSeriesCutOutInWeight_9 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U U' zc : ℝ} (hAddGt : U' ≤ U)
    (hS : NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo U zc) : NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo U' zc := by
  intro P hP
  obtain ⟨h1, h2⟩ := hS P hP
  exact ⟨fun Q _ a b => h1 Q a (b.trans hAddGt), fun q _ a b => h2 q a (b.trans hAddGt)⟩

theorem cardBound_159 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → MatrixInProof} {D R o ε S S₁ realInProof_39 : ℝ} (e j h₀ : ℕ),
    ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.e ≤ (sc.T ^ c)⁻¹ → NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).SubringLamCondition m k₀ k₁) → 0 < h → 0 < η → k₀ ≤ k₁ →
    zc ≤ Real.log ((2 ^ (e - 2 * j * h₀) : ℕ) : ℝ) → e * Real.log 2 ≤ z → 1 ≤ z →
    2 ^ (h₀ + 1) * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → FamilyOperations.ElimBoundHRData S S₁ realInProof_39 →
    2 ^ (h₀ + 1) * (Fintype.card σ : ℝ) * z ≤ S₁ →
    2 ^ h₀ * (10 ^ 5 * (Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + 1)) ≤ S₁ →
    10 ^ 12 * (S₁ ^ 6 * Real.log S) ≤ S → 2 ^ h₀ * R ≤ S₁ / 16 →
    2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 11 →
    e * Real.log 2 + (30 * h₀ + 60) * Real.log sc.T ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) →
    lo + (c + 30) * Real.log sc.T ≤ U - (30 * h₀ + 5) * Real.log sc.T → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + realInProof_39) ≤ S₁ / 8 →
    sc.T ^ 10 ≤ (2 : ℝ) ^ j → (2 : ℝ) ^ j ≤ 2 * sc.T ^ 10 → 2 * j * h₀ ≤ e →
    ∀ s : mvPolynomialInProof_2 w sc h η P (fun _ => 2 ^ e) D R o ε,
      ∃ s' : mvPolynomialInProof_2 w sc h η (matrixInProof_171 h₀ P) (fun _ => 2 ^ (e - 2 * j * h₀)) (2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S))
          (2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + realInProof_39))
          (2 ^ h₀ * (o + 70 * realInProof_39))
          (2 ^ h₀ * (ε + 4 * o₁ sc) + Real.sqrt (m * ((k₁ - k₀ : ℤ) * η) / 2 ^ h₀) + o₁ sc),
        ∀ δ : ℝ, ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η P) s.y lo U δ →
          ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_171 h₀ P)) s'.y lo (U - (30 * h₀ + 5) * Real.log sc.T)
            (2 ^ (h₀ + 1) * (δ + 4 * o₁ sc) + ResidueFamilyEstimates.artinLSeries_4 sc) := by
  obtain ⟨c₁, hI⟩ := cardLeSqrt_4
  obtain ⟨c₂, hInsertNotMem⟩ := rLePow_3
  refine ⟨max c₁ c₂, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P D R o ε S S₁ realInProof_39 e j h₀ hT he hS hP hh hη hk hzcImpl hValueEqZero_24 hz1Impl hcTImpl hCardLeR
    hcSImpl hsq hPowBound_77 hR hD hU hUT hlo hzlImpl hcard hHaveIIdentity hHidealIdentity hj1 hj2 hAlgebraMapEqJInv s
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have hpowImpl : ∀ c' ≤ max c₁ c₂, sc.e ≤ (sc.T ^ c')⁻¹ := fun c' hc' =>
    he.trans (inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ coefficientNormInProof hc'))
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hLogEqMulNonneg_2 : 0 ≤ (h₀ : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) hLogBound_37
  have hLogIdentity_3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hm1 : (c₁ : ℝ) ≤ ((max c₁ c₂ : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
  have hm2Impl : (c₂ : ℝ) ≤ ((max c₁ c₂ : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  have hOneLeLo : lo + (c₁ + 30) * Real.log sc.T ≤ U - 30 * h₀ * Real.log sc.T := by
    linarith [mul_le_mul_of_nonneg_right hm1 hLogBound_37]
  have hLogEqBy_2 : lo + (c₂ + 30) * Real.log sc.T ≤ U - 30 * h₀ * Real.log sc.T := by
    linarith [mul_le_mul_of_nonneg_right hm2Impl hLogBound_37]
  have hcz : 0 ≤ (Fintype.card σ : ℝ) * z := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have logInProof_150 : Real.log ((2 ^ (e - 2 * j * h₀) : ℕ) : ℝ) = ((e - 2 * j * h₀ : ℕ) : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
  have hqe : ((e - 2 * j * h₀ : ℕ) : ℝ) ≤ e := by exact_mod_cast Nat.sub_le e (2 * j * h₀)
  have hlq : Real.log ((2 ^ (e - 2 * j * h₀) : ℕ) : ℝ) ≤ e * Real.log 2 := by
    rw [logInProof_150]; exact mul_le_mul_of_nonneg_right hqe hLogIdentity_3
  obtain ⟨s₁, hA₁⟩ := hI e j h₀ hT (hpowImpl c₁ (le_max_left _ _)) hS hP hzcImpl hValueEqZero_24 hz1Impl hcTImpl hCardLeR hcSImpl hsq hPowBound_77 hR hD
    (by linarith) hOneLeLo hzlImpl hcard hHaveIIdentity hHidealIdentity hj1 hj2 hAlgebraMapEqJInv s
  have h2p : (0 : ℝ) < 2 ^ h₀ := by positivity
  have hle2 : (2 : ℝ) ^ h₀ ≤ 2 ^ (h₀ + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
  have hCardEqBy_161 : 2 ^ h₀ * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [mul_assoc] at hcTImpl ⊢; exact (mul_le_mul_of_nonneg_right hle2 hcz).trans hcTImpl
  have hLeTransIdentity_17 : 2 ^ h₀ * (Fintype.card σ : ℝ) * z ≤ S₁ := by
    rw [mul_assoc] at hcSImpl ⊢; exact (mul_le_mul_of_nonneg_right hle2 hcz).trans hcSImpl
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hCardLeR.hPowBound_6
  have hδr : realInProof_39 ≤ 1 := hCardLeR.hOneBound
  have hLogEqLogNonneg_42 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have hSqrtEqMulNonneg : 0 ≤ Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ :=
    mul_nonneg (Real.sqrt_nonneg _) hLogEqLogNonneg_42
  have hRh : 2 ^ h₀ * (R + 5000 * Real.sqrt (2 ^ h₀ * Fintype.card σ * z) * Real.log S₁ + realInProof_39) ≤ S₁ / 2 := by
    linarith
  have isHomogeneousTotalDegree_4 : 2 ^ h₀ * (D + 50 * S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 10 := by
    have : (0 : ℝ) ≤ S := by linarith [hCardLeR.hPowLeS]
    linarith
  have hSup := artinLSeriesCutOutInWeight_9 (show U - 30 * h₀ * Real.log sc.T + 30 * Real.log sc.T ≤ U + 30 * Real.log sc.T by
    have : (0 : ℝ) ≤ 30 * h₀ * Real.log sc.T := by positivity
    linarith) hS
  obtain ⟨s₂, -, hA₂⟩ := hInsertNotMem (q := fun _ => 2 ^ (e - 2 * j * h₀)) (U := U - 30 * h₀ * Real.log sc.T) hT
    (hpowImpl c₂ (le_max_right _ _)) hSup hP hh hη hk (fun _ => hzcImpl) (fun _ => hlq.trans hValueEqZero_24) hz1Impl hCardEqBy_161 hCardLeR hRh hLeTransIdentity_17
    isHomogeneousTotalDegree_4 (fun _ => by nlinarith) hLogEqBy_2 hzlImpl hcard (by linarith) (by nlinarith) s₁
  refine ⟨s₂, fun δ hδ => ?_⟩
  have key := hA₂ _ (hA₁ δ hδ)
  have e1 : U - 30 * h₀ * Real.log sc.T - 5 * Real.log sc.T = U - (30 * h₀ + 5) * Real.log sc.T := by ring
  have e2 : 2 * (2 ^ h₀ * (δ + 4 * o₁ sc)) + ResidueFamilyEstimates.artinLSeries_4 sc = 2 ^ (h₀ + 1) * (δ + 4 * o₁ sc) + ResidueFamilyEstimates.artinLSeries_4 sc := by
    ring
  rw [e1, e2] at key
  exact key

end ArtinLSeries.CutOutInWeightImpl
