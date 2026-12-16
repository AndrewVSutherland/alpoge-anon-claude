module

public import P.BoxTileEstimates.ShearedBoxEstimates.BoxNeZero
public import P.BoxTileEstimates.ShearedBoxEstimates.FamBox
public import P.BoxTileEstimates.ShearedBoxEstimates.PowLeCoeffCondition2
public import P.BoxTileEstimates.ShearedBoxEstimates.LocEqMeasure
public import P.BoxTileEstimates.ShearedBoxEstimates.PowIdentity
public import P.BoxTileEstimates.ShearedBoxEstimates.Indep
import P.GaloisPrimeEstimates.DigitExpansions.IsRatLePrimes

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.BoxDistCommTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

theorem addLePow_168 {k K a ε σ' T e₀ M Θ c casesZero hLamEqLamSubmodule δ₁ sM D : ℝ}
    (hk : 1 ≤ k) (hK0 : 0 ≤ K) (hK : K ≤ k + 1) (ha0 : 0 ≤ a) (haTImpl : a ≤ T) (ha : a ≤ 2 * (sM * Θ))
    (hA1 : sM * Θ ≤ M * Θ ^ 2) (hA2 : sM * Θ ≤ sM * Θ ^ 2) (hPowNonneg_2 : 0 ≤ M * Θ ^ 2) (hPowNonneg_3 : 0 ≤ sM * Θ ^ 2)
    (hc : 200 ≤ c) (hε0 : 0 ≤ ε) (hSubMemPow : ε ≤ 1) (hσ : 1 ≤ σ') (hT : 100 ≤ T) (he₀ : 0 ≤ e₀)
    (hD0 : 0 ≤ D) (hbalanced : D ≤ T) (hnx : casesZero ≤ a + ε) (hδ : δ₁ = 1 + D * σ' * ε)
    (hAddBound_16 : hLamEqLamSubmodule ≤ K * δ₁ + 3 * k * σ' * T) :
    casesZero * (K * (δ₁ + 4) + 10 * K) + a * (K * (e₀ + 2)) + (hLamEqLamSubmodule + (K * (δ₁ + 4) + 10 * K)) * ε ≤
      c * Θ ^ 2 * (M * k + (k + 1) * e₀ * sM) / 2 + k * σ' * (3 * T ^ 2 * ε) := by
  subst hδ
  have hk0Impl : 0 ≤ k := by linarith
  have algebraMapInProof_146 : 0 ≤ σ' := by linarith
  have hT0Impl : 0 ≤ T := by linarith
  have hP : 0 ≤ k * σ' * ε := by positivity
  have hK2 : K ≤ 2 * k := by linarith
  have hW : 0 ≤ K * (1 + D * σ' * ε + 4) + 10 * K := by positivity
  have pairIdentity : casesZero * (K * (1 + D * σ' * ε + 4) + 10 * K) ≤ (a + ε) * (K * (1 + D * σ' * ε + 4) + 10 * K) :=
    mul_le_mul_of_nonneg_right hnx hW
  have g1 : K * D * a ≤ 2 * k * T * T :=
    mul_le_mul (mul_le_mul hK2 hbalanced hD0 (by positivity)) haTImpl ha0 (by positivity)
  have f1 : K * D * a * (σ' * ε) ≤ 2 * k * T * T * (σ' * ε) := mul_le_mul_of_nonneg_right g1 (by positivity)
  have g2 : K * D ≤ 2 * k * T := mul_le_mul hK2 hbalanced hD0 (by positivity)
  have hMulLeMulOfNonnegRightIdentity_2 : K * D * (σ' * ε) ≤ 2 * k * T * (σ' * ε) := mul_le_mul_of_nonneg_right g2 (by positivity)
  have f2 : K * D * (σ' * ε) * ε ≤ K * D * (σ' * ε) :=
    mul_le_of_le_one_right (by positivity) hSubMemPow
  have f3Impl : K * ε ≤ 2 * k * σ' * ε := by
    have := mul_le_mul hK2 hσ (by norm_num) (by positivity)
    nlinarith
  have f4 : K * a ≤ 2 * k * (2 * (sM * Θ)) := mul_le_mul hK2 ha ha0 (by positivity)
  have f5 : K * e₀ * a ≤ (k + 1) * e₀ * (2 * (sM * Θ)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hK he₀) ha ha0 (by positivity)
  have pairIdentity_2 : k * (sM * Θ) ≤ k * (M * Θ ^ 2) := mul_le_mul_of_nonneg_left hA1 hk0Impl
  have valueEqZero_24 : (k + 1) * e₀ * (sM * Θ) ≤ (k + 1) * e₀ * (sM * Θ ^ 2) :=
    mul_le_mul_of_nonneg_left hA2 (by positivity)
  have subgroupRelFderivIdentity : 200 * (k * (M * Θ ^ 2)) ≤ c * (k * (M * Θ ^ 2)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have subgroupRelFderivIdentity_2 : 200 * ((k + 1) * e₀ * (sM * Θ ^ 2)) ≤ c * ((k + 1) * e₀ * (sM * Θ ^ 2)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have mulOneMonomialIdentityGt : k * σ' * ε * (9 * T + 62) ≤ k * σ' * ε * T ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) hP
  have hPowEqLeTrans_20 : hLamEqLamSubmodule * ε ≤ (K * (1 + D * σ' * ε) + 3 * k * σ' * T) * ε := mul_le_mul_of_nonneg_right hAddBound_16 hε0
  have hAddEqValuation_2 : K * D * (σ' * ε) * ε ≤ 2 * k * T * (σ' * ε) := f2.trans hMulLeMulOfNonnegRightIdentity_2
  have hX1 : 0 ≤ k * (M * Θ ^ 2) := mul_nonneg hk0Impl hPowNonneg_2
  have hX2 : 0 ≤ (k + 1) * e₀ * (sM * Θ ^ 2) := by positivity
  linarith [pairIdentity, f1, f3Impl, f4, f5, pairIdentity_2, valueEqZero_24, subgroupRelFderivIdentity, subgroupRelFderivIdentity_2, mulOneMonomialIdentityGt, hPowEqLeTrans_20, hAddEqValuation_2]

theorem distLeAdd_52 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] (y : FamImpl w Γ) {t : ℝ≥0} (ht : 1 ≤ t) {R : ℕ} {o : ℝ}
    (hy : FamilyOperations.CoeffCondition_3 y ((R : ℝ) / t) o) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) :
    dist (t • y.Y X) (BinaryForms.roundedTruncation R (t • y.Y X)) ≤ 2 * (t * o) + 1 := by
  obtain ⟨u, hu, hd⟩ := hy X hX
  have ht0Impl : t ≠ 0 := (lt_of_lt_of_le one_pos ht).ne'
  have htrImpl : (0 : ℝ) < t := lt_of_lt_of_le one_pos (by exact_mod_cast ht)
  have hu' : StepCondition (t • u) (R : ℝ) := by
    have := PrimeNeZeroLamSideData.stepCondition_26 hu ht0Impl
    rwa [mul_div_cancel₀ _ htrImpl.ne'] at this
  have hd' : dist (t • y.Y X) (t • u) ≤ t * o := by
    rw [RadialMetricAction.distIdentity, dist_comm]
    exact mul_le_mul_of_nonneg_left hd htrImpl.le
  have h1 := PrimeNeZeroLamSideData.distBound_204 (x := t • y.Y X) hu'
  have h2 := PrimeNeZeroLamSideData.distBound_235 R (t • y.Y X)
  linarith

theorem distLeAdd_46 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ₁ Γ₂ : Type} {X₁ : MixedSampleSpace → Γ₁} {X₂ : MixedSampleSpace → Γ₂} (h1 : Loc X₁) (h2 : Loc X₂)
    {T δ : ℝ} (hT : 1 ≤ T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hn1 : radius (entropyFiltration w.A.toGaussianGeometry X₁) ≤ T)
    (hn2 : radius (entropyFiltration w.A.toGaussianGeometry X₂) ≤ T) (t : ℝ≥0) {R : ℕ}
    (hR : (t : ℝ) * (2 * (20 * T * (1 + Real.log (T / δ)))) ≤ R) :
    dist (BinaryForms.roundedTruncation R (t • entropyFiltration w.A.toGaussianGeometry X₁ ⊞₂ t • entropyFiltration w.A.toGaussianGeometry X₂))
      (t • entropyFiltration w.A.toGaussianGeometry X₁ ⊞₂ t • entropyFiltration w.A.toGaussianGeometry X₂) ≤ 4 * t * δ + 1 := by
  have expInProof_149 : H X₁ ≤ T ^ 2 := by
    rw [← radius_sq_entropyFiltration_eq_entropy (W := w.A.toGaussianGeometry) h1]
    exact pow_le_pow_left₀ (valueNonneg _) hn1 2
  have hH2 : H X₂ ≤ T ^ 2 := by
    rw [← radius_sq_entropyFiltration_eq_entropy (W := w.A.toGaussianGeometry) h2]
    exact pow_le_pow_left₀ (valueNonneg _) hn2 2
  obtain ⟨y₁, hy₁, hd₁, -⟩ := isRatLePrimes w.bGt h1 hT hδ hδ1 expInProof_149
  obtain ⟨y₂, hy₂, hd₂, -⟩ := isRatLePrimes w.bGt h2 hT hδ hδ1 hH2
  set x := t • entropyFiltration w.A.toGaussianGeometry X₁ ⊞₂ t • entropyFiltration w.A.toGaussianGeometry X₂ with hx
  have ht0Impl : (0 : ℝ) ≤ t := t.2
  have hu : StepCondition (t • y₁ ⊞₂ t • y₂) ((R : ℕ) : ℝ) :=
    ((hy₁.range.smul t).box (hy₂.range.smul t)).mono (by linarith)
  have hd : dist x (t • y₁ ⊞₂ t • y₂) ≤ 2 * t * δ := by
    have e := RadialMetricAction.distBound (t • entropyFiltration w.A.toGaussianGeometry X₁) (t • entropyFiltration w.A.toGaussianGeometry X₂) (t • y₁) (t • y₂)
    rw [RadialMetricAction.distIdentity, RadialMetricAction.distIdentity, dist_comm (entropyFiltration w.A.toGaussianGeometry X₁), dist_comm (entropyFiltration w.A.toGaussianGeometry X₂)] at e
    have e1 := mul_le_mul_of_nonneg_left hd₁ ht0Impl
    have e2 := mul_le_mul_of_nonneg_left hd₂ ht0Impl
    linarith
  have h3 := PrimeNeZeroLamSideData.distBound_204 (x := x) hu
  have h4 := PrimeNeZeroLamSideData.distBound_235 R x
  rw [dist_comm]
  linarith

theorem logLeCard_2 {σ : Type} [Fintype σ] [DecidableEq σ] {N : σ → ℕ} [∀ α, NeZero (N α)] {T : ℝ}
    (hT : 0 ≤ T) (hM : (Fintype.card σ : ℝ) ≤ T) (hN : ∀ α, Real.log (N α) ≤ T / 100) :
    Real.log (Fintype.card (Box N)) ≤ T ^ 2 := by
  have hcard : ((Fintype.card (Box N) : ℕ) : ℝ) = ∏ α, (N α : ℝ) := by
    simp only [BoxShearEstimates.Box, Fintype.card_pi, ZMod.card]
    push_cast
    rfl
  rw [hcard, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (N α))]
  have hsum : ∑ α, Real.log (N α) ≤ Fintype.card σ * (T / 100) := by
    have := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hN α
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  nlinarith

end ArtinLSeries.BoxTileEstimates.BoxDistCommTheory
