module
public import P.GaloisResidueFamilies.DepthFamilyDistances.ZModLePow
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.SysPowLeOneTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

theorem expLePow {G e d cl B₁ B₂ Λ : ℝ} (hG : 100 ≤ G) (he0 : 0 < e) (he1 : e ≤ 1 / 100) (hd0Impl : 0 ≤ d)
    (hd : d ≤ G) (hclImpl : cl ≤ G) (hB₁ : B₁ ≤ 100 * G ^ 5 / e) (hB₂ : B₂ ≤ 100 * G ^ 5 / e)
    (hΛ : (G / e) ^ 20 ≤ Λ) :
    d * (B₁ + B₂ + cl * (6 * G) * (2 * (6 * G) / e)) / (e ^ 2 / (8 * (6 * G)) * Λ) ≤ 1 / 10 := by
  set M := G / e with hMdefImpl
  have hM : 10 ^ 4 ≤ M := by rw [hMdefImpl, le_div_iff₀ he0]; nlinarith
  have hGLeMul : G = M * e := by rw [hMdefImpl, div_mul_cancel₀ _ he0.ne']
  have hM0Impl : 0 ≤ M := by linarith
  have hSubringIdentityBound : (10 : ℝ) ^ 8 ≤ M ^ 13 :=
    le_trans (by nlinarith) (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ M) (by norm_num : 2 ≤ 13))
  have hValueNonneg_23 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hG0Impl : 0 < G := by linarith
  have hPowEqPowLePowRight_191 : G ^ 3 ≤ G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hnum : B₁ + B₂ + cl * (6 * G) * (2 * (6 * G) / e) ≤ 272 * G ^ 5 / e := by
    have h1 : cl * (6 * G) * (2 * (6 * G) / e) ≤ G * (6 * G) * (2 * (6 * G) / e) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hclImpl (by positivity)) (by positivity)
    have h2 : G * (6 * G) * (2 * (6 * G) / e) = 72 * (G ^ 3 / e) := by ring
    have h3 : G ^ 3 / e ≤ G ^ 5 / e := div_le_div_of_nonneg_right hPowEqPowLePowRight_191 he0.le
    have h4 : 100 * G ^ 5 / e = 100 * (G ^ 5 / e) := by ring
    have h5 : 272 * G ^ 5 / e = 272 * (G ^ 5 / e) := by ring
    rw [h4] at hB₁ hB₂
    rw [h5]
    linarith
  have hdn : d * (B₁ + B₂ + cl * (6 * G) * (2 * (6 * G) / e)) ≤ 272 * G ^ 6 / e := by
    have h1 := mul_le_mul_of_nonneg_left hnum hd0Impl
    have h2 : d * (272 * G ^ 5 / e) ≤ G * (272 * G ^ 5 / e) := mul_le_mul_of_nonneg_right hd (by positivity)
    have h3 : G * (272 * G ^ 5 / e) = 272 * G ^ 6 / e := by ring
    linarith
  have key : 130560 * G ^ 7 ≤ e ^ 3 * Λ := by
    have h1 : 130560 * G ^ 7 = (M ^ 7 * e ^ 3) * (130560 * e ^ 4) := by rw [hGLeMul]; ring
    have hBijectiveKerEqSpanEq : e ^ 4 ≤ 1 := pow_le_one₀ he0.le (by linarith)
    have h2 : (M ^ 7 * e ^ 3) * (130560 * e ^ 4) ≤ (M ^ 7 * e ^ 3) * M ^ 13 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h3 : (M ^ 7 * e ^ 3) * M ^ 13 = e ^ 3 * M ^ 20 := by ring
    have h4 : e ^ 3 * M ^ 20 ≤ e ^ 3 * Λ := mul_le_mul_of_nonneg_left hΛ (by positivity)
    linarith
  have hpos : 0 < e ^ 2 / (8 * (6 * G)) * Λ := by positivity
  rw [div_le_iff₀ hpos]
  have hr : 272 * G ^ 6 / e ≤ 1 / 10 * (e ^ 2 / (8 * (6 * G)) * Λ) := by
    have hL : 272 * G ^ 6 / e = 130560 * G ^ 7 / (480 * G * e) := by
      first | (field_simp; ring) | field_simp
    have hR : 1 / 10 * (e ^ 2 / (8 * (6 * G)) * Λ) = e ^ 3 * Λ / (480 * G * e) := by
      first | (field_simp; ring) | field_simp
    rw [hL, hR]
    exact div_le_div_of_nonneg_right key (by positivity)
  linarith

theorem coneIdentity_71 (w₀ : ZeroFreeHalfPlane.PairMemDomUpperData) (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (κ : ℝ≥0)
    {E : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) : w₀.coneImpl P n (κ • a) E = κ • w₀.coneImpl P n a E := by
  unfold ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl
  split_ifs with h7
  · rw [ZeroFreeHalfPlane.Cone.matrixMatrixMembershipMem (w₀.sys P h7) ha κ hE, Core.isometryDistEqEq]
  · exact (RadialMetricAction.valueEqZero_10 κ).symm

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem spanIdentity_133 (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) (P : Nat.Primes) {n : ℕ} {a : ArtinLSeries.MeasurableBddAboveCarrier L}
    (ha : ∀ τ, MeasurableCondition n (a τ)) (κ : ℝ≥0) (E : Unit × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n))
    (hE : IsUniformLocal fun o i => E i o) :
    (boxSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.derivationInProof.coneImpl P n ((κ • a) p.2) (E p)) =
      κ • boxSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.derivationInProof.coneImpl P n (a p.2) (E p) := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  rw [ZeroFreeHalfPlane.spanIdentity_3]
  refine congrArg _ (funext fun p => ?_)
  exact coneIdentity_71 w.derivationInProof P (ha p.2) κ (volumeIco (q := fun _ => (P : ℕ) ^ n) hE p)

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.SysPowLeOneTheory
