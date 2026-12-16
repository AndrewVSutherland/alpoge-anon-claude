module
public import P.BoxTileEstimates.ModulusFrames.Frame
import P.GaloisPrimeEstimates.ScaleParameters.IsRatLeSuppLog

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace HtsHvvTheory

theorem powLeMatrix_34 {A : ArithmeticGaussianGeometry} (y x : A.M.F) {ρ : ℝ≥0} (hρ : 0 < (ρ : ℝ)) :
    radius (y ⊞₂ ρ • x) * radius x - ρ * radius x ^ 2 ≤ conePairing y x + radius y ^ 2 / (2 * ρ) := by
  have hN2 : radius (y ⊞₂ ρ • x) ^ 2 = radius y ^ 2 + (ρ : ℝ) ^ 2 * radius x ^ 2 + 2 * ρ * conePairing y x := by
    rw [powEqMatrix, valuationIdentity_3, matrixIdentity_2]; ring
  have hq : radius (y ⊞₂ ρ • x) * radius x - ρ * radius x ^ 2 - conePairing y x ≤ radius y ^ 2 / (2 * ρ) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (radius (y ⊞₂ ρ • x) - ρ * radius x)]
  linarith

end HtsHvvTheory

open HtsHvvTheory

theorem oneLeLog_32 : ∃ C : ℝ, 0 < C ∧ ∀ (w : PairMemDomUpperData) (y x : w.A.M.F) (R D o Hx Rx submoduleInProof_39 T : ℝ) (ρ t : ℝ≥0)
    (Qs : Finset Nat.Primes) (γ : Nat.Primes → ℝ), y.firstMoment = 0 → w.IsHomogeneousSubalgebraCondition y R D o → QuantitativeCondition w.A x →
    radius x ^ 2 ≤ Hx → w.IsHomogeneousSubalgebraCondition (ρ • x) Rx submoduleInProof_39 (1 / (4 * T)) → 1 ≤ R → 1 ≤ Hx → 1 ≤ Rx → 0 ≤ submoduleInProof_39 →
    100 ≤ T → 0 ≤ o → o ≤ 1 → 1 ≤ ρ →
    (∀ P ∈ Qs, γ P ≤ w.rootInProof_3 P y (t • x)) →
      w.IsHomogeneousSubalgebraCondition (y ⊞₂ ρ • x) (2 * (R + Rx + 4))
        (D - ∑ P ∈ Qs, Real.log P * γ P +
          t * (∑ P ∈ Qs, Real.log P) * (conePairing y x + radius y ^ 2 / (2 * ρ)) +
          C * t * (∑ P ∈ Qs, Real.log P) * (o + 1 / T) * Real.sqrt Hx + submoduleInProof_39 +
          2000 * (R + Rx + 4) * Real.log (32 * (R + Rx + 4) * T))
        (o + 1 / T) := by
  refine ⟨100, by norm_num, ?_⟩
  intro w y x R D o Hx Rx submoduleInProof_39 T ρ t Qs γ hy0 hyA hx hxH hCoeffMemComap hR hH castAddInProof_7 hordle hT hONonneg_2 hPrimrecSuccIdentity hρ hγ
  obtain ⟨x₀, hx₀, hxe⟩ := hx
  have hT0Impl : 0 < T := by linarith
  have algebraMapInProof_148 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have kInProof : (0 : ℝ) < ρ := by linarith
  have ht0Impl : (0 : ℝ) ≤ t := t.coe_nonneg
  have hx0 : x.firstMoment = 0 := by rw [← hxe]; exact (w.A.toGaussianGeometry.normIdentity hx₀).1
  have hnx : radius x ≤ Real.sqrt Hx := (le_abs_self _).trans (Real.abs_le_sqrt hxH)
  have hp0 : (ρ • x).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hx0, mul_zero]
  obtain ⟨w₁, h₁, hd₁⟩ := hyA
  have hPowBound_73 : w.d.D w₁ ≤ D := h₁.ht
  let ν : ArithmeticGaussianGeometry.CharZeroInjectiveCondition w.A :=
    ⟨Qs, fun P => (w.A.pl P).isUnitIffEval (t • x), fun P => ((w.A.pl P).integralIdentityIdentity (t • x) (t • x)).2.1⟩
  have hδ : (0 : ℝ) < 1 / (16 * T) := by positivity
  have hδ1 : 1 / (16 * T) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  obtain ⟨v, hvImpl, hRangeNotMem, hν⟩ := isRatLeSuppLog w h₁ hp0 hCoeffMemComap hδ hδ1 hR castAddInProof_7 rfl rfl
  have hVDistinct := hν ν
  simp only [suppLogEqHeight] at hVDistinct
  have hargImpl : 2 * (R + Rx + 4) / (1 / (16 * T)) = 32 * (R + Rx + 4) * T := by field_simp; ring
  rw [hargImpl] at hVDistinct
  have hE : 1 / (4 * T) + 8 * (1 / (16 * T)) ≤ 1 / T := by
    have : 1 / (4 * T) + 8 * (1 / (16 * T)) = 3 / 4 * (1 / T) := by field_simp; ring
    rw [this]
    have : 0 < 1 / T := by positivity
    linarith
  have hctr : ∀ z : w.A.M.F, z.firstMoment = 0 → z.shiftByNegFirstMoment = z := fun z hz => by
    rw [L2Filtration.shiftByNegFirstMoment, hz, neg_zero, L2Filtration.natAbsEqX]
  have hMulIdentityIdentity_3 : (t • x).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hx0, mul_zero]
  have polynomialIff_13 : (y ⊞₂ ρ • x).firstMoment = 0 := by rw [L2Filtration.addIdentity, hy0, hp0, add_zero]
  set L := ∑ P ∈ Qs, Real.log (P : ℕ) with hL
  have hL0Impl : 0 ≤ L := Finset.sum_nonneg fun P _ => Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have htsImpl : suppLog_2 ν = L * (t * radius x) := by
    show ∑ P ∈ Qs, Real.log (P : ℕ) * dist ((w.A.pl P).isUnitIffEval (t • x)) L2Point.o = L * (t * radius x)
    rw [hL, Finset.sum_mul]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [(w.A.pl P).distIdentity_5, hctr _ hMulIdentityIdentity_3, valuationIdentity_3]
  have hts' : suppLog_2 ν ≤ L * t * Real.sqrt Hx := by
    rw [htsImpl, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hnx (mul_nonneg hL0Impl ht0Impl)
  have hts0 : 0 ≤ suppLog_2 ν := valueNonneg_25 ν
  have hby : ∑ P ∈ Qs, Real.log (P : ℕ) * γ P ≤ boundedDegreeMembership ν y := by
    show _ ≤ ∑ P ∈ Qs, Real.log (P : ℕ) * (w.A.pl P).b y ((w.A.pl P).isUnitIffEval (t • x))
    exact Finset.sum_le_sum fun P hP =>
      mul_le_mul_of_nonneg_left (hγ P hP) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
  have hMatrixBound : boundedDegreeMembership ν (y ⊞₂ ρ • x) - boundedDegreeMembership ν (ρ • x) ≤
      t * L * (conePairing y x + radius y ^ 2 / (2 * ρ)) := by
    show ∑ P ∈ Qs, Real.log (P : ℕ) * (w.A.pl P).b (y ⊞₂ ρ • x) ((w.A.pl P).isUnitIffEval (t • x)) -
        ∑ P ∈ Qs, Real.log (P : ℕ) * (w.A.pl P).b (ρ • x) ((w.A.pl P).isUnitIffEval (t • x)) ≤ _
    rw [← Finset.sum_sub_distrib, hL, mul_comm (t : ℝ), mul_assoc, Finset.sum_mul]
    refine Finset.sum_le_sum fun P _ => ?_
    have differentiableOnEqExp : 0 ≤ Real.log (P : ℕ) := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ differentiableOnEqExp
    have hupImpl := (le_abs_self _).trans ((w.A.pl P).distBound_13 (y ⊞₂ ρ • x) ((w.A.pl P).isUnitIffEval (t • x)))
    rw [(w.A.pl P).distIdentity_5, hctr _ polynomialIff_13, hctr _ hMulIdentityIdentity_3, valuationIdentity_3] at hupImpl
    have hlo := ((w.A.pl P).matrixEqDist (ρ • x) (t • x)).1
    rw [hctr _ hp0, hctr _ hMulIdentityIdentity_3, matrixIdentity_9, matrixEqPow] at hlo
    have hk' := mul_le_mul_of_nonneg_left (powLeMatrix_34 y x kInProof) ht0Impl
    have e1 : (t : ℝ) * (radius (y ⊞₂ ρ • x) * radius x - ρ * radius x ^ 2) =
        radius (y ⊞₂ ρ • x) * (t * radius x) - ρ * t * radius x ^ 2 := by ring
    linarith
  have hw₁ := (abs_le.mp (distUnfold ν w₁ y)).1
  have hDistEqMulLeMulOfNonnegRight : dist w₁ y * suppLog_2 ν ≤ o * suppLog_2 ν := mul_le_mul_of_nonneg_right hd₁ hts0
  have hdist : dist v (y ⊞₂ ρ • x) ≤ o + 1 / T := by
    have h1 := dist_triangle v (w₁ ⊞₂ ρ • x) (y ⊞₂ ρ • x)
    have h2 := distBound w₁ (ρ • x) y (ρ • x)
    rw [dist_self] at h2
    linarith
  have hvv := (abs_le.mp (distUnfold ν v (y ⊞₂ ρ • x))).2
  have hvv' : dist v (y ⊞₂ ρ • x) * suppLog_2 ν ≤ (o + 1 / T) * suppLog_2 ν :=
    mul_le_mul_of_nonneg_right hdist hts0
  have hMulLeMulOfNonnegRightIdentity_57 := mul_le_mul_of_nonneg_right hE hts0
  have hErrBound : (2 * o + 2 * (1 / T)) * suppLog_2 ν ≤ 100 * t * L * (o + 1 / T) * Real.sqrt Hx := by
    have h1 : (2 * o + 2 * (1 / T)) * suppLog_2 ν ≤ (2 * (o + 1 / T)) * (L * t * Real.sqrt Hx) :=
      mul_le_mul (by linarith) hts' hts0 (by positivity)
    have h2 : 0 ≤ (o + 1 / T) * (L * t * Real.sqrt Hx) := by positivity
    have e3Impl : 100 * (t : ℝ) * L * (o + 1 / T) * Real.sqrt Hx = 100 * ((o + 1 / T) * (L * t * Real.sqrt Hx)) := by
      ring
    have e4 : 2 * (o + 1 / T) * (L * t * Real.sqrt Hx) = 2 * ((o + 1 / T) * (L * t * Real.sqrt Hx)) := by ring
    linarith
  have e2 : (2 * o + 2 * (1 / T)) * suppLog_2 ν =
      o * suppLog_2 ν + (o + 1 / T) * suppLog_2 ν + 1 / T * suppLog_2 ν := by ring
  refine ⟨v, ⟨hvImpl.fin, hvImpl.mean, hvImpl.range, ?_⟩, hdist⟩
  linarith only [hVDistinct, hPowBound_73, hw₁, hDistEqMulLeMulOfNonnegRight, hvv, hvv', hMulLeMulOfNonnegRightIdentity_57, hby, hMatrixBound, hErrBound, e2]

end ArtinLSeries
