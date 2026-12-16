module
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.PsiLeSupp

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace CastRingHomSeparableCondition

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (ν : A.CharZeroInjectiveCondition) {B : ℕ} (c : Nat.Primes →
    Fin B) {a : ℝ} {y : A.M.F}

end CastRingHomSeparableCondition

namespace ArakelovDegree
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A)

section Helpers
variable (ν : A.CharZeroInjectiveCondition) {B : ℕ} (c : Nat.Primes → Fin B) {a : ℝ} {y : A.M.F}

private theorem powBoundInProof_484 {B β a ϱ ε t Λ : ℝ} (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (ha : 0 < a)
    (hLamBound_3 : 0 < ϱ) (hε : 0 ≤ ε) (hΛ : Λ = 2 * β * a / ϱ) (ht : t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε /
             Λ)) ^ 2) :
    Λ / 2 * ϱ ^ 2 + ε + B * a * t ≤ 3 * β * a * ϱ + 9 * β ^ 2 * ε := by
  have hValuePos_27 : 0 < β := by linarith
  have hValueNonneg_39 : 0 < Λ := by
    rw [hΛ]
    positivity
  set s := √(ε / Λ)
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have s2 : s ^ 2 = ε * ϱ / (2 * β * a) := by
    rw [Real.sq_sqrt (by positivity), hΛ]
    field_simp
  have e1 : Λ / 2 * ϱ ^ 2 = β * a * ϱ := by
    rw [hΛ]
    field_simp
  have e2 : 2 * a / Λ = ϱ / β := by
    rw [hΛ]
    field_simp
  rw [e2] at ht
  have BtImpl : B * t ≤ β ^ 2 * (ϱ / β + 8 * s) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (B * t) ^ 2 = B ^ 2 * t ^ 2 := by ring
      _ ≤ B ^ 2 * (B * (ϱ / β + 8 * s) ^ 2) := by gcongr
      _ = (β ^ 2 * (ϱ / β + 8 * s)) ^ 2 := by
        rw [mul_pow, ← pow_mul, hB]
        ring
  have am : 8 * β ^ 2 * a * s ≤ β * a * ϱ + 8 * β ^ 2 * ε := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have e : (8 * β ^ 2 * a * s) ^ 2 = 32 * (β * a * ϱ) * (β ^ 2 * ε) := by
      rw [mul_pow, s2]
      field_simp
      ring
    rw [e]
    nlinarith [sq_nonneg (β * a * ϱ - 8 * (β ^ 2 * ε))]
  have e3Impl : a * (β ^ 2 * (ϱ / β + 8 * s)) = β * a * ϱ + 8 * β ^ 2 * a * s := by field_simp
  have := mul_le_mul_of_nonneg_left BtImpl ha.le
  have := le_mul_of_one_le_left hε (one_le_pow₀ (n := 2) hβ)
  linarith

private theorem inlInrCastPos_2 {R : ℝ} {N : ℕ} (hN : 0 < N) (hy : StepLogCondition y 1 R) : StepLogCondition y (1 / N) R := by
  refine ⟨fun b => ?_, hy.2⟩
  have inlInr_2 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [show b / (1 / (N : ℝ)) = b * N by field_simp]
  have h1 : b ≤ 1 / (N : ℝ) * (⌈b * N⌉ : ℝ) := by
    rw [one_div_mul_eq_div, le_div_iff₀ inlInr_2]
    exact Int.le_ceil _
  have h2 : 1 / (N : ℝ) * (⌈b * N⌉ : ℝ) ≤ (⌈b⌉ : ℝ) := by
    rw [one_div_mul_eq_div, div_le_iff₀ inlInr_2]
    have : ⌈b * N⌉ ≤ ⌈b⌉ * (N : ℤ) :=
      Int.ceil_le.2 (by push_cast; exact mul_le_mul_of_nonneg_right (Int.le_ceil b) inlInr_2.le)
    exact_mod_cast this
  have hb : y.step b = y.step ⌈b⌉ := by simpa using hy.1 b
  exact le_antisymm (hb.le.trans (y.anti h2)) (y.anti h1)

private theorem logBound_112 [NeZero B] {I : Fin B →
    Finset MixedAlphabetIndex} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ adjoinLeSubmodule (coordinatePartition (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (hs : ∀ i,
        CastRingHomSeparableCondition.size ν c i ≤ a)
    {C₀ β : ℝ} (hC₀ : d.LogPrimesLogCondition C₀) (C0 : 0 ≤ C₀) (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (hBBound_13 : β ≤
        B) (ha : 1 < a)
    {R : ℕ} (hR : (1 : ℝ) ≤ R) (xEqZero : A.IsFiniteStepGenerated y) (hy : StepLogCondition y 1 R) :
    -d.suppLog ν y ≤ 3 * β * a * radius y.shiftByNegFirstMoment + (18 * C₀ + 33) * β ^ 2 * R * Real.log (2 + R * B * a) := by
  have B1Impl : (1 : ℝ) ≤ B := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne B))
  set L := Real.log (2 + R * B * a)
  set n := radius y.shiftByNegFirstMoment
  have n0 : 0 ≤ n := valueNonneg _
  have x1 : 1 ≤ (R : ℝ) * B * a := by nlinarith [one_le_mul_of_one_le_of_one_le hR B1Impl]
  have hL : 1 / 2 ≤ L := by
    have := Real.log_le_log two_pos (show (2 : ℝ) ≤ 2 + R * B * a by linarith)
    linarith [Real.log_two_gt_d9]
  set N := ⌈2 * (B : ℝ) * a ^ 2⌉₊
  have N2 : 2 * (B : ℝ) * a ^ 2 ≤ N := Nat.le_ceil _
  have onePoint_2 : (N : ℝ) ≤ 3 * B * a ^ 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * (B : ℝ) * a ^ 2 by positivity)
    nlinarith
  have inlInr_2 : (0 : ℝ) < N := by nlinarith
  have hN : 0 < N := Nat.cast_pos.1 inlInr_2
  have differentiableOnEqExp : Real.log (2 * R * N) ≤ 4 * L := by
    have key : 2 * R * N ≤ (2 + R * B * a) ^ 4 := by
      calc 2 * R * N ≤ 2 * R * (3 * B * a ^ 2) := by gcongr
        _ ≤ 6 * (R * B * a) ^ 2 := by nlinarith [one_le_mul_of_one_le_of_one_le hR B1Impl]
        _ ≤ (2 + R * B * a) ^ 4 := by nlinarith [sq_nonneg (R * B * a), sq_nonneg (R * B * a - 2)]
    calc _ ≤ Real.log ((2 + R * B * a) ^ 4) := Real.log_le_log (by positivity) key
      _ = 4 * L := by
        rw [Real.log_pow]
        norm_num
        rfl
  set ϱ := n + 1 / a with hLamBound_3
  have hMulEqFieldSimp_5 : a * ϱ = a * n + 1 := by
    rw [hLamBound_3]
    field_simp
  have hSizeLe : 0 < ϱ := by positivity
  set Λ := 2 * β * a / ϱ with hΛ
  have hValueNonneg_39 : 0 < Λ := by positivity
  have hMulEqBy_6 : Λ ≤ N := by
    have : Λ ≤ 2 * β * a * a := by
      have : 1 ≤ a * ϱ := by
        rw [hMulEqFieldSimp_5]
        nlinarith
      rw [hΛ, div_le_iff₀ hSizeLe]
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * β * a)]
    nlinarith [mul_le_mul_of_nonneg_right hBBound_13 (sq_nonneg a)]
  set ε := (2 * C₀ + 3) * R * L
  have hLNonneg : 0 < L := by linarith
  have ε0 : 0 < ε := by positivity
  have e : ((R * N : ℕ) : ℝ) * (1 / N) = R := by
    push_cast
    field_simp
  obtain ⟨t, ht, hD⟩ := CastRingHomSeparableCondition.ptsLeEval (r := R *
      N) d ν c hI fixed hs hC₀ (by positivity : (0 : ℝ) < 1 / N)
    hValueNonneg_39 ε0 (by rw [e, div_le_iff₀ inlInr_2]; nlinarith)
    (by
      rw [e, show 2 * (R : ℝ) / (1 / N) = 2 * R * N by field_simp]
      have := mul_le_mul_of_nonneg_left differentiableOnEqExp (mul_nonneg C0 (by linarith : (0 : ℝ) ≤ R))
      have : Λ * (1 / N) ≤ 1 := by
        rw [mul_one_div, div_le_one inlInr_2]
        exact hMulEqBy_6
      nlinarith)
    (by rw [e]; exact ⟨xEqZero, inlInrCastPos_2 hN hy⟩)
  have hc := powBoundInProof_484 hβ hB (by linarith) hSizeLe ε0.le hΛ ht
  have : Λ / 2 * n ^ 2 ≤ Λ / 2 * ϱ ^ 2 := by
    gcongr
    have := one_div_pos.2 (by linarith : 0 < a)
    linarith
  have : β * (a * ϱ) = β * a * n + β := by
    rw [hMulEqFieldSimp_5]
    ring
  have hMulEqBy_164 : 1 ≤ 2 * R * L := by
    have := mul_le_mul hR hL (by norm_num) (by linarith)
    linarith
  have : β ≤ β ^ 2 * (2 * R * L) :=
    (le_self_pow₀ hβ two_ne_zero).trans (le_mul_of_one_le_right (sq_nonneg β) hMulEqBy_164)
  linarith

private theorem bound {I : Fin B → Finset MixedAlphabetIndex} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ adjoinLeSubmodule (coordinatePartition (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (hs : ∀ i,
        CastRingHomSeparableCondition.size ν c i ≤ a)
    {C₀ C : ℝ} (hC₀ : d.LogPrimesLogCondition C₀) (C0 : 0 ≤ C₀) (hC : 18 * C₀ + 33 ≤ C) {R : ℕ} (xEqZero : A.IsFiniteStepGenerated y)
    (hy : StepLogCondition y 1 R) : -d.suppLog ν y ≤
      5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * radius y.shiftByNegFirstMoment + C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R *
          B * a) := by
  have constantZeroImpl : 0 < B := Nat.pos_of_ne_zero fun h => by
    subst h
    exact (c ⟨2, Nat.prime_two⟩).elim0
  have : NeZero B := ⟨constantZeroImpl.ne'⟩
  have B1Impl : (1 : ℝ) ≤ B := Nat.one_le_cast.2 constantZeroImpl
  have a0 : 0 ≤ a := (CastRingHomSeparableCondition.sizeNonneg ν c ⟨0, constantZeroImpl⟩).trans (hs _)
  have e2 : (B : ℝ) ^ (3 / 2 : ℝ) = ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have e4 : ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (B : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hAevalEqDFunLike : 1 ≤ (B : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow B1Impl (by norm_num)
  have hBBound_13 : (B : ℝ) ^ (3 / 4 : ℝ) ≤ B := Real.rpow_le_self_of_one_le B1Impl (by norm_num)
  have hPowEqBy_3 : (B : ℝ) ≤ ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [← e2]
    exact Real.self_le_rpow_of_one_le B1Impl (by norm_num)
  rw [e2]
  generalize (B : ℝ) ^ (3 / 4 : ℝ) = β at e4 hAevalEqDFunLike hBBound_13 hPowEqBy_3 ⊢
  have n0 : 0 ≤ radius y.shiftByNegFirstMoment := valueNonneg _
  have L : 1 / 2 ≤ Real.log (2 + R * B * a) := by
    have : 0 ≤ (R : ℝ) * B * a := by positivity
    linarith [Real.log_le_log two_pos (show (2 : ℝ) ≤ 2 + R * B * a by linarith),
        Real.log_two_gt_d9]
  have intermediateFieldFrame : (0 : ℝ) ≤ R := R.cast_nonneg
  have P0 : 0 ≤ β ^ 2 * R * Real.log (2 + R * B * a) := by positivity
  by_cases small : a ≤ 1 ∨ R = 0
  ·
    have hp := CastRingHomSeparableCondition.suppLogLeMul d ν c hs .univ xEqZero
    rw [CastRingHomSeparableCondition.univEqFinrankIdentity] at hp
    have nR : radius y.shiftByNegFirstMoment ≤ R := CastRingHomSeparableCondition.rBound_7 (CastRingHomSeparableCondition.matrixIdentity_7 A) R.cast_nonneg hy
    have analyticAtGtPolynomial : a * radius y.shiftByNegFirstMoment ≤ R := by
      rcases small with h | h
      · nlinarith
      · subst h
        push_cast at nR ⊢
        nlinarith
    have := mul_le_mul hPowEqBy_3 analyticAtGtPolynomial (by positivity) (by positivity)
    have := mul_le_mul_of_nonneg_left (show 1 ≤ C * Real.log (2 + R * B * a) by nlinarith) (show 0 ≤
        β ^ 2 * R by positivity)
    have : 0 ≤ β * a * radius y.shiftByNegFirstMoment := by positivity
    nlinarith
  · push Not at small
    have := logBound_112 d ν c hI fixed hs hC₀ C0 hAevalEqDFunLike e4 hBBound_13 small.1 (Nat.one_le_cast.2
        (Nat.pos_of_ne_zero small.2)) xEqZero hy
    have := mul_le_mul_of_nonneg_right hC P0
    have : 0 ≤ β * a * radius y.shiftByNegFirstMoment := by positivity
    nlinarith

end Helpers

theorem atTopInProof_11 : ∀ᶠ C in atTop, d.SubgroupEquivPrimesCondition C := by
  obtain ⟨C₀, hC₀, C0⟩ := (d.measureInProof_4.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (18 * C₀ + 33)] with C hC B I g ν c a hI fixed hs y R xEqZero hy
  rw [← CastRingHomSeparableCondition.suppLogIdentity d ν g⁻¹ xEqZero, ← CastRingHomSeparableCondition.isometryDistEqEq_3 g⁻¹ y]
  refine bound d (CastRingHomSeparableCondition.move ν g⁻¹) c hI (fun ℓ hℓ h hh => ?_)
    (fun i => (CastRingHomSeparableCondition.sizeIdentity_4 ν c g⁻¹ i).trans_le (hs i)) hC₀ C0 hC (xEqZero.valuationStrictBound g⁻¹)
    (CastRingHomSeparableCondition.actApp_2 g⁻¹ (supportMonomialIff.2 hy))
  change h • g⁻¹ • ν.n ℓ = g⁻¹ • ν.n ℓ
  conv_rhs => rw [← fixed ℓ hℓ h hh]
  rw [smul_smul, smul_smul]
  congr 1
  group

end ArakelovDegree
end ArithmeticProofFramework
