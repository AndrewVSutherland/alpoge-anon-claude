import Mathlib
import P.EllipticTranscendence.AuxiliaryFunctionBounds.DegreeOfLattice
import P.EllipticTranscendence.AuxiliaryFunctionBounds.MatrixZMod
import P.EllipticTranscendence.AuxiliaryFunctionBounds.MvPolynomial
import P.EllipticTranscendence.AuxiliaryFunctionBounds.SinhIoo
import P.EllipticTranscendence.AuxiliaryFunctionBounds.RangeExp

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace IsogenyEstimates.TranscendenceMethod.MaxSynthPendingDepthAbsImLeNormTheory

open IsogenyEstimates.TranscendenceMethod

theorem xLeExp_9 (ℓ : ℕ) (hℓ : 46000 ≤ ℓ) (x : ℝ) (hx : x ≤ 6 * 10 ^ 5 * (ℓ : ℝ) ^ 23) :
    x ≤ Real.exp (A.matrixZMod ℓ) := by
  have hL : (46000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have h0 : (0 : ℝ) ≤ (ℓ : ℝ) := by linarith
  have h := Real.pow_div_factorial_le_exp (A.matrixZMod ℓ) (by unfold A.matrixZMod; positivity) 20
  have hf : ((Nat.factorial 20 : ℕ) : ℝ) = 2432902008176640000 := by
    norm_num [Nat.factorial]
  rw [hf, A.matrixZMod] at h
  have depInProof_132 : (46000 : ℝ) ^ 17 ≤ (ℓ : ℝ) ^ 17 := pow_le_pow_left₀ (by norm_num) hL 17
  have h23 : 0 ≤ (ℓ : ℝ) ^ 23 := by positivity
  have e : ((ℓ : ℝ) ^ 2) ^ 20 = (ℓ : ℝ) ^ 23 * (ℓ : ℝ) ^ 17 := by ring
  rw [e] at h
  have : 6 * 10 ^ 5 * (ℓ : ℝ) ^ 23 ≤ (ℓ : ℝ) ^ 23 * (ℓ : ℝ) ^ 17 / 2432902008176640000 := by
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left depInProof_132 h23
    nlinarith
  unfold A.matrixZMod
  linarith

theorem factorialLeExp_3 (ℓ n1 : ℕ) (hℓ : 46000 ≤ ℓ) (hlo : 2 * A.matrixZMod ℓ * periodPair_4 ℓ / A.charpolyCarrier ℓ ≤ n1)
    (hhi : (n1 : ℝ) ≤ 3 * A.matrixZMod ℓ * periodPair_4 ℓ / A.charpolyCarrier ℓ) :
    5 * ((2 * periodPair_4 ℓ : ℕ) : ℝ) * (24 * n1 * A.inlEqOne ℓ + 12 * (A.M1Impl ℓ + n1 * A.inlEqOne ℓ *
      Real.exp (Real.pi * n1 * A.charpolyCarrier ℓ)) / Real.sinh (Real.pi * n1 * A.charpolyCarrier ℓ)) +
      4 * A.M1Impl ℓ * A.rangeInclusion ℓ ^ (2 * periodPair_4 ℓ) ≤ Real.exp (-(14 / 10 * A.matrixZMod ℓ * periodPair_4 ℓ)) := by
  have hLogEqLeTrans : 1 ≤ ℓ := by omega
  have hL : (46000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  rw [matrixZModEqPow_4 ℓ hLogEqLeTrans] at hhi
  have hY : 0 < A.charpolyCarrier ℓ := by unfold A.charpolyCarrier; positivity
  set q := A.matrixZMod ℓ * periodPair_4 ℓ with hq
  have hqe : q = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 30 := matrixZModEqPow_3 ℓ
  have hq0Impl : 0 ≤ q := by rw [hqe]; positivity
  have hMulEqBy_182 : 2 * q ≤ n1 * A.charpolyCarrier ℓ := by
    have := (div_le_iff₀ hY).mp hlo
    rw [hq]; linarith
  set x := Real.pi * n1 * A.charpolyCarrier ℓ with hx
  have hx2 : 2 * Real.pi * q ≤ x := by
    rw [hx, mul_assoc]
    nlinarith [Real.pi_pos]
  have hq1Impl : 1 ≤ q := by
    rw [hqe]
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 30 := one_le_pow₀ (by linarith)
    nlinarith
  have hx1 : 1 ≤ x := by nlinarith [Real.pi_gt_three]
  have hex : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hS : Real.exp x / 4 ≤ Real.sinh x := by
    rw [Real.sinh_eq]
    have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hS0 : 0 < Real.sinh x := by linarith [Real.exp_pos x]
  have hn0Impl : (0 : ℝ) ≤ n1 := Nat.cast_nonneg n1
  have hε : A.inlEqOne ℓ = Real.exp (-(3 * q)) := by rw [A.inlEqOne, hq]; ring_nf
  have hMatrixDistinct : A.M1Impl ℓ * Real.exp (-x) ≤ Real.exp (-(3 * q)) := by
    rw [A.M1Impl, ← Real.exp_add, Real.exp_le_exp, ← hq]
    nlinarith [Real.pi_gt_three]
  have hE1 : 24 * n1 * A.inlEqOne ℓ + 12 * (A.M1Impl ℓ + n1 * A.inlEqOne ℓ * Real.exp x) / Real.sinh x ≤
      (72 * n1 + 48) * Real.exp (-(3 * q)) := by
    have hinv : 1 / Real.sinh x ≤ 4 * Real.exp (-x) := by
      rw [div_le_iff₀ hS0, Real.exp_neg]
      have : Real.exp x * (Real.exp x)⁻¹ = 1 := mul_inv_cancel₀ (Real.exp_pos x).ne'
      nlinarith [Real.exp_pos x, inv_pos.mpr (Real.exp_pos x)]
    have hnum : 0 ≤ 12 * (A.M1Impl ℓ + n1 * A.inlEqOne ℓ * Real.exp x) := by
      have : 0 < A.M1Impl ℓ := Real.exp_pos _
      have : 0 < A.inlEqOne ℓ := Real.exp_pos _
      positivity
    have h1 : 12 * (A.M1Impl ℓ + n1 * A.inlEqOne ℓ * Real.exp x) / Real.sinh x ≤
        12 * (A.M1Impl ℓ + n1 * A.inlEqOne ℓ * Real.exp x) * (4 * Real.exp (-x)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv hnum
    have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have e : 12 * (A.M1Impl ℓ + n1 * A.inlEqOne ℓ * Real.exp x) * (4 * Real.exp (-x)) =
        48 * (A.M1Impl ℓ * Real.exp (-x)) + 48 * n1 * A.inlEqOne ℓ * (Real.exp x * Real.exp (-x)) := by ring
    rw [e, h2] at h1
    rw [hε] at h1 ⊢
    nlinarith [Real.exp_pos (-(3 * q))]
  have hMr : A.M1Impl ℓ * A.rangeInclusion ℓ ^ (2 * periodPair_4 ℓ) = Real.exp (-(15 / 10 * q)) := by
    rw [A.M1Impl, A.rangeInclusion, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [hq]
    push_cast
    ring
  set X := Real.exp (-(14 / 10 * A.matrixZMod ℓ * periodPair_4 ℓ)) with hX
  have hClosedBallMembership : 0 < X := Real.exp_pos _
  have e3Impl : Real.exp (-(3 * q)) = X * Real.exp (-(16 / 10 * q)) := by
    rw [hX, ← Real.exp_add]; congr 1; rw [hq]; ring
  have hExpIdentity_20 : Real.exp (-(15 / 10 * q)) = X * Real.exp (-(1 / 10 * q)) := by
    rw [hX, ← Real.exp_add]; congr 1; rw [hq]; ring
  have hT : ((periodPair_4 ℓ : ℕ) : ℝ) = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 28 := by
    simp only [periodPair_4, endInProof_3]; push_cast; ring
  have s1 : Real.exp (-(1 / 10 * q)) ≤ 1 / 8 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp (1 / 10 * q)
    rw [hqe] at this ⊢
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 30 := one_le_pow₀ (by linarith)
    norm_num
    nlinarith
  have s2 : 10 * ((periodPair_4 ℓ : ℕ) : ℝ) * (72 * n1 + 48) * Real.exp (-(16 / 10 * q)) ≤ 1 / 2 := by
    have hq2Impl := Real.quadratic_le_exp_of_nonneg hq0Impl
    have hExpEqExpLeExp_9 : Real.exp q ≤ Real.exp (16 / 10 * q) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have aevalEqEvalEval : 10 * ((periodPair_4 ℓ : ℕ) : ℝ) * (72 * n1 + 48) ≤ 1 / 2 * (q ^ 2 / 2) := by
      rw [hT, hqe]
      have h23 : (1 : ℝ) ≤ (ℓ : ℝ) ^ 23 := one_le_pow₀ (by linarith)
      have hn : 72 * (n1 : ℝ) + 48 ≤ 43200048 * (ℓ : ℝ) ^ 23 := by nlinarith
      have h9Impl : (46000 : ℝ) ^ 9 ≤ (ℓ : ℝ) ^ 9 := pow_le_pow_left₀ (by norm_num) hL 9
      have pointsInProof_14 : 0 ≤ (ℓ : ℝ) ^ 28 := by positivity
      have hPowBound_96 : 0 ≤ (ℓ : ℝ) ^ 51 := by positivity
      calc 10 * (2 * 10 ^ 5 * (ℓ : ℝ) ^ 28) * (72 * n1 + 48)
          ≤ 10 * (2 * 10 ^ 5 * (ℓ : ℝ) ^ 28) * (43200048 * (ℓ : ℝ) ^ 23) :=
            mul_le_mul_of_nonneg_left hn (by positivity)
        _ = 86400096 * 10 ^ 6 * (ℓ : ℝ) ^ 51 := by ring
        _ ≤ 10 ^ 10 * 46000 ^ 9 * (ℓ : ℝ) ^ 51 :=
            mul_le_mul_of_nonneg_right (by norm_num) hPowBound_96
        _ = 10 ^ 10 * ((ℓ : ℝ) ^ 51 * 46000 ^ 9) := by ring
        _ ≤ 10 ^ 10 * ((ℓ : ℝ) ^ 51 * (ℓ : ℝ) ^ 9) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h9Impl hPowBound_96) (by norm_num)
        _ = 1 / 2 * ((2 * 10 ^ 5 * (ℓ : ℝ) ^ 30) ^ 2 / 2) := by ring
    linarith
  have hTn : ((2 * periodPair_4 ℓ : ℕ) : ℝ) = 2 * ((periodPair_4 ℓ : ℕ) : ℝ) := by push_cast; ring
  rw [hTn, mul_assoc 4, hMr, hExpIdentity_20]
  have hLtOfLtOfLeIdentity : 0 ≤ ((periodPair_4 ℓ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlhs : 5 * (2 * ((periodPair_4 ℓ : ℕ) : ℝ)) *
      (24 * n1 * A.inlEqOne ℓ + 12 * (A.M1Impl ℓ + n1 * A.inlEqOne ℓ * Real.exp x) / Real.sinh x) ≤
      X * (10 * ((periodPair_4 ℓ : ℕ) : ℝ) * (72 * n1 + 48) * Real.exp (-(16 / 10 * q))) := by
    calc 5 * (2 * ((periodPair_4 ℓ : ℕ) : ℝ)) *
          (24 * n1 * A.inlEqOne ℓ + 12 * (A.M1Impl ℓ + n1 * A.inlEqOne ℓ * Real.exp x) / Real.sinh x)
        ≤ 5 * (2 * ((periodPair_4 ℓ : ℕ) : ℝ)) * ((72 * n1 + 48) * Real.exp (-(3 * q))) :=
          mul_le_mul_of_nonneg_left hE1 (by positivity)
      _ = X * (10 * ((periodPair_4 ℓ : ℕ) : ℝ) * (72 * n1 + 48) * Real.exp (-(16 / 10 * q))) := by
          rw [e3Impl]; ring
  have : X * (10 * ((periodPair_4 ℓ : ℕ) : ℝ) * (72 * n1 + 48) * Real.exp (-(16 / 10 * q))) +
      4 * (X * Real.exp (-(1 / 10 * q))) ≤ X := by
    have a := mul_le_mul_of_nonneg_left s2 hClosedBallMembership.le
    have b := mul_le_mul_of_nonneg_left s1 hClosedBallMembership.le
    linarith
  linarith

theorem hcoefUnfold_2 (h1s : A.OddDifferentiableOnCondition) (lamInProof_83 : A.DifferentiableOnMetricCondition_5) (h3f : A.NumberFieldOrderReductionCondition_5) : A.NumberFieldOrderReductionCondition_12 := by
  intro l Λ ℓ K1 _ _ ι l1 r H n1 hodd hlo hhi F hdegImpl hcoefImpl hg t s ht hs
  have hℓ := H.hLe_16
  have hLogEqLeTrans : 1 ≤ ℓ := by omega
  have hL : (46000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  obtain ⟨hdt, hds, hper, hbdImpl⟩ := h3f l Λ ℓ K1 ι l1 r H F hdegImpl hcoefImpl
  have hHahnSeriesIdentity : 1 ≤ A.charpolyCarrier ℓ := by
    unfold A.charpolyCarrier
    exact one_le_pow₀ (by linarith)
  have hScIdentity_5 := hlo
  rw [matrixZModEqPow_6 ℓ hLogEqLeTrans] at hScIdentity_5
  have hLtOfLtOfLeIdentity_2 := hhi
  rw [matrixZModEqPow_4 ℓ hLogEqLeTrans] at hLtOfLtOfLeIdentity_2
  have hn1 : (1 : ℝ) ≤ n1 := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 23 := one_le_pow₀ (by linarith)
    nlinarith
  have hByIdentity_4 : 1 / (n1 : ℝ) ≤ A.charpolyCarrier ℓ := by
    have : 1 / (n1 : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn1
    linarith
  have hRrNonneg : 0 < A.rangeInclusion ℓ := Real.exp_pos _
  have hrrImpl : A.rangeInclusion ℓ ≤ 1 / (n1 : ℝ) := by
    have h := xLeExp_9 ℓ hℓ n1 hLtOfLtOfLeIdentity_2
    rw [A.rangeInclusion, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) h
  have hrr1 : A.rangeInclusion ℓ ≤ 1 / 2 := by
    rw [A.rangeInclusion]
    have hr1 : 1 ≤ A.matrixZMod ℓ := by
      unfold A.matrixZMod
      exact one_le_pow₀ (by linarith)
    have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h3 : Real.exp (-A.matrixZMod ℓ) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h4 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num
      exact h2
    linarith
  have hε0 : 0 ≤ A.inlEqOne ℓ := (Real.exp_pos _).le
  have hx0 : 0 < Real.pi * n1 * A.charpolyCarrier ℓ := by
    have := Real.pi_pos
    positivity
  have hE1 : 0 ≤ 24 * n1 * A.inlEqOne ℓ + 12 * (A.M1Impl ℓ + n1 * A.inlEqOne ℓ *
      Real.exp (Real.pi * n1 * A.charpolyCarrier ℓ)) / Real.sinh (Real.pi * n1 * A.charpolyCarrier ℓ) := by
    have hS := Real.sinh_pos_iff.mpr hx0
    have hM : 0 < A.M1Impl ℓ := Real.exp_pos _
    apply add_nonneg (by positivity)
    apply div_nonneg _ hS.le
    positivity
  have step1Impl : ∀ k : ℕ, k < 2 * periodPair_4 ℓ → ∀ t' : ℂ, |t'.im| ≤ 1 / (n1 : ℝ) →
      ‖A.supportCoeff_13 Λ ℓ F t' ((A.rangeInclusion ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) /
        ((2 * periodPair_4 ℓ : ℕ) : ℂ)))‖ ≤
      24 * n1 * A.inlEqOne ℓ + 12 * (A.M1Impl ℓ + n1 * A.inlEqOne ℓ * Real.exp (Real.pi * n1 * A.charpolyCarrier ℓ)) /
        Real.sinh (Real.pi * n1 * A.charpolyCarrier ℓ) := by
    intro k hk t' ht'
    have hsk := rangeInclusionLeOne ℓ (2 * periodPair_4 ℓ) k
    exact h1s (fun t => A.supportCoeff_13 Λ ℓ F t ((A.rangeInclusion ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) *
      Complex.I * (k : ℂ) / ((2 * periodPair_4 ℓ : ℕ) : ℂ)))) (A.charpolyCarrier ℓ) (A.M1Impl ℓ) (A.inlEqOne ℓ) n1 hodd hByIdentity_4 hε0
      (hdt _ hsk) (fun t _ => hper t _) (fun t ht => hbdImpl t _ ht hsk)
      (fun j hj => hg j hj k hk) t' ht'
  have hAbsImLeNormIdentity_2 : |t.im| ≤ 1 / (n1 : ℝ) := (Complex.abs_im_le_norm t).trans (ht.trans hrrImpl)
  have htY : |t.im| ≤ A.charpolyCarrier ℓ := hAbsImLeNormIdentity_2.trans hByIdentity_4
  have hT0Impl : 0 < 2 * periodPair_4 ℓ := by unfold periodPair_4 endInProof_3; positivity
  have step2Impl := lamInProof_83 (fun s => A.supportCoeff_13 Λ ℓ F t s) (A.M1Impl ℓ) _ (A.rangeInclusion ℓ) (2 * periodPair_4 ℓ) hT0Impl hRrNonneg hrr1 hE1
    (hds t htY) (fun s hs => hbdImpl t s htY hs) (fun j hj => step1Impl j hj t hAbsImLeNormIdentity_2) s hs
  exact step2Impl.trans (factorialLeExp_3 ℓ n1 hℓ hlo hhi)

theorem hcoefUnfold (h3f : A.NumberFieldOrderReductionCondition_5) : A.NumberFieldOrderReductionCondition_12 :=
  hcoefUnfold_2 IsogenyEstimates.TranscendenceMethod.sinhInProof IsogenyEstimates.TranscendenceMethod.frontierInProof h3f

end IsogenyEstimates.TranscendenceMethod.MaxSynthPendingDepthAbsImLeNormTheory
