import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial

theorem sumBound_57 {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    Ultralimits.eNNRealLeMetric n κ a ≤ n * κ * ∑ j, (a j : ℝ) := by
  unfold Ultralimits.eNNRealLeMetric
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have ha : (0 : ℝ) ≤ a j := (a j).2
  nlinarith [mul_nonneg (mul_nonneg ha hκ) (sub_nonneg.2 hj)]

theorem ordNonneg {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) : 0 ≤ Ultralimits.eNNRealLeMetric n κ a :=
  Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (a j).2 (by positivity)) hκ

theorem RealDepData.affineHeightNonneg_5 {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (K : RealDepData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) {B : ℝ} (hz : ∀ α, 0 ≤ z α ∧ z α ≤ B) :
    0 ≤ K.affineHeightImpl z a ∧ K.affineHeightImpl z a ≤ B * (n * K.S.κ) * ∑ x, (a x : ℝ) := by
  have hκ := K.S.hValueNonneg_3
  unfold RealDepData.affineHeightImpl
  refine ⟨Finset.sum_nonneg fun α _ => mul_nonneg (ordNonneg hκ _) (hz α).1, ?_⟩
  calc ∑ α, Ultralimits.eNNRealLeMetric n K.S.κ (fun j => a (α, j)) * z α
      ≤ ∑ α, (n * K.S.κ * ∑ j, (a (α, j) : ℝ)) * B :=
        Finset.sum_le_sum fun α _ => mul_le_mul (sumBound_57 hκ _) (hz α).2 (hz α).1
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hκ) (Finset.sum_nonneg fun j _ => (a (α, j)).2))
    _ = B * (n * K.S.κ) * ∑ α, ∑ j, (a (α, j) : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => by ring
    _ = B * (n * K.S.κ) * ∑ x, (a x : ℝ) := by rw [Fintype.sum_prod_type]

theorem varArithmeticRep : SubmoduleConditionArithmetic := by
  intro varArithmetic logHeightInProof_8 wittVector_115 A d n S b C J t Q hpre
  have hN : (insertRangeSubmodule S b J t Q).LamLowDepData := wittVector_115 S b C J t Q hpre
  obtain ⟨hCasesm_2, -, hlt, htbImpl, -⟩ := logHeightInProof_8 S b C J t Q hpre
  obtain ⟨_, _, _, _, _, _, _, _, _, _, primesCondition_5, _⟩ := varArithmetic.rep
  obtain ⟨_, intermediateFieldInProof_132⟩ := varArithmetic.arithmeticArithmeticFilter
  intro σ _ _ Z z a hz hcard hsum
  have hQ : (1 : ℝ) ≤ Q := hN.leTransOnePosLe_2
  have hQPos : (0 : ℝ) < Q := hN.starPos
  have hPowIdentity_950 : ∀ i : ℕ, (0 : ℝ) < (Q : ℝ) ^ i := hN.powStrictBound_2
  have honeImpl : ∀ i : ℕ, (1 : ℝ) ≤ (Q : ℝ) ^ i := hN.oneLeLam
  have hpleImpl : ∀ {i j : ℕ}, i ≤ j → (Q : ℝ) ^ i ≤ (Q : ℝ) ^ j := hN.relLe
  have hPowIdentity_459 : ∀ {i j : ℕ}, i < j → 100 * (Q : ℝ) ^ i ≤ (Q : ℝ) ^ j := hN.powLeF
  have hBall_7 : ∀ {x : ℝ}, 0 ≤ x → ∀ {i j : ℕ}, i < j → 100 * (x / (Q : ℝ) ^ j) ≤ x / (Q : ℝ) ^ i :=
    fun hx _ _ hij => hN.powBoundInProof_20 hx hij
  have hPowIdentity_728 : ∀ (x : ℝ) {a i j : ℕ}, j = i + a → (Q : ℝ) ^ a * (x / (Q : ℝ) ^ j) = x / (Q : ℝ) ^ i :=
    fun x _ _ _ e => hN.powIdentity_15 x e
  have ht : (Q : ℝ) ^ 200 ≤ t := hpre.hLe_6
  have ht1Impl : (1 : ℝ) ≤ t := by linarith
  have htposImpl : (0 : ℝ) < t := by linarith
  have hJ1 : (1 : ℝ) ≤ J := hN.oneBound_6
  have hIdealEqBy : (0 : ℝ) < J := by linarith
  have hL0Impl : (0 : ℝ) ≤ (S.lam : ℝ) := S.lam.2
  set L : ℝ := (S.lam : ℝ) with hLdef
  set s : ℝ := ∑ x, (a x : ℝ) with hsdef
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun x _ => (a x).2
  have hSMemQ : s ≤ (Q : ℝ) ^ 28 := hsum
  have elimInProof_170 : ∀ i ≤ 200, (Q : ℝ) ^ i ≤ t := fun i hi => (hpleImpl hi).trans ht
  have hUnivEqHcard : (Fintype.card σ : ℝ) ≤ (Q : ℝ) ^ 15 := by exact_mod_cast hcard
  have hcnImpl : (Fintype.card σ : ℝ) * n ≤ t ^ 7 := by
    calc (Fintype.card σ : ℝ) * n ≤ (Q : ℝ) ^ 15 * Q :=
          mul_le_mul hUnivEqHcard hN.addBoundPowPosLe (Nat.cast_nonneg n) (hPowIdentity_950 15).le
      _ = (Q : ℝ) ^ 16 := by ring
      _ ≤ t := elimInProof_170 16 (by norm_num)
      _ ≤ t ^ 7 := le_self_pow₀ ht1Impl (by norm_num)
  have hst : s ≤ t ^ 3 := hSMemQ.trans ((elimInProof_170 28 (by norm_num)).trans (le_self_pow₀ ht1Impl (by norm_num)))
  obtain ⟨y, onePointData, cInProof_3, -, hD, hunitInProof_4⟩ :=
    intermediateFieldInProof_132 S b C J t Z z 0 a hpre.num hpre.factorialBound hz (Real.rpow_nonneg hIdealEqBy.le _) hcnImpl hst
  have hErrBound : L * (4 * s / t ^ 3 + (1 + s) / t ^ 4) ≤ L / (Q : ℝ) ^ 60 := by
    have h1 : 4 * s / t ^ 3 ≤ 4 * (Q : ℝ) ^ 28 / t :=
      div_le_div₀ (by positivity) (by linarith) htposImpl (le_self_pow₀ ht1Impl (by norm_num))
    have h2 : (1 + s) / t ^ 4 ≤ 2 * (Q : ℝ) ^ 28 / t :=
      div_le_div₀ (by positivity) (by linarith [honeImpl 28]) htposImpl (le_self_pow₀ ht1Impl (by norm_num))
    have h3 : 6 * (Q : ℝ) ^ 28 / t ≤ 6 * (Q : ℝ) ^ 28 / (Q : ℝ) ^ 200 :=
      div_le_div_of_nonneg_left (by positivity) (hPowIdentity_950 200) ht
    have h4 : 6 * (Q : ℝ) ^ 28 / (Q : ℝ) ^ 200 ≤ 1 / (Q : ℝ) ^ 60 := by
      rw [div_le_div_iff₀ (hPowIdentity_950 200) (hPowIdentity_950 60)]
      calc 6 * (Q : ℝ) ^ 28 * (Q : ℝ) ^ 60 = 6 * (Q : ℝ) ^ 88 := by ring
        _ ≤ 100 * (Q : ℝ) ^ 88 := by linarith [hPowIdentity_950 88]
        _ ≤ (Q : ℝ) ^ 200 := hPowIdentity_459 (by norm_num)
        _ = 1 * (Q : ℝ) ^ 200 := (one_mul _).symm
    calc L * (4 * s / t ^ 3 + (1 + s) / t ^ 4) ≤ L * (1 / (Q : ℝ) ^ 60) := by
          refine mul_le_mul_of_nonneg_left ?_ hL0Impl
          have : 4 * (Q : ℝ) ^ 28 / t + 2 * (Q : ℝ) ^ 28 / t = 6 * (Q : ℝ) ^ 28 / t := by ring
          linarith
      _ = L / (Q : ℝ) ^ 60 := by ring
  have hPowEqBy_220 : (100 : ℝ) * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) := by
    have h1 : (4000 : ℝ) ≤ J ^ (1 / 10 : ℝ) :=
      hCasesm_2.trans ((le_self_pow₀ ht1Impl (by omega : b + 30 ≠ 0)).trans htbImpl)
    have h2 : J ^ (1 / 10 : ℝ) ≤ J ^ (1 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    have h3 : J ^ (-1 / 3 : ℝ) = J ^ (1 / 6 : ℝ) * J ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_add hIdealEqBy]; norm_num
    rw [h3]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hIdealEqBy.le _)
  have hBBound_8 : ∀ α, 0 ≤ z α ∧ z α ≤ 2 * J := fun α =>
    ⟨S.hZNonneg _ (hz α).1, (hpre.num.sizes _ (hz α).1).2⟩
  obtain ⟨hg0, hg⟩ := (insertRangeSubmodule S b J t Q).affineHeightNonneg_5 z a hBBound_8
  set X : ℝ := L ^ 2 * J with hAlgebraMapEqEval
  have hClosedBallMembership : 0 ≤ X := by positivity
  have hSubmoduleSubfieldIdentity_2 : (insertRangeSubmodule S b J t Q).affineHeightImpl z a ≤ (Q : ℝ) ^ 29 * X := by
    have hnk : n * S.κ ≤ 2 / 5 * Q * L ^ 2 := hN.mulLeLam
    calc (insertRangeSubmodule S b J t Q).affineHeightImpl z a ≤ 2 * J * (n * S.κ) * s := hg
      _ ≤ 2 * J * (2 / 5 * Q * L ^ 2) * (Q : ℝ) ^ 28 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnk (by positivity)) hSMemQ hs0 (by positivity)
      _ = 4 / 5 * ((Q : ℝ) ^ 29 * X) := by rw [hAlgebraMapEqEval]; ring
      _ ≤ (Q : ℝ) ^ 29 * X := by linarith [mul_nonneg (hPowIdentity_950 29).le hClosedBallMembership]
  have hNNRealEqBy : (Q : ℝ) ^ 100 ≤ √t := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact ht)
  have hAffineHeightEqBy : d.D y ≤ (insertRangeSubmodule S b J t Q).affineHeightImpl z a + X / (Q : ℝ) ^ 60 := by
    have e1 : 3 / √t * (insertRangeSubmodule S b J t Q).affineHeightImpl z a ≤ 3 * (X / (Q : ℝ) ^ 71) := by
      calc 3 / √t * (insertRangeSubmodule S b J t Q).affineHeightImpl z a ≤ 3 / (Q : ℝ) ^ 100 * ((Q : ℝ) ^ 29 * X) :=
            mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (hPowIdentity_950 100) hNNRealEqBy) hSubmoduleSubfieldIdentity_2 hg0 (by positivity)
        _ = 3 * ((Q : ℝ) ^ 29 * (X / (Q : ℝ) ^ 100)) := by ring
        _ = 3 * (X / (Q : ℝ) ^ 71) := by rw [hPowIdentity_728 X (by norm_num : 100 = 71 + 29)]
    have e2 : L ^ 2 * J / t ^ 13 ≤ X / (Q : ℝ) ^ 71 :=
      div_le_div_of_nonneg_left hClosedBallMembership (hPowIdentity_950 71) ((elimInProof_170 71 (by norm_num)).trans (le_self_pow₀ ht1Impl (by norm_num)))
    have e3Impl : 100 * (X / (Q : ℝ) ^ 71) ≤ X / (Q : ℝ) ^ 60 := hBall_7 hClosedBallMembership (by norm_num)
    have e4 : 0 ≤ X / (Q : ℝ) ^ 71 := div_nonneg hClosedBallMembership (hPowIdentity_950 71).le
    have hD' : d.D y ≤ (1 + 3 / √t) * (insertRangeSubmodule S b J t Q).affineHeightImpl z a + L ^ 2 * J / t ^ 13 := hD
    nlinarith
  have hD1 : d.D y ≤ J ^ (5 / 4 : ℝ) := by
    have hBlockTriangularEqBy : L * t ^ 29 ≤ J ^ (1 / 10 : ℝ) := hlt
    have hPowEqOneLePow_104 : 1 ≤ t ^ 29 := one_le_pow₀ ht1Impl
    have fieldRangeInProof_3 : L ≤ J ^ (1 / 10 : ℝ) := le_trans (le_mul_of_one_le_right hL0Impl hPowEqOneLePow_104) hBlockTriangularEqBy
    have hMulLeQ_2 : 2 * (Q : ℝ) ^ 29 ≤ t ^ 29 := by
      calc 2 * (Q : ℝ) ^ 29 ≤ 100 * (Q : ℝ) ^ 29 := by linarith [hPowIdentity_950 29]
        _ ≤ (Q : ℝ) ^ 30 := hPowIdentity_459 (by norm_num)
        _ ≤ t := elimInProof_170 30 (by norm_num)
        _ ≤ t ^ 29 := le_self_pow₀ ht1Impl (by norm_num)
    have finsuppSingle_53 : X / (Q : ℝ) ^ 60 ≤ (Q : ℝ) ^ 29 * X := by
      calc X / (Q : ℝ) ^ 60 ≤ X := div_le_self hClosedBallMembership (honeImpl 60)
        _ ≤ (Q : ℝ) ^ 29 * X := le_mul_of_one_le_left hClosedBallMembership (honeImpl 29)
    calc d.D y ≤ (insertRangeSubmodule S b J t Q).affineHeightImpl z a + X / (Q : ℝ) ^ 60 := hAffineHeightEqBy
      _ ≤ 2 * (Q : ℝ) ^ 29 * X := by linarith
      _ = (2 * (Q : ℝ) ^ 29 * L) * L * J := by rw [hAlgebraMapEqEval]; ring
      _ ≤ (L * t ^ 29) * L * J := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hL0Impl) hIdealEqBy.le
          nlinarith
      _ ≤ J ^ (1 / 10 : ℝ) * J ^ (1 / 10 : ℝ) * J :=
          mul_le_mul_of_nonneg_right (mul_le_mul hBlockTriangularEqBy fieldRangeInProof_3 hL0Impl (Real.rpow_nonneg hIdealEqBy.le _)) hIdealEqBy.le
      _ = J ^ (6 / 5 : ℝ) := by
          rw [← Real.rpow_add hIdealEqBy, ← Real.rpow_add_one hIdealEqBy.ne']
          norm_num
      _ ≤ J ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have hD2Impl : d.D y ≤ J ^ 2 := by
    calc d.D y ≤ J ^ (5 / 4 : ℝ) := hD1
      _ ≤ J ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      _ = J ^ 2 := Real.rpow_two J
  have hρ : ⌊t ^ (b + 16)⌋₊ ≤ 1 * ⌊J ^ (1 / 10 : ℝ)⌋₊ := by
    rw [one_mul]
    exact Nat.floor_le_floor ((pow_le_pow_right₀ ht1Impl (by omega)).trans htbImpl)
  refine ⟨y, ⟨cInProof_3, hD1⟩, ⟨⟨onePointData, cInProof_3.mono hρ, ?_⟩, ?_⟩, ?_⟩
  · show d.D y ≤ ((1 : ℕ) : ℝ) * J ^ 2
    rw [Nat.cast_one, one_mul]
    exact hD2Impl
  · have hErrLePow : L * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + s) / t ^ 4) ≤ L / (Q : ℝ) ^ 60 := by
      rw [← Finset.sum_div, ← mul_div_assoc]
      exact hErrBound
    refine primesCondition_5 S Z (fun P E => S.ζ P E a) y _ _ _ _ _ _ hunitInProof_4 hErrLePow ?_ ?_
    · show ((100 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ)
      exact_mod_cast hPowEqBy_220
    · show J ^ 5 ≤ ((1 : ℕ) : ℝ) * J ^ 6
      rw [Nat.cast_one, one_mul]
      exact pow_le_pow_right₀ hJ1 (by norm_num)
  · show d.D y ≤ (insertRangeSubmodule S b J t Q).affineHeightImpl z a + L / (Q : ℝ) ^ 60 * L * J
    have : L / (Q : ℝ) ^ 60 * L * J = X / (Q : ℝ) ^ 60 := by rw [hAlgebraMapEqEval]; ring
    rw [this]
    exact hAffineHeightEqBy

end Arithmetic.E.RuleSystemTransfer
