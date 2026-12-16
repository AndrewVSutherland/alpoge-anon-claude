module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

noncomputable section

namespace ArtinLSeries.ResidueInvariance.PowLeOfLeOneInvPosTheory

theorem expPos_17 {η subringInProof_16 : ℝ} (hValueNonneg_21 : 0 < η) (hη : η ≤ 1 / 50) (hSubringBound_2 : η⁻¹ ≤ subringInProof_16) :
    0 < 1 - Real.exp (-η) ∧ 1 ≤ 2 * subringInProof_16 * (1 - Real.exp (-η)) := by
  have he2Impl : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have hExpIdentity_2 : Real.exp (-η) * (1 + η) ≤ 1 := by
    have h1 : Real.exp (-η) * Real.exp η = 1 := by rw [← Real.exp_add]; simp
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp η) (Real.exp_pos (-η)).le
    linarith
  have hBijectiveKerEqSpanEq : (1 : ℝ) / 2 ≤ Real.exp (-η) := by linarith
  have h5 := mul_le_mul_of_nonneg_left hBijectiveKerEqSpanEq hValueNonneg_21.le
  have hCoeToNNRealIdentity_2 : η ≤ 2 * (1 - Real.exp (-η)) := by linarith
  have hSubringEqBy_17 : 1 ≤ subringInProof_16 * η := by
    have := mul_le_mul_of_nonneg_right hSubringBound_2 hValueNonneg_21.le
    rwa [inv_mul_cancel₀ hValueNonneg_21.ne'] at this
  have hSubringEqLeTrans_2 : 0 ≤ subringInProof_16 := le_trans (inv_pos.mpr hValueNonneg_21).le hSubringBound_2
  have h6Impl := mul_le_mul_of_nonneg_left hCoeToNNRealIdentity_2 hSubringEqLeTrans_2
  exact ⟨by linarith [mul_pos (Real.exp_pos (-η)) hValueNonneg_21], by linarith⟩

theorem xLeY_7 {x Z : ℝ} (hx : 0 ≤ x) (hZImpl : 1 ≤ Z) (h : x ^ 2 ≤ Z) : x ≤ Z := by
  nlinarith

theorem matrixNonneg_34 {β matrixInProof_19 subringInProof_16 k Or X U w : ℝ} (hβ : 0 < β) (isCoprimeAlgebraMap_2 : β ≤ matrixInProof_19) (insertOnePoint : 1 ≤ subringInProof_16) (hk : 0 ≤ k)
    (hU : 0 < U) (hPowEqU : w ^ 8 = U) (hClosedBallMembership : 0 ≤ X) (hXLeExp : X ≤ β * subringInProof_16 * U)
    (hOr : Or = k * matrixInProof_19 * X) :
    0 ≤ Or / (k * matrixInProof_19) ∧ Or / (k * matrixInProof_19) ≤ β * subringInProof_16 * U ∧
      0 ≤ β * Or / (k * matrixInProof_19 ^ 2) ∧ β * Or / (k * matrixInProof_19 ^ 2) ≤ β * subringInProof_16 * U ∧
      0 ≤ √(2 * Or / k) / matrixInProof_19 ∧ √(2 * Or / k) / matrixInProof_19 ≤ 2 * subringInProof_16 * w ^ 4 := by
  have hMatrixNonneg_3 : 0 < matrixInProof_19 := by linarith
  have hSubringEqLeTrans_2 : 0 < subringInProof_16 := by linarith
  rcases hk.eq_or_lt with h0 | hkp
  · subst h0
    simp only [zero_mul, div_zero, Real.sqrt_zero, zero_div]
    exact ⟨le_rfl, by positivity, le_rfl, by positivity, le_rfl, by positivity⟩
  · have hk0Impl : k ≠ 0 := hkp.ne'
    have hMatrixNeNe : matrixInProof_19 ≠ 0 := hMatrixNonneg_3.ne'
    have q1Impl : Or / (k * matrixInProof_19) = X := by rw [hOr]; field_simp
    have q2Impl : β * Or / (k * matrixInProof_19 ^ 2) = β * X / matrixInProof_19 := by rw [hOr]; field_simp
    have q3Impl : 2 * Or / k = 2 * matrixInProof_19 * X := by rw [hOr]; field_simp
    rw [q1Impl, q2Impl, q3Impl]
    refine ⟨hClosedBallMembership, hXLeExp, by positivity, ?_, by positivity, ?_⟩
    · rw [div_le_iff₀ hMatrixNonneg_3]
      have h1 := mul_le_mul_of_nonneg_left isCoprimeAlgebraMap_2 hClosedBallMembership
      have h2 := mul_le_mul_of_nonneg_right hXLeExp hMatrixNonneg_3.le
      linarith
    · rw [div_le_iff₀ hMatrixNonneg_3, Real.sqrt_le_left (by positivity)]
      have e : (2 * subringInProof_16 * w ^ 4 * matrixInProof_19) ^ 2 = 4 * subringInProof_16 ^ 2 * matrixInProof_19 ^ 2 * U := by rw [← hPowEqU]; ring
      rw [e]
      have h1 : β * subringInProof_16 * U ≤ matrixInProof_19 * subringInProof_16 * U :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right isCoprimeAlgebraMap_2 hSubringEqLeTrans_2.le) hU.le
      have h2 : subringInProof_16 ≤ subringInProof_16 ^ 2 := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ matrixInProof_19 ^ 2 * U)
      have h4 := mul_le_mul_of_nonneg_left (hXLeExp.trans h1) (by positivity : (0 : ℝ) ≤ 2 * matrixInProof_19)
      have h5 : 0 ≤ matrixInProof_19 ^ 2 * U * subringInProof_16 ^ 2 := by positivity
      linarith

theorem powLeSubring_3 {β subringInProof_16 s realInProof_3 w t PbImpl matrixSubring_40 lo ny hLamEqLamSubmodule hNormIdentity_5 ε hMap_4 hMap_6 hMap_26 : ℝ}
    (hβ : 0 < β) (insertOnePoint : 1 ≤ subringInProof_16) (hs0 : 0 < s) (hθ₀ : 0 ≤ realInProof_3) (extInProof : realInProof_3 + s < 1)
    (hw0 : 0 ≤ w) (huw : realInProof_3 + s ≤ w ^ 4) (hOneBound_37 : w ^ 4 ≤ w ^ 2) (hw2Impl : w ^ 2 ≤ w)
    (hε0 : 0 < ε) (hSubringBound_5 : β ≤ 2 * subringInProof_16 * ε) (ht0Impl : 0 ≤ t) (ht : t ≤ β * subringInProof_16)
    (hPb : PbImpl ≤ subringInProof_16 ^ 3) (hSubringBound_3 : matrixSubring_40 ≤ subringInProof_16 ^ 3)
    (hlo : matrixSubring_40 * lo ≤ β * subringInProof_16) (hNyNonneg : 0 ≤ ny) (hny : ny ≤ subringInProof_16) (hValueNonneg_88 : 0 ≤ hLamEqLamSubmodule) (hAddBound_16 : hLamEqLamSubmodule ≤ subringInProof_16)
    (hSubringBound_4 : hNormIdentity_5 ≤ 2 * subringInProof_16) (hValueNonneg_131 : 0 ≤ hMap_4) (hSubringBound_7 : hMap_4 ≤ β * subringInProof_16 * (realInProof_3 + s))
    (hSubringBound_6 : hMap_6 ≤ β * subringInProof_16 * (realInProof_3 + s)) (hValueNonneg_151 : 0 ≤ hMap_26) (hSubringBound_8 : hMap_26 ≤ 2 * subringInProof_16 * w ^ 4) :
    t * realInProof_3 + PbImpl * (20 * β * s ^ 20) + 4 * s ^ 9 * (t * hLamEqLamSubmodule + ε * ny) +
        hNormIdentity_5 * √(ε ^ 2 * ((ny + 1) * s ^ 8) +
          2 * ε * (matrixSubring_40 * (lo * realInProof_3 + 20 * β * s ^ 20 + hMap_4) + β * (ny + 1) * s ^ 8 + hMap_6 +
            t * hLamEqLamSubmodule * (4 * s ^ 9 + hMap_26))) ≤
      ε * (100 * subringInProof_16 ^ 6 * w) := by
  have hSubringEqLeTrans_2 : 0 < subringInProof_16 := by linarith
  have hs1 : s ≤ 1 := by linarith
  have hsuImpl : s ≤ realInProof_3 + s := by linarith
  have hRealIdentity_11 : realInProof_3 ≤ realInProof_3 + s := by linarith
  have hpowImpl : ∀ n : ℕ, n ≠ 0 → s ^ n ≤ realInProof_3 + s := fun n hn =>
    (pow_le_of_le_one hs0.le hs1 hn).trans hsuImpl
  have hZImpl : ∀ m n : ℕ, m ≤ n → subringInProof_16 ^ m ≤ subringInProof_16 ^ n := fun m n h => pow_le_pow_right₀ insertOnePoint h
  have hU0Impl : 0 ≤ β * (realInProof_3 + s) := by positivity
  have hIccMembership : realInProof_3 + s ≤ w := huw.trans (hOneBound_37.trans hw2Impl)
  have b1Impl : t * realInProof_3 ≤ 2 * subringInProof_16 ^ 2 * ε * (realInProof_3 + s) := by
    have a := mul_le_mul ht hRealIdentity_11 hθ₀ (by positivity : 0 ≤ β * subringInProof_16)
    have b := mul_le_mul_of_nonneg_right hSubringBound_5 (by positivity : 0 ≤ subringInProof_16 * (realInProof_3 + s))
    linarith
  have hSuccAboveIdentity_2 : 20 * β * s ^ 20 ≤ 20 * β * (realInProof_3 + s) :=
    mul_le_mul_of_nonneg_left (hpowImpl 20 (by norm_num)) (by positivity)
  have b2Impl : PbImpl * (20 * β * s ^ 20) ≤ 40 * subringInProof_16 ^ 4 * ε * (realInProof_3 + s) := by
    have b := mul_le_mul hPb hSuccAboveIdentity_2 (by positivity) (by positivity)
    have c := mul_le_mul_of_nonneg_right hSubringBound_5 (by positivity : 0 ≤ 20 * subringInProof_16 ^ 3 * (realInProof_3 + s))
    linarith
  have hSubringEqBy_10 : t * hLamEqLamSubmodule ≤ 2 * subringInProof_16 ^ 3 * ε := by
    have a := mul_le_mul ht hAddBound_16 hValueNonneg_88 (by positivity)
    have b := mul_le_mul_of_nonneg_right hSubringBound_5 (by positivity : 0 ≤ subringInProof_16 * subringInProof_16)
    linarith
  have b3Impl : 4 * s ^ 9 * (t * hLamEqLamSubmodule + ε * ny) ≤ 12 * subringInProof_16 ^ 3 * ε * (realInProof_3 + s) := by
    have c := mul_le_mul_of_nonneg_left hny hε0.le
    have d := mul_le_mul_of_nonneg_left (hZImpl 1 3 (by norm_num)) hε0.le
    have e : t * hLamEqLamSubmodule + ε * ny ≤ 3 * subringInProof_16 ^ 3 * ε := by linarith
    have f := mul_le_mul (show 4 * s ^ 9 ≤ 4 * (realInProof_3 + s) by linarith [hpowImpl 9 (by norm_num)]) e
      (by positivity) (by positivity)
    linarith
  have rationalPointAlgebraicNumbersMem : matrixSubring_40 * (lo * realInProof_3 + 20 * β * s ^ 20 + hMap_4) + β * (ny + 1) * s ^ 8 + hMap_6 ≤
      50 * subringInProof_16 ^ 5 * ε * w ^ 4 := by
    have a1 := mul_le_mul hlo hRealIdentity_11 hθ₀ (by positivity : 0 ≤ β * subringInProof_16)
    have a2 := mul_le_mul hSubringBound_3 hSuccAboveIdentity_2 (by positivity) (by positivity)
    have a3 := mul_le_mul hSubringBound_3 hSubringBound_7 hValueNonneg_131 (by positivity)
    have a4Impl := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : ny + 1 ≤ subringInProof_16 + 1) hβ.le)
      (hpowImpl 8 (by norm_num)) (by positivity) (by positivity)
    have z1Impl := mul_le_mul_of_nonneg_right (hZImpl 1 4 (by norm_num)) hU0Impl
    have powMemAddSubmonoid := mul_le_mul_of_nonneg_right (hZImpl 3 4 (by norm_num)) hU0Impl
    have z0 := mul_le_mul_of_nonneg_right (hZImpl 0 4 (by norm_num)) hU0Impl
    have memComplSingletonIff_5 : matrixSubring_40 * (lo * realInProof_3 + 20 * β * s ^ 20 + hMap_4) + β * (ny + 1) * s ^ 8 + hMap_6 ≤
        25 * subringInProof_16 ^ 4 * (β * (realInProof_3 + s)) := by simp only [pow_zero, pow_one] at z0 z1Impl; linarith
    have c := mul_le_mul_of_nonneg_right hSubringBound_5 (by positivity : 0 ≤ 25 * subringInProof_16 ^ 4 * (realInProof_3 + s))
    have d := mul_le_mul_of_nonneg_left huw (by positivity : 0 ≤ 50 * subringInProof_16 ^ 5 * ε)
    linarith
  have addBound : t * hLamEqLamSubmodule * (4 * s ^ 9 + hMap_26) ≤ 12 * subringInProof_16 ^ 4 * ε * w ^ 4 := by
    have a : 4 * s ^ 9 + hMap_26 ≤ 6 * subringInProof_16 * w ^ 4 := by
      have := hpowImpl 9 (by norm_num)
      have := mul_le_mul_of_nonneg_right insertOnePoint (by positivity : 0 ≤ w ^ 4)
      linarith
    have b := mul_le_mul hSubringEqBy_10 a (by positivity) (by positivity)
    linarith
  have r1 : ε ^ 2 * ((ny + 1) * s ^ 8) ≤ ε ^ 2 * (2 * subringInProof_16 * w ^ 4) := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg ε)
    have a := mul_le_mul (by linarith : ny + 1 ≤ subringInProof_16 + 1) (hpowImpl 8 (by norm_num)) (by positivity)
      (by positivity)
    have b := mul_le_mul_of_nonneg_right insertOnePoint (by positivity : 0 ≤ realInProof_3 + s)
    have c := mul_le_mul_of_nonneg_left huw (by positivity : 0 ≤ 2 * subringInProof_16)
    linarith
  have hR : ε ^ 2 * ((ny + 1) * s ^ 8) +
      2 * ε * (matrixSubring_40 * (lo * realInProof_3 + 20 * β * s ^ 20 + hMap_4) + β * (ny + 1) * s ^ 8 + hMap_6 +
        t * hLamEqLamSubmodule * (4 * s ^ 9 + hMap_26)) ≤ (12 * subringInProof_16 ^ 3 * ε * w ^ 2) ^ 2 := by
    have a := mul_le_mul_of_nonneg_left (add_le_add rationalPointAlgebraicNumbersMem addBound) (by positivity : 0 ≤ 2 * ε)
    have p : 0 ≤ ε ^ 2 * w ^ 4 := by positivity
    have z1Impl := mul_le_mul_of_nonneg_right (hZImpl 1 6 (by norm_num)) p
    have finCasesExacts := mul_le_mul_of_nonneg_right (hZImpl 4 6 (by norm_num)) p
    have connInProof := mul_le_mul_of_nonneg_right (hZImpl 5 6 (by norm_num)) p
    have connInProof_2 : 0 ≤ subringInProof_16 ^ 6 * (ε ^ 2 * w ^ 4) := by positivity
    simp only [pow_one] at z1Impl
    linarith
  have hsq : √(ε ^ 2 * ((ny + 1) * s ^ 8) +
      2 * ε * (matrixSubring_40 * (lo * realInProof_3 + 20 * β * s ^ 20 + hMap_4) + β * (ny + 1) * s ^ 8 + hMap_6 +
        t * hLamEqLamSubmodule * (4 * s ^ 9 + hMap_26))) ≤ 12 * subringInProof_16 ^ 3 * ε * w ^ 2 :=
    (Real.sqrt_le_left (by positivity)).mpr hR
  have b4Impl := mul_le_mul hSubringBound_4 hsq (Real.sqrt_nonneg _) (by positivity)
  have q : ε * (realInProof_3 + s) ≤ ε * w := mul_le_mul_of_nonneg_left hIccMembership hε0.le
  have q2Impl : ε * w ^ 2 ≤ ε * w := mul_le_mul_of_nonneg_left hw2Impl hε0.le
  have p2 : 0 ≤ ε * (realInProof_3 + s) := by positivity
  have p3Impl : 0 ≤ ε * w ^ 2 := by positivity
  have c2 := mul_le_mul (hZImpl 2 6 (by norm_num)) q p2 (by positivity)
  have c3Impl := mul_le_mul (hZImpl 3 6 (by norm_num)) q p2 (by positivity)
  have ofNatCond := mul_le_mul (hZImpl 4 6 (by norm_num)) q p2 (by positivity)
  have ofNatCond_2 := mul_le_mul (hZImpl 4 6 (by norm_num)) q2Impl p3Impl (by positivity)
  have mulVecAddMulVecSmul : 0 ≤ subringInProof_16 ^ 6 * (ε * w) := by positivity
  linarith

end ArtinLSeries.ResidueInvariance.PowLeOfLeOneInvPosTheory
