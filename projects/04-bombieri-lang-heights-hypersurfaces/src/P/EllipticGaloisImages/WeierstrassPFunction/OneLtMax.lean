module
public import P.EllipticGaloisImages.WeierstrassPFunction.DerivWeierstrassP

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

variable {A K : Type*} [AddCommGroup A] [Field K] {N : AddSubgroup A} {g₂ g₃ : K} {X Y : A → K}

private theorem powEqLam_5 {xa submoduleInProof_41 powBoundInProof_2 lam nu α β : K}
    (hQ : 4 * xa ^ 3 - g₂ * xa - g₃ = (lam * xa + nu) ^ 2)
    (hq : 4 * (xa ^ 2 + xa * submoduleInProof_41 + submoduleInProof_41 ^ 2) - lam ^ 2 * (xa + submoduleInProof_41) - (g₂ + 2 * lam * nu) = 0)
    (hx3 : 4 * (xa + submoduleInProof_41 + powBoundInProof_2) = lam ^ 2) (hαβ : α + β * lam = 0) (hMulEqOne_9 : β * nu = 1) :
    4 - g₂ * α ^ 2 - g₃ * α ^ 3 =
        4 * (β * (lam * xa + nu)) * (β * (lam * submoduleInProof_41 + nu)) * (β * (lam * powBoundInProof_2 + nu)) ∧
      -2 * g₂ * α * β - 3 * g₃ * α ^ 2 * β =
        -4 * β * (xa * (β * (lam * submoduleInProof_41 + nu)) * (β * (lam * powBoundInProof_2 + nu)) +
          (β * (lam * xa + nu)) * submoduleInProof_41 * (β * (lam * powBoundInProof_2 + nu)) +
          (β * (lam * xa + nu)) * (β * (lam * submoduleInProof_41 + nu)) * powBoundInProof_2) := by
  have h2 : g₂ + 2 * lam * nu = -4 * (xa * submoduleInProof_41 + xa * powBoundInProof_2 + submoduleInProof_41 * powBoundInProof_2) := by
    linear_combination (-1) * hq + (xa + submoduleInProof_41) * hx3
  have h3 : g₃ + nu ^ 2 = 4 * xa * submoduleInProof_41 * powBoundInProof_2 := by linear_combination xa ^ 2 * hx3 - xa * h2 - hQ
  have hl : lam + nu * α = 0 := by linear_combination nu * hαβ - lam * hMulEqOne_9
  have hy : ∀ x, β * (lam * x + nu) = 1 - α * x := fun x => by linear_combination x * hαβ + hMulEqOne_9
  rw [hy, hy, hy]
  constructor
  · linear_combination α * hx3 - α ^ 2 * h2 - α ^ 3 * h3 + α * (lam + nu * α) * hl
  · linear_combination β * hx3 - 2 * α * β * h2 - 3 * α ^ 2 * β * h3 + β * (lam + 3 * nu * α) * hl

private theorem yNePow (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {x y : K} (hc : y ^ 2 = 4 * x ^ 3 - g₂ * x - g₃)
    (hx : 1 < v x) : y ≠ 0 ∧ 0 < v (x / y) ∧ v (x / y) < 1 ∧ v (1 / y) = v (x / y) ^ 3 := by
  have h4 : v 4 = 1 := by
    rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  have hx3 : v x < v x ^ 3 := lt_self_pow₀ hx (by norm_num)
  have finsuppSingle_53 : v (g₂ * x + g₃) < v (4 * x ^ 3) := by
    rw [map_mul, map_pow, h4, one_mul]
    refine lt_of_le_of_lt (v.map_add_le ?_ ?_) hx3
    · rw [map_mul]; exact mul_le_of_le_one_left (by positivity) hg₂
    · exact hg₃.trans hx.le
  have hy2 : v y ^ 2 = v x ^ 3 := by
    rw [← map_pow, hc, show 4 * x ^ 3 - g₂ * x - g₃ = 4 * x ^ 3 - (g₂ * x + g₃) by ring,
      v.map_sub_eq_of_lt_left finsuppSingle_53, map_mul, map_pow, h4, one_mul]
  have hx0 : 0 < v x := zero_lt_one.trans hx
  have hw : 0 < v y := by
    rcases (show (0 : ℝ≥0) ≤ v y by positivity).lt_or_eq with h | h
    · exact h
    · rw [← h] at hy2; rw [zero_pow two_ne_zero] at hy2; exact absurd hy2.symm (pow_pos hx0 3).ne'
  have hy0 : y ≠ 0 := (v.ne_zero_iff).1 hw.ne'
  refine ⟨hy0, ?_, ?_, ?_⟩
  · rw [map_div₀]; exact div_pos hx0 hw
  · rw [map_div₀, div_lt_one hw]
    have : v x ^ 2 < v y ^ 2 := by rw [hy2]; exact pow_lt_pow_right₀ hx (by norm_num)
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
  · rw [map_div₀, map_div₀, map_one, div_pow, ← hy2]
    field_simp

private theorem powEqMulBound_2 (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {mulBoundInProof arithmeticActionDistBound constantCoeffEqAdd ub : K} {m : ℝ≥0} (hm : m < 1)
    (hsa : v mulBoundInProof ≤ m) (hsbImpl : v constantCoeffEqAdd ≤ m) (hua : v arithmeticActionDistBound ≤ m ^ 3) (hubImpl : v ub ≤ m ^ 3) :
    v (1 + g₂ * constantCoeffEqAdd * (arithmeticActionDistBound + ub) + g₃ * (arithmeticActionDistBound ^ 2 + arithmeticActionDistBound * ub + ub ^ 2)) = 1 ∧
      v (4 * (mulBoundInProof ^ 2 + mulBoundInProof * constantCoeffEqAdd + constantCoeffEqAdd ^ 2) - g₂ * arithmeticActionDistBound ^ 2) ≤ m ^ 2 := by
  have hm1 : m ≤ 1 := hm.le
  have hMBound : m ^ 3 ≤ m := pow_le_of_le_one (by positivity) hm1 (by norm_num)
  have hAnalyticAtEqAnalyticAtWeierstrass : v arithmeticActionDistBound ≤ m := hua.trans hMBound
  have hContinuousAtDistinct : v ub ≤ m := hubImpl.trans hMBound
  have h4 : v 4 = 1 := by
    rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  have hmm : m * m ≤ m := mul_le_of_le_one_left (by positivity) hm1
  have prod : ∀ x y, v x ≤ m → v y ≤ m → v (x * y) ≤ m * m := fun x y hx hy => by
    rw [map_mul]; exact mul_le_mul' hx hy
  constructor
  · rw [add_assoc]
    apply v.map_one_add_of_lt
    refine lt_of_le_of_lt (v.map_add_le ?_ ?_) hm
    · rw [map_mul, map_mul]
      calc v g₂ * v constantCoeffEqAdd * v (arithmeticActionDistBound + ub) ≤ 1 * m * m := by
            gcongr
            exact v.map_add_le hAnalyticAtEqAnalyticAtWeierstrass hContinuousAtDistinct
        _ ≤ m := by rw [one_mul]; exact hmm
    · rw [map_mul]
      calc v g₃ * v (arithmeticActionDistBound ^ 2 + arithmeticActionDistBound * ub + ub ^ 2) ≤ 1 * m := by
            gcongr
            rw [sq, sq]
            exact v.map_add_le (v.map_add_le ((prod _ _ hAnalyticAtEqAnalyticAtWeierstrass hAnalyticAtEqAnalyticAtWeierstrass).trans hmm)
              ((prod _ _ hAnalyticAtEqAnalyticAtWeierstrass hContinuousAtDistinct).trans hmm)) ((prod _ _ hContinuousAtDistinct hContinuousAtDistinct).trans hmm)
        _ = m := one_mul m
  · refine v.map_sub_le ?_ ?_
    · rw [map_mul, h4, one_mul, sq mulBoundInProof, sq constantCoeffEqAdd, sq m]
      exact v.map_add_le (v.map_add_le (prod _ _ hsa hsa) (prod _ _ hsa hsbImpl)) (prod _ _ hsbImpl hsbImpl)
    · rw [map_mul, map_pow]
      calc v g₂ * v arithmeticActionDistBound ^ 2 ≤ 1 * (m ^ 3) ^ 2 := by gcongr
        _ ≤ m ^ 2 := by
          rw [one_mul, ← pow_mul]
          exact pow_le_pow_of_le_one (by positivity)     hm1 (by norm_num)

private theorem oneLtMaxMatrix (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {xa maxMatrix submoduleInProof_41 yb powBoundInProof_2 hRLeY lam nu α β : K} {m : ℝ≥0} (hm0 : 0 < m)
    (hm : m < 1) (hα : v α ≤ m ^ 2) (hβ : v β ≤ m ^ 3) (hya : maxMatrix ≠ 0) (hyb : yb ≠ 0)
    (hca : maxMatrix ^ 2 = 4 * xa ^ 3 - g₂ * xa - g₃) (hc3 : hRLeY ^ 2 = 4 * powBoundInProof_2 ^ 3 - g₂ * powBoundInProof_2 - g₃)
    (hLamIdentity : maxMatrix = lam * xa + nu) (hYbEqLam : yb = lam * submoduleInProof_41 + nu) (hLamIdentity_3 : hRLeY = -(lam * powBoundInProof_2 + nu))
    (hq : 4 * (xa ^ 2 + xa * submoduleInProof_41 + submoduleInProof_41 ^ 2) - lam ^ 2 * (xa + submoduleInProof_41) - (g₂ + 2 * lam * nu) = 0)
    (hx3 : powBoundInProof_2 = lam ^ 2 / 4 - xa - submoduleInProof_41) (hαβ : α + β * lam = 0) (hMulEqOne_9 : β * nu = 1) :
    1 < v powBoundInProof_2 ∧ v (powBoundInProof_2 / hRLeY - xa / maxMatrix - submoduleInProof_41 / yb) < m := by
  have h4 : v 4 = 1 := by
    rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  have hOrderBound : (4 : K) ≠ 0 := fun h => by rw [h, map_zero] at h4; exact zero_ne_one h4
  have hQ : 4 * xa ^ 3 - g₂ * xa - g₃ = (lam * xa + nu) ^ 2 := by rw [← hLamIdentity, hca]
  have hSubEqMapSubEqOfLtLeft : 4 * (xa + submoduleInProof_41 + powBoundInProof_2) = lam ^ 2 := by rw [hx3]; field_simp; ring
  obtain ⟨hA, hB⟩ := powEqLam_5 hQ hq hSubEqMapSubEqOfLtLeft hαβ hMulEqOne_9
  rw [← hLamIdentity, ← hYbEqLam] at hA hB
  have hm1 : m ≤ 1 := hm.le
  have hα1 : v α < 1 := hα.trans_lt (pow_lt_one₀ (by positivity) hm (by norm_num))
  have hAddBound_15 : v β < 1 := hβ.trans_lt (pow_lt_one₀ (by positivity) hm (by norm_num))
  have algebraMapInProof_153 : v (4 - g₂ * α ^ 2 - g₃ * α ^ 3) = 1 := by
    rw [show 4 - g₂ * α ^ 2 - g₃ * α ^ 3 = 4 - (g₂ * α ^ 2 + g₃ * α ^ 3) by ring,
      v.map_sub_eq_of_lt_left, h4]
    rw [h4]
    refine v.map_add_lt ?_ ?_ <;> rw [map_mul, map_pow]
    · exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) hg₂)
        (pow_lt_one₀ (by positivity) hα1 (by norm_num))
    · exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) hg₃)
        (pow_lt_one₀ (by positivity) hα1 (by norm_num))
  have hA0Impl : 4 - g₂ * α ^ 2 - g₃ * α ^ 3 ≠ 0 := fun h => by
    rw [h, map_zero] at algebraMapInProof_153; exact zero_ne_one algebraMapInProof_153
  have hy3Impl : lam * powBoundInProof_2 + nu ≠ 0 := fun h => by rw [h, mul_zero, mul_zero] at hA; exact hA0Impl hA
  have filterInProof_54 : β ≠ 0 := fun h => by rw [h, zero_mul] at hMulEqOne_9; exact zero_ne_one hMulEqOne_9
  have hLogBound_36 : β * (lam * powBoundInProof_2 + nu) = 1 - α * powBoundInProof_2 := by linear_combination powBoundInProof_2 * hαβ + hMulEqOne_9
  constructor
  · by_contra hle
    push Not at hle
    have hv1 : v (β * (lam * powBoundInProof_2 + nu)) = 1 := by
      rw [hLogBound_36]
      apply v.map_one_sub_of_lt
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hle) hα1
    have hvy : v (lam * powBoundInProof_2 + nu) ≤ 1 := by
      rw [← sq_le_one_iff₀ (by positivity), ← map_pow, ← neg_sq, ← hLamIdentity_3, hc3]
      refine v.map_sub_le (v.map_sub_le ?_ ?_) hg₃
      · rw [map_mul, map_pow, h4, one_mul]; exact pow_le_one₀ (by positivity) hle
      · rw [map_mul]; exact mul_le_one' hg₂ hle
    rw [map_mul] at hv1
    have : v β * v (lam * powBoundInProof_2 + nu) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hvy) hAddBound_15
    exact this.ne hv1
  · have key : powBoundInProof_2 / hRLeY - xa / maxMatrix - submoduleInProof_41 / yb = (-2 * g₂ * α * β - 3 * g₃ * α ^ 2 * β) /
        (4 - g₂ * α ^ 2 - g₃ * α ^ 3) := by
      rw [eq_div_iff hA0Impl, hA, hB, hLamIdentity_3]
      generalize lam * powBoundInProof_2 + nu = y at hy3Impl ⊢
      field_simp
      ring
    rw [key, map_div₀, algebraMapInProof_153, div_one]
    have h3 : v 3 ≤ 1 := by
      rw [show (3 : K) = 2 + 1 by norm_num]
      exact v.map_add_le h2.le (map_one v).le
    calc v (-2 * g₂ * α * β - 3 * g₃ * α ^ 2 * β) = v (β * α * (-(2 * g₂) - 3 * g₃ * α)) := by
          congr 1; ring
      _ ≤ m ^ 3 * m ^ 2 * 1 := by
          rw [map_mul, map_mul]
          gcongr
          refine v.map_sub_le ?_ ?_
          · rw [v.map_neg, map_mul, h2, one_mul]; exact hg₂
          · rw [map_mul, map_mul]
            exact mul_le_one' (mul_le_one' h3 hg₃) hα1.le
      _ = m ^ 5 := by ring
      _ < m := pow_lt_self_of_lt_one₀ hm0 hm (by norm_num)

private theorem maxMatrixIdentity_3 (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {xa maxMatrix submoduleInProof_41 yb : K} {m : ℝ≥0} (hm : m < 1) (hya : maxMatrix ≠ 0)
    (hyb : yb ≠ 0) (hca : maxMatrix ^ 2 = 4 * xa ^ 3 - g₂ * xa - g₃)
    (hcb : yb ^ 2 = 4 * submoduleInProof_41 ^ 3 - g₂ * submoduleInProof_41 - g₃)
    (hsa : v (xa / maxMatrix) ≤ m) (hsbImpl : v (submoduleInProof_41 / yb) ≤ m) (hua : v (1 / maxMatrix) ≤ m ^ 3)
    (hubImpl : v (1 / yb) ≤ m ^ 3) :
    ∃ α β, v α ≤ m ^ 2 ∧ v β ≤ m ^ 3 ∧ α * xa + β * maxMatrix = 1 ∧ α * submoduleInProof_41 + β * yb = 1 ∧
      (xa = submoduleInProof_41 → maxMatrix = yb → α + β * ((12 * xa ^ 2 - g₂) / (2 * maxMatrix)) = 0) := by
  obtain ⟨mulBoundInProof, hMulBoundMaxMatrix⟩ : ∃ s, s = xa / maxMatrix := ⟨_, rfl⟩
  obtain ⟨constantCoeffEqAdd, hSubmodule_26⟩ : ∃ s, s = submoduleInProof_41 / yb := ⟨_, rfl⟩
  obtain ⟨arithmeticActionDistBound, hMaxMatrix⟩ : ∃ u, u = 1 / maxMatrix := ⟨_, rfl⟩
  obtain ⟨ub, hLam_61⟩ : ∃ u, u = 1 / yb := ⟨_, rfl⟩
  rw [← hMulBoundMaxMatrix] at hsa
  rw [← hSubmodule_26] at hsbImpl
  rw [← hMaxMatrix] at hua
  rw [← hLam_61] at hubImpl
  obtain ⟨hD, hN⟩ := powEqMulBound_2 v h2 hg₂ hg₃ hm hsa hsbImpl hua hubImpl
  obtain ⟨D, discrInProof_5⟩ : ∃ D, D = 1 + g₂ * constantCoeffEqAdd * (arithmeticActionDistBound + ub) + g₃ * (arithmeticActionDistBound ^ 2 + arithmeticActionDistBound * ub + ub ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨N, denInProof_14⟩ : ∃ N, N = 4 * (mulBoundInProof ^ 2 + mulBoundInProof * constantCoeffEqAdd + constantCoeffEqAdd ^ 2) - g₂ * arithmeticActionDistBound ^ 2 := ⟨_, rfl⟩
  rw [← discrInProof_5] at hD
  rw [← denInProof_14] at hN
  have memComplSingletonIff : (2 : K) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact zero_ne_one h2
  have hD0 : D ≠ 0 := fun h => by rw [h, map_zero] at hD; exact zero_ne_one hD
  have generatorInProof_11 : N / D * D = N := div_mul_cancel₀ N hD0
  have hMulBoundIdentity_21 : arithmeticActionDistBound = 4 * mulBoundInProof ^ 3 - g₂ * mulBoundInProof * arithmeticActionDistBound ^ 2 - g₃ * arithmeticActionDistBound ^ 3 := by
    subst hMulBoundMaxMatrix hMaxMatrix
    field_simp
    linear_combination hca
  have hsub : ub = 4 * constantCoeffEqAdd ^ 3 - g₂ * constantCoeffEqAdd * ub ^ 2 - g₃ * ub ^ 3 := by
    subst hSubmodule_26 hLam_61
    field_simp
    linear_combination hcb
  have hMulBoundIdentity_9 : (N / D * (mulBoundInProof - constantCoeffEqAdd) - (arithmeticActionDistBound - ub)) * D = 0 := by
    rw [discrInProof_5, denInProof_14] at generatorInProof_11 ⊢
    linear_combination (mulBoundInProof - constantCoeffEqAdd) * generatorInProof_11 - hMulBoundIdentity_21 + hsub
  have hla : N / D * xa + (arithmeticActionDistBound - N / D * mulBoundInProof) * maxMatrix = 1 := by
    subst hMulBoundMaxMatrix hMaxMatrix
    field_simp
    ring
  refine ⟨N / D, arithmeticActionDistBound - N / D * mulBoundInProof, ?_, ?_, hla, ?_, ?_⟩
  · rw [map_div₀, hD, div_one]; exact hN
  · refine v.map_sub_le hua ?_
    rw [map_mul, map_div₀, hD, div_one]
    exact (mul_le_mul' hN hsa).trans_eq (by ring)
  · have hc := (mul_eq_zero.1 hMulBoundIdentity_9).resolve_right hD0
    have hContinuousAtDistinct : ub = N / D * constantCoeffEqAdd + (arithmeticActionDistBound - N / D * mulBoundInProof) := by linear_combination hc
    rw [hSubmodule_26, hLam_61] at hContinuousAtDistinct
    calc N / D * submoduleInProof_41 + (arithmeticActionDistBound - N / D * mulBoundInProof) * yb = (N / D * (submoduleInProof_41 / yb) + (arithmeticActionDistBound - N / D * mulBoundInProof)) * yb := by
          field_simp
      _ = 1 := by rw [← hContinuousAtDistinct]; field_simp
  · intro hx hy
    subst hx hy
    have e1 : (N / D + (arithmeticActionDistBound - N / D * mulBoundInProof) * ((12 * xa ^ 2 - g₂) / (2 * maxMatrix))) * D =
        N * (1 - mulBoundInProof * ((12 * xa ^ 2 - g₂) / (2 * maxMatrix))) +
          D * arithmeticActionDistBound * ((12 * xa ^ 2 - g₂) / (2 * maxMatrix)) := by
      linear_combination (1 - mulBoundInProof * ((12 * xa ^ 2 - g₂) / (2 * maxMatrix))) * generatorInProof_11
    have e2 : N * (1 - mulBoundInProof * ((12 * xa ^ 2 - g₂) / (2 * maxMatrix))) +
        D * arithmeticActionDistBound * ((12 * xa ^ 2 - g₂) / (2 * maxMatrix)) = 0 := by
      subst denInProof_14 discrInProof_5 hMulBoundMaxMatrix hSubmodule_26 hMaxMatrix hLam_61
      field_simp
      linear_combination (36 * xa ^ 2 - 3 * g₂) * hca
    rw [e2] at e1
    exact (mul_eq_zero.1 e1).resolve_right hD0

theorem AddSubgroupNegPeriodicPeriodPairData.oneLtMax (h : AddSubgroupNegPeriodicPeriodPairData N g₂ g₃ X Y) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {a b : A} (ha : a ∉ N) (hb : b ∉ N) (hab : a + b ∉ N)
    (hOneStrictBound_4 : 1 < v (X a)) (eqnsInProof_3 : 1 < v (X b)) :
    1 < v (X (a + b)) ∧ v (X (a + b) / Y (a + b) - X a / Y a - X b / Y b) <
      max (v (X a / Y a)) (v (X b / Y b)) := by
  have hca := h.aevalEqAlgebraMap a ha
  have hcb := h.aevalEqAlgebraMap b hb
  obtain ⟨hya, hMulBoundEqNormPosIff, hValuationIdentity_19, hua⟩ := yNePow v h2 hg₂ hg₃ hca hOneStrictBound_4
  obtain ⟨hyb, hResidue_2, hValuationIdentity_44, hubImpl⟩ := yNePow v h2 hg₂ hg₃ hcb eqnsInProof_3
  have hm0 : 0 < max (v (X a / Y a)) (v (X b / Y b)) := lt_max_of_lt_left hMulBoundEqNormPosIff
  have hm1 : max (v (X a / Y a)) (v (X b / Y b)) < 1 := max_lt hValuationIdentity_19 hValuationIdentity_44
  have hsa := le_max_left (v (X a / Y a)) (v (X b / Y b))
  have hsbImpl := le_max_right (v (X a / Y a)) (v (X b / Y b))
  have hAnalyticAtEqAnalyticAtWeierstrass : v (1 / Y a) ≤ (max (v (X a / Y a)) (v (X b / Y b))) ^ 3 := by
    rw [hua]; exact pow_le_pow_left₀ (by positivity) hsa 3
  have hContinuousAtDistinct : v (1 / Y b) ≤ (max (v (X a / Y a)) (v (X b / Y b))) ^ 3 := by
    rw [hubImpl]; exact pow_le_pow_left₀ (by positivity) hsbImpl 3
  obtain ⟨α, β, hα, hβ, hla, hlb, htan⟩ :=
    maxMatrixIdentity_3 v h2 hg₂ hg₃ hm1 hya hyb hca hcb hsa hsbImpl hAnalyticAtEqAnalyticAtWeierstrass hContinuousAtDistinct
  have memComplSingletonIff : (2 : K) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact zero_ne_one h2
  obtain ⟨lam, nu, hLamIdentity, hYbEqLam, hLamIdentity_3, hq, hx3, hαβ, hMulEqOne_9⟩ : ∃ lam nu, Y a = lam * X a + nu ∧
      Y b = lam * X b + nu ∧ Y (a + b) = -(lam * X (a + b) + nu) ∧
      4 * (X a ^ 2 + X a * X b + X b ^ 2) - lam ^ 2 * (X a + X b) - (g₂ + 2 * lam * nu) = 0 ∧
      X (a + b) = lam ^ 2 / 4 - X a - X b ∧ α + β * lam = 0 ∧ β * nu = 1 := by
    by_cases hx : X a = X b
    · have hN := (h.fibre a b ha hb hx).resolve_right hab
      have hy := (h.periodic a b hN).2
      have haaImpl : a + a ∉ N := fun h' => hab (by
        have := N.sub_mem h' hN
        rwa [show a + a - (a - b) = a + b by abel] at this)
      obtain ⟨hValuationEqBy_5, hPeriodic⟩ := h.periodic (a + b) (a + a)
        (by rw [show a + b - (a + a) = -(a - b) by abel]; exact N.neg_mem hN)
      obtain ⟨hdx, hdy⟩ := h.double a ha haaImpl
      have hLam_16 := htan hx hy
      refine ⟨(12 * X a ^ 2 - g₂) / (2 * Y a), Y a - (12 * X a ^ 2 - g₂) / (2 * Y a) * X a, by ring,
        by rw [← hy, ← hx]; ring, by rw [hPeriodic, hdy, hValuationEqBy_5]; ring, ?_,
        by rw [hValuationEqBy_5, hdx, ← hx]; ring, hLam_16, ?_⟩
      · rw [← hx]
        field_simp
        ring
      · linear_combination hla - X a * hLam_16
    · obtain ⟨hValuationEqBy_5, hPeriodic⟩ := h.add a b ha hb hab hx
      have hxx : X a - X b ≠ 0 := sub_ne_zero.2 hx
      obtain ⟨lam, lamInProof_115⟩ : ∃ l, l = (Y a - Y b) / (X a - X b) := ⟨_, rfl⟩
      rw [← lamInProof_115] at hValuationEqBy_5 hPeriodic
      have hlam : lam * (X a - X b) = Y a - Y b := by rw [lamInProof_115]; field_simp
      have hYbEqLam : Y b = lam * X b + (Y a - lam * X a) := by linear_combination hlam
      have hαβ : α + β * lam = 0 := by
        have : (α + β * lam) * (X a - X b) = 0 := by
          linear_combination hla - hlb + β * hYbEqLam
        exact (mul_eq_zero.1 this).resolve_right hxx
      refine ⟨lam, Y a - lam * X a, by ring, hYbEqLam, by rw [hPeriodic]; ring, ?_, hValuationEqBy_5, hαβ,
        by linear_combination hla - X a * hαβ⟩
      have : (4 * (X a ^ 2 + X a * X b + X b ^ 2) - lam ^ 2 * (X a + X b) -
          (g₂ + 2 * lam * (Y a - lam * X a))) * (X a - X b) = 0 := by
        linear_combination (-1) * hca + hcb + ((lam * (X a - X b) - (Y a - Y b)) - 2 * Y b) * hlam
      exact (mul_eq_zero.1 this).resolve_right hxx
  exact oneLtMaxMatrix v h2 hg₂ hg₃ hm0 hm1 hα hβ hya hyb hca (h.aevalEqAlgebraMap _ hab) hLamIdentity hYbEqLam hLamIdentity_3 hq hx3
    hαβ hMulEqOne_9

end Corollaries.LargeModPImage
