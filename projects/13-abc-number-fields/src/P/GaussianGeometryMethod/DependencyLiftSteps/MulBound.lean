import P.GaussianGeometryMethod.LiftsAndGenerators.AffineHeight

noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl.RealDepData.LamLowDepData
open ArithmeticProofFramework

variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {K : RealDepData A n} (h : K.LamLowDepData)
include h

theorem leTransOnePosLe : (100 : ℝ) ≤ K.Q := by exact_mod_cast h.hLe_4
theorem leTransOnePosLe_2 : (1 : ℝ) ≤ K.Q := le_trans (by norm_num) h.leTransOnePosLe
theorem starPos : (0 : ℝ) < K.Q := one_pos.trans_le h.leTransOnePosLe_2
theorem addBoundPowPosLe : (n : ℝ) ≤ K.Q := by exact_mod_cast h.addBound_6
theorem powStrictBound_2 (i : ℕ) : (0 : ℝ) < (K.Q : ℝ) ^ i := pow_pos h.starPos i
theorem oneLeLam (i : ℕ) : (1 : ℝ) ≤ (K.Q : ℝ) ^ i := one_le_pow₀ h.leTransOnePosLe_2
theorem relLe {i j : ℕ} (hij : i ≤ j) : (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  pow_le_pow_right₀ h.leTransOnePosLe_2 hij
theorem powLeF {i j : ℕ} (hij : i < j) : 100 * (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  calc 100 * (K.Q : ℝ) ^ i ≤ K.Q * (K.Q : ℝ) ^ i :=
        mul_le_mul_of_nonneg_right h.leTransOnePosLe (h.powStrictBound_2 i).le
    _ = (K.Q : ℝ) ^ (i + 1) := (pow_succ' _ _).symm
    _ ≤ (K.Q : ℝ) ^ j := h.relLe hij
theorem powBoundInProof_13 {i j : ℕ} (hij : i < j) : 100 * K.Q ^ i ≤ K.Q ^ j := by
  exact_mod_cast h.powLeF hij
theorem oneLePow (i : ℕ) : 1 ≤ K.Q ^ i := by exact_mod_cast h.oneLeLam i
theorem oneBound_6 : 1 ≤ K.J := (h.oneLeLam 60).trans h.powBoundInProof_9
theorem valuePos_3 : 0 < K.J := one_pos.trans_le h.oneBound_6
theorem lamBound_3 : 1 ≤ K.lam := (h.oneLeLam 60).trans h.powBoundInProof_15
theorem lamStrictBound : 0 < K.lam := one_pos.trans_le h.lamBound_3
theorem powBoundInProof_20 {x : ℝ} (hx : 0 ≤ x) {i j : ℕ} (hij : i < j) : 100 * (x / (K.Q : ℝ) ^ j) ≤
    x / (K.Q : ℝ) ^ i := by
  rw [← mul_div_assoc, div_le_div_iff₀ (h.powStrictBound_2 j) (h.powStrictBound_2 i)]
  calc 100 * x * (K.Q : ℝ) ^ i = x * (100 * (K.Q : ℝ) ^ i) := by ring
    _ ≤ x * (K.Q : ℝ) ^ j := mul_le_mul_of_nonneg_left (h.powLeF hij) hx
theorem powIdentity_15 (x : ℝ) {a i j : ℕ} (e : j = i + a) : (K.Q : ℝ) ^ a * (x / (K.Q : ℝ) ^ j) =
    x / (K.Q : ℝ) ^ i := by
  have h₁ := (h.powStrictBound_2 a).ne'
  have h₂ := (h.powStrictBound_2 i).ne'
  rw [e, pow_add]
  field_simp
omit h in
theorem lamIdentity_4 (i : ℕ) : K.erImpl i = K.lam / (K.Q : ℝ) ^ i := rfl
omit h in
theorem lamIdentity_3 : K.erImpl 0 = K.lam := by rw [lamIdentity_4, pow_zero, div_one]
theorem valuePos_4 (i : ℕ) : 0 < K.erImpl i := div_pos h.lamStrictBound (h.powStrictBound_2 i)
theorem powLePowOfLeOneInvPosLe {i j : ℕ} (hij : i ≤ j) : K.erImpl j ≤ K.erImpl i :=
  div_le_div_of_nonneg_left h.lamStrictBound.le (h.powStrictBound_2 i) (h.relLe hij)
theorem mulBoundInProof_6 {i j : ℕ} (hij : i < j) : 100 * K.erImpl j ≤ K.erImpl i := h.powBoundInProof_20 h.lamStrictBound.le hij
theorem powIdentity_4 {a i j : ℕ} (e : j = i + a) : (K.Q : ℝ) ^ a * K.erImpl j = K.erImpl i :=
  h.powIdentity_15 _ e
theorem addIdentity_58 (i : ℕ) : K.Q * K.erImpl (i + 1) = K.erImpl i := by
  simpa using h.powIdentity_4 (a := 1) (i := i) rfl
omit h in
theorem mulEqLam (i j : ℕ) : K.erImpl i * K.erImpl j = K.erImpl (i + j) * K.lam := by
  simp only [lamIdentity_4, pow_add]
  ring
theorem oneBound_7 {i : ℕ} (hi : i ≤ 60) : 1 ≤ K.erImpl i :=
  le_trans ((one_le_div (h.powStrictBound_2 60)).2 h.powBoundInProof_15) (h.powLePowOfLeOneInvPosLe hi)
theorem valuePos_8 : 0 < K.L := div_pos h.valuePos_3 (h.powStrictBound_2 13)
theorem powIdentity_14 : (K.Q : ℝ) ^ 13 * K.L = K.J := mul_div_cancel₀ _ (h.powStrictBound_2 13).ne'
omit h in
theorem mulEqAdd_2 (i : ℕ) : K.L * K.erImpl i = K.erImpl (i + 13) * K.J := by
  simp only [lamIdentity_4, RealDepData.L, pow_add]
  ring
theorem oneBound_26 : K.S.algebraicIndependentEqZero ≤ 1 := h.tr.1.trans ((div_le_one (h.powStrictBound_2 60)).2 (h.oneLeLam 60))
theorem levelLeOne : K.S.η ≤ 1 := h.tr.2.trans ((div_le_one (h.powStrictBound_2 60)).2 (h.oneLeLam 60))
theorem valuePos_12 : 0 < K.D₀ := h.valuePos_3.trans_le h.low.2.2.1
theorem leMulOfOneLeLeftMulLeMulOfNonnegLe : K.S.lamBinEntropy_2 ≤ K.μ := (le_mul_of_one_le_left h.lamBinEntropy_2.1 (h.oneLeLam 20)).trans
    h.lamBinEntropy_2.2.1
theorem valueNonneg_10 : 0 ≤ K.μ := h.lamBinEntropy_2.1.trans h.leMulOfOneLeLeftMulLeMulOfNonnegLe
theorem powLeMul_9 : (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ :=
  (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h.valuePos_12.le (h.lamBound_3.trans h.low.2.2.2))
      (h.powStrictBound_2 20).le).trans
    h.lamBinEntropy_2.2.2
theorem powBoundInProof_83 : (K.Q : ℝ) ^ 20 * K.J ≤ K.μ :=
  ((mul_le_mul_of_nonneg_left h.low.2.2.1 (h.powStrictBound_2 20).le).trans h.powLeMul_9).trans
    (mul_le_of_le_one_left h.valueNonneg_10 h.levelLeOne)
theorem oneBound_22 : 1 ≤ K.μ := (one_le_mul_of_one_le_of_one_le (h.oneLeLam 20) h.oneBound_6).trans
    h.powBoundInProof_83
theorem xLtCard {x : ℝ} (hx : x ≤ (K.Q : ℝ) ^ 60 * K.μ) : x < K.S.card := hx.trans_lt h.logBound
theorem matrixZModEqPow : 1 ≤ K.ρ := by exact_mod_cast h.lamBound_3.trans h.low.2.2.2
omit h in
theorem sigIdentity_2 : K.sig ^ 2 = K.S.κ := Real.sq_sqrt K.S.hValueNonneg_3
theorem lamLeSig : 57 / 100 * K.lam ≤ K.sig ∧ K.sig ≤ 64 / 100 * K.lam := by
  have h₀ := h.lamStrictBound
  obtain ⟨h₁, h₂⟩ := h.zilberPinkHeightsIdentity
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩⟩
theorem sigPosInProof : 0 < K.sig := lt_of_lt_of_le (by linarith [h.lamStrictBound]) h.lamLeSig.1
theorem mulLeLam : n * K.S.κ ≤ 2 / 5 * K.Q * K.lam ^ 2 :=
  calc n * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) :=
        mul_le_mul h.addBoundPowPosLe h.zilberPinkHeightsIdentity.2 K.S.hValueNonneg_3 h.starPos.le
    _ = _ := by ring
theorem mulBoundInProof_13 : K.erImpl 4 ≤ (⌈K.erImpl 4⌉₊ : ℝ) ∧ (⌈K.erImpl 4⌉₊ : ℝ) ≤ 2 * K.erImpl 4 ∧ 0 < ⌈K.erImpl 4⌉₊ ∧
    ⌈K.erImpl 4⌉₊ ≤ K.ρ := by
  refine ⟨Nat.le_ceil _, ?_, Nat.ceil_pos.2 (h.valuePos_4 4), Nat.ceil_le.2 ?_⟩
  · linarith [Nat.ceil_lt_add_one (h.valuePos_4 4).le, h.oneBound_7 (i := 4) (by norm_num)]
  · exact ((h.powLePowOfLeOneInvPosLe (Nat.zero_le 4)).trans_eq lamIdentity_3).trans h.low.2.2.2

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl.RealDepData.LamLowDepData
