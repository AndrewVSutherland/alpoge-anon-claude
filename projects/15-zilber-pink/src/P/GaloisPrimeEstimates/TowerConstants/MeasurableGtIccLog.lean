module
public import P.GaloisPrimeEstimates.TowerConstants.TopLeMGe

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane

open ZeroFreeHalfPlane.DepTauCardDepData

theorem valuePos_145 (B : ℕ) : 0 < memIcc_3 B := by
  unfold memIcc_3
  positivity

theorem oneBound_166 (B : ℕ) : 1 ≤ memIcc_3 B := by
  unfold memIcc_3
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem unfoldDivLeIffLe {B : ℕ} (hB : 2 ≤ B) : memIcc_3 B ≤ 7 / 3 := by
  unfold memIcc_3
  have h2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem valuePos_107 (B : ℕ) : 0 < memIcc_2 B := by
  unfold memIcc_2
  positivity

theorem addIdentity_386 (B : ℕ) : memIcc_3 B * (1 / (2 * ((B : ℝ) + 5))) = memIcc_2 B := by
  unfold memIcc_3 memIcc_2
  rw [div_mul_div_comm, mul_one, div_eq_div_iff (by positivity) (by positivity)]
  ring

theorem unfoldLt_4 (B₁ : ℕ) : (0 : ℝ) < memIcc B₁ := by
  unfold memIcc
  positivity

theorem valuePos_122 (m : ℕ) {wd r : ℝ} (hWLeD : 0 < wd) (hr : 0 < r) {B : ℕ} (hB : 1 ≤ B) :
    0 < topLe_2 m wd r B := by
  unfold topLe_2
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  exact div_pos (mul_pos (mul_pos (mul_pos (valuePos_145 B) (unfoldLt_4 _)) hr) hWLeD) (by positivity)

theorem mulIdentity_683 (m : ℕ) {wd r : ℝ} (hWLeD : 0 < wd) (hr : 0 < r) {B : ℕ} (hB : 1 ≤ B)
    (μ : ℝ) :
    memIcc_3 B * (2 * μ / topLe_2 m wd r B) = 4 * B * (μ / (r * wd)) / memIcc (mGe m) := by
  unfold topLe_2
  have hg := (valuePos_145 B).ne'
  have hW := (unfoldLt_4 (mGe m)).ne'
  have hB' : (B : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem pairIdentityIdentity_4 (γ e : ℝ) (N : ℕ) : MaxLeMaxAntitoneTheory.pairIdentity_3 (max γ 0) e N = MaxLeMaxAntitoneTheory.pairIdentity_3 γ e N := by
  unfold MaxLeMaxAntitoneTheory.pairIdentity_3
  rw [show MaxLeMaxAntitoneTheory.aevalIdentity_4 (max γ 0) e = MaxLeMaxAntitoneTheory.aevalIdentity_4 γ e from funext (aevalIdentityIdentity_58 γ e)]

theorem pairIdentityIdentity_5 (γ : ℝ) (B N i : ℕ) :
    memIcc_3 B * MaxLeMaxAntitoneTheory.pairIdentity_3 γ (1 / (2 * ((B : ℝ) + 5))) N i = MaxLeMaxAntitoneTheory.pairIdentity_3 (memIcc_3 B * γ) (memIcc_2 B) N i := by
  rw [← addIdentity_386 B, pairIdentityIdentity_3 (valuePos_145 B)]
  simp only [Pi.smul_apply, smul_eq_mul]

theorem logNonneg_47 (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * memIcc_2 B) :=
  mul_nonneg (Real.log_nonneg (by have : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
                                  linarith))
    (by linarith [valuePos_107 B])

theorem lamBound_48 (k : ℕ) (lam μ : ℝ) : minLam k lam μ ≤ 1 - 2 * μ / lam := by
  unfold minLam
  have := min_le_left 1 (μ * k / lam)
  linarith

theorem iccLogLeMul (m k : ℕ) {wd r : ℝ} (hWLeD : 0 < wd) (hr : 0 < r) (μ : ℝ) (i : ℕ) :
    iccLog m k wd r μ i ≤ iccLog_2 (mGe m) (μ / (r * wd)) i := by
  unfold iccLog iccLog_2
  apply Finset.sum_le_sum
  intro B hB
  have hB1 : 1 ≤ B := le_trans (by norm_num) (Finset.mem_Icc.1 hB).1
  rw [mul_assoc, pairIdentityIdentity_5]
  apply mul_le_mul_of_nonneg_left _ (logNonneg_47 B)
  apply monotoneGtPairIdentity _ _ _ i
  unfold maxInProof_47
  apply le_max_of_le_left
  have h1 := mul_le_mul_of_nonneg_left (lamBound_48 k (topLe_2 m wd r B) μ) (valuePos_145 B).le
  rw [mul_sub, mul_one, mulIdentity_683 m hWLeD hr hB1] at h1
  exact h1

theorem iccLogEqMul {m k : ℕ} {wd r j₀ μ : ℝ} (hWLeD : 0 < wd) (hr : 0 < r) (hr2Impl : r ≤ 2)
    (hk : 2 * ((m : ℝ) * wd) ≤ k * j₀) (hμ : j₀ ≤ μ) (i : ℕ) :
    iccLog m k wd r μ i = iccLog_2 (mGe m) (μ / (r * wd)) i := by
  unfold iccLog iccLog_2
  apply Finset.sum_congr rfl
  intro B hB
  have hB2 : 2 ≤ B := (Finset.mem_Icc.1 hB).1
  have hB1 : 1 ≤ B := le_trans (by norm_num) hB2
  have hMatrixBound_2 : B ≤ mGe m := (Finset.mem_Icc.1 hB).2
  have hlam := valuePos_122 m hWLeD hr hB1
  have hW : (memIcc (mGe m) : ℝ) ≤ m := by
    have h3 : 1 ≤ m / 4 := by unfold mGe at hMatrixBound_2; omega
    have : memIcc (mGe m) ≤ m := by
      unfold memIcc mGe
      have := Nat.mul_div_le m 4
      omega
    exact_mod_cast this
  have hlev : topLe_2 m wd r B ≤ μ * k := by
    have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB2
    have hg := unfoldDivLeIffLe hB2
    have hg0 := (valuePos_145 B).le
    have h1 : topLe_2 m wd r B ≤ 2 * ((m : ℝ) * wd) := by
      unfold topLe_2
      rw [div_le_iff₀ (by positivity)]
      have hPolynomialGtAlgebraMap : (0 : ℝ) ≤ memIcc (mGe m) := (unfoldLt_4 _).le
      have e1 : memIcc_3 B * memIcc (mGe m) ≤ 7 / 3 * m :=
        mul_le_mul hg hW hPolynomialGtAlgebraMap (by norm_num)
      have e2 : memIcc_3 B * memIcc (mGe m) * r ≤ 7 / 3 * m * 2 :=
        mul_le_mul e1 hr2Impl hr.le (by positivity)
      have e3Impl := mul_le_mul_of_nonneg_right e2 hWLeD.le
      have hmw : 0 ≤ (m : ℝ) * wd := by positivity
      have e4 := mul_le_mul_of_nonneg_left hB' hmw
      linarith
    have h2 : (k : ℝ) * j₀ ≤ k * μ := mul_le_mul_of_nonneg_left hμ (by positivity)
    linarith
  have hminImpl : min 1 (μ * k / topLe_2 m wd r B) = 1 :=
    min_eq_left ((one_le_div hlam).2 hlev)
  have hMulBound_31 : max (memIcc_3 B * minLam k (topLe_2 m wd r B) μ) 0 =
      maxInProof_47 (mGe m) B (μ / (r * wd)) := by
    unfold maxInProof_47 minLam
    rw [hminImpl]
    congr 1
    rw [show 2 * (1 : ℝ) - 1 - 2 * μ / topLe_2 m wd r B = 1 - 2 * μ / topLe_2 m wd r B by ring, mul_sub,
      mul_one, mulIdentity_683 m hWLeD hr hB1]
  rw [mul_assoc, pairIdentityIdentity_5, ← pairIdentityIdentity_4, hMulBound_31]

theorem iccLogEqZero {m k : ℕ} {wd r μ : ℝ} (hWLeD : 0 < wd) (hr : 0 < r) (hk : 1 ≤ k)
    (hμ : μ ≤ r * wd / (2 * k)) (i : ℕ) : iccLog m k wd r μ i = 0 := by
  unfold iccLog
  apply Finset.sum_eq_zero
  intro B hB
  have hB2 : 2 ≤ B := (Finset.mem_Icc.1 hB).1
  have hB1 : 1 ≤ B := le_trans (by norm_num) hB2
  have hMatrixBound_2 : B ≤ mGe m := (Finset.mem_Icc.1 hB).2
  have hlam := valuePos_122 m hWLeD hr hB1
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlev : 2 * (r * wd) ≤ topLe_2 m wd r B := by
    unfold topLe_2
    have hB' : (0 : ℝ) < B := by positivity
    rw [le_div_iff₀ (by positivity)]
    have hW : 4 * ((B : ℝ) + 1) ≤ memIcc (mGe m) := by
      unfold memIcc
      have : (B : ℝ) ≤ mGe m := by exact_mod_cast hMatrixBound_2
      push_cast
      linarith
    have hg := oneBound_166 B
    have hrw : 0 < r * wd := mul_pos hr hWLeD
    have e1 : 4 * ((B : ℝ) + 1) ≤ memIcc_3 B * memIcc (mGe m) := by
      nlinarith [(unfoldLt_4 (mGe m)).le]
    nlinarith
  have hneg : minLam k (topLe_2 m wd r B) μ ≤ 0 := by
    unfold minLam
    have hm1 := min_le_right 1 (μ * k / topLe_2 m wd r B)
    rcases le_or_gt μ 0 with h0 | h0
    · have e1 : μ * k / topLe_2 m wd r B ≤ μ / topLe_2 m wd r B := by
        apply div_le_div_of_nonneg_right _ hlam.le
        nlinarith
      have e2 : μ / topLe_2 m wd r B ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 hlam.le
      have e3Impl : 2 * μ / topLe_2 m wd r B = 2 * (μ / topLe_2 m wd r B) := by ring
      linarith
    · have e1 : μ * k ≤ r * wd / 2 := by
        have hkInProof : (0 : ℝ) < k := by linarith
        rw [le_div_iff₀ (by positivity), mul_comm] at hμ
        nlinarith
      have e2 : μ * k / topLe_2 m wd r B ≤ 1 / 4 := by
        rw [div_le_iff₀ hlam]
        linarith
      have e3Impl : 0 ≤ 2 * μ / topLe_2 m wd r B := div_nonneg (by linarith) hlam.le
      linarith
  have hle : memIcc_3 B * minLam k (topLe_2 m wd r B) μ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (valuePos_145 B).le hneg
  rw [mul_assoc, pairIdentityIdentity_5, pairIdentityEqZero_3 hle (valuePos_107 B).le]
  simp

theorem iccLogNonneg (m k : ℕ) (wd r μ : ℝ) (i : ℕ) : 0 ≤ iccLog m k wd r μ i := by
  unfold iccLog
  apply Finset.sum_nonneg
  intro B _
  exact mul_nonneg (mul_nonneg (logNonneg_47 B) (valuePos_145 B).le) (pairIdentityNonneg_2 _ _ _ i)

theorem antitoneIccLog (m k : ℕ) (wd r μ : ℝ) : Antitone (iccLog m k wd r μ) := by
  intro i j hij
  unfold iccLog
  apply Finset.sum_le_sum
  intro B _
  exact mul_le_mul_of_nonneg_left (antitonePairIdentity_2 _ _ _ hij) (mul_nonneg (logNonneg_47 B) (valuePos_145 B).le)

theorem measurableGtIccLog (m k : ℕ) (wd r : ℝ) (i : ℕ) : Measurable fun μ : ℝ => iccLog m k wd r μ i := by
  unfold iccLog
  apply Continuous.measurable
  apply continuous_finsetSum
  intro B _
  apply continuous_const.mul
  apply (continuousGtPairIdentity _ _ _).comp
  unfold minLam
  fun_prop

end ZeroFreeHalfPlane
