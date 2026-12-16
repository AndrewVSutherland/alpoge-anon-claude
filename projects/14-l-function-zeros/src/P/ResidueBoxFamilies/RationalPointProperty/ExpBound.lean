module

public import P.ResidueBoxFamilies.RationalPointProperty.Matrix2
public import P.ResidueBoxFamilies.RationalPointProperty.SubringIdentityIdentity
public import P.ResidueBoxFamilies.RationalPointProperty.NeZeroMatrixToNNRealData
public import P.ResidueBoxFamilies.RationalPointProperty.SubmoduleLeAdd
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.RationalPointProperty.RestrictLog
public import P.ResidueBoxFamilies.RationalPointProperty.ZModRpowNonneg
public import P.ResidueBoxFamilies.RationalPointProperty.RestrictGtCard
public import P.ResidueBoxFamilies.RationalPointProperty.RestrictLeCard
public import P.ResidueBoxFamilies.OrderReduction.MatrixInProofShift
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoiLeMul


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base.SubringMatrixCondition_2.NatCastCeilEqCeilToNNRealOneTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ResidueFamilyEstimates ArtinLSeries.RampProfiles ArtinLSeries.Filter

private theorem artinLSeriesLog_2 {m : ℕ} (hm : 1 ≤ m) {η : ℝ} (hη : 0 < η) (kl i : ℕ) :
    (ArtinLSeries.RampProfiles.logbPrimeSmul m η (-(kl : ℤ)) i).SubringLamCondition m (-(kl : ℤ)) ⌈Real.log 2 / η⌉ := by
  have hr0 : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hE : (0 : ℤ) ≤ ⌈Real.log 2 / η⌉ :=
    Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNeInProof => ?_⟩
  · have hj' : (j₁ : ℝ) ≤ j₂ := by exact_mod_cast hj
    simp only [ArtinLSeries.RampProfiles.logbPrimeSmul, ArtinLSeries.RampProfiles.subringIdentity]
    split_ifs <;> first
      | exact le_rfl
      | exact zero_le _
      | exact zero_le_one
      | (exfalso; omega)
      | (apply Real.toNNReal_le_toNNReal; gcongr)
      | norm_num
  · simp only [ArtinLSeries.RampProfiles.logbPrimeSmul, ArtinLSeries.RampProfiles.subringIdentity]
    split_ifs <;> first
      | exact zero_le_one
      | exact le_rfl
      | (calc _ ≤ Real.toNNReal 1 := Real.toNNReal_le_toNNReal
                (by have : (0 : ℝ) ≤ ((i : ℝ) + j) / m := by positivity
                    linarith)
            _ = 1 := Real.toNNReal_one)
  · have hJNeR : (m : ℝ) ≤ j := by exact_mod_cast hj
    have hi0Impl : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    simp only [ArtinLSeries.RampProfiles.logbPrimeSmul, ArtinLSeries.RampProfiles.subringIdentity]
    split_ifs <;> first
      | (rw [Real.toNNReal_eq_zero,   sub_nonpos, one_le_div hr0]; linarith)
      | (exfalso; omega)
      | rfl
  · simp only [ArtinLSeries.RampProfiles.logbPrimeSmul] at hNeInProof
    split_ifs at hNeInProof with h1 h2
    all_goals first
      | exact absurd rfl hNeInProof
      | exact ⟨by omega, h1.2⟩
      | exact ⟨h2.1, lt_of_lt_of_le h2.2 hE⟩

private theorem shiftInProof_5 {P : MatrixInProof} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.SubringLamCondition m k₀ k₁) (s : ℤ) :
    (P.shift s).SubringLamCondition m (k₀ + s) (k₁ + s) := by
  refine ⟨fun k => hP.1 (k - s), fun j k => hP.2.1 j (k - s), fun j k hj => hP.2.2.1 j (k - s) hj,
    fun j k hNeInProof => ?_⟩
  have := hP.2.2.2 j (k - s) hNeInProof
  constructor <;> omega

private theorem addLtLog_3 {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) (hε' : ε ≤ 1 / 10) {kl hMap : ℕ}
    (hLogIdentity_7 : hMap = ⌈Real.log 2 / η⌉₊) (existsDenCast : kl = ⌈Real.log ε⁻¹ / η⌉₊) :
    ((kl + hMap : ℕ) : ℝ) * η < Real.log ε⁻¹ + Real.log 2 + 2 * η := by
  have h2 : 0 ≤ Real.log 2 / η := div_nonneg (Real.log_nonneg one_le_two) hη.le
  have hl : 0 ≤ Real.log ε⁻¹ := by
    rw [Real.log_inv]
    exact neg_nonneg.2 (Real.log_nonpos hε.le (by linarith))
  have he : 0 ≤ Real.log ε⁻¹ / η := div_nonneg hl hη.le
  have c1 : (kl : ℝ) < Real.log ε⁻¹ / η + 1 := by rw [existsDenCast]; exact Nat.ceil_lt_add_one he
  have c2 : (hMap : ℝ) < Real.log 2 / η + 1 := by rw [hLogIdentity_7]; exact Nat.ceil_lt_add_one h2
  have d1 := mul_lt_mul_of_pos_right c1 hη
  have d2 := mul_lt_mul_of_pos_right c2 hη
  rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at d1 d2
  push_cast
  rw [add_mul]
  linarith

theorem ofApplyLeLog {h η ε : ℝ} (hh : 0 < h) (hη : 0 < η) (existsCongr : η ≤ 1 / 50) (hε : 0 < ε) (hε' : ε ≤ 1 / 10)
    {m kl hMap : ℕ} (hm : 1 ≤ m) (hLogIdentity_7 : hMap = ⌈Real.log 2 / η⌉₊) (existsDenCast : kl = ⌈Real.log ε⁻¹ / η⌉₊) (i : ℕ) :
    (expMulPos h η hh hη existsCongr kl hMap).LamCondition ((logbPrimeSmul m η (-(kl : ℤ)) i).of_applyInProof h η) ∧
      ZeroFreeHalfPlane.MeasurableCondition m ((logbPrimeSmul m η (-(kl : ℤ)) i).of_applyInProof h η) ∧
      (∀ j μ, (logbPrimeSmul m η (-(kl : ℤ)) i).of_applyInProof h η j μ ≤ 1) ∧
      ∀ n : ℕ, m ≤ n → rangeIoi n ((logbPrimeSmul m η (-(kl : ℤ)) i).of_applyInProof h η) ((logbPrimeSmul m η (-(kl : ℤ)) i).of_applyInProof h η) ≤
        m * (Real.log ε⁻¹ + 2) := by
  have hP : (logbPrimeSmul m η (-(kl : ℤ)) i).SubringLamCondition m (-(kl : ℤ)) ⌈Real.log 2 / η⌉ := artinLSeriesLog_2 hm hη kl i
  have h0 : 0 ≤ Real.log 2 / η := div_nonneg (Real.log_nonneg one_le_two) hη.le
  have hLogIdentity_403 : (⌈Real.log 2 / η⌉ : ℤ) = (hMap : ℤ) := by
    rw [hLogIdentity_7]
    first
      | exact (Int.natCast_ceil_eq_ceil h0).symm
      | exact (Nat.toNNRealLeToNNReal h0).symm
  have hβ : (0 : ℝ) < h * Real.exp (-(kl * η)) := mul_pos hh (Real.exp_pos _)
  have hst : (logbPrimeSmul m η (-(kl : ℤ)) i).of_applyInProof h η =
      ((logbPrimeSmul m η (-(kl : ℤ)) i).shift (kl : ℤ)).of_applyInProof (h * Real.exp (-(kl * η))) η := by
    rw [← MatrixInProof.ofApplyEqShift _ hβ hη (kl : ℤ)]
    congr 1
    rw [mul_assoc, ← Real.exp_add]
    have e0 : -((kl : ℝ) * η) + (((kl : ℤ) : ℝ)) * η = 0 := by push_cast; ring
    rw [e0, Real.exp_zero, mul_one]
  have hsh := shiftInProof_5 hP (kl : ℤ)
  have hSubmoduleGtSubmoduleCard : (expMulPos h η hh hη existsCongr kl hMap).LamCondition ((logbPrimeSmul m η (-(kl : ℤ)) i).of_applyInProof h η) := by
    rw [hst]
    refine MatrixInProof.ofApply_2 hsh (expMulPos h η hh hη existsCongr kl hMap) (by omega) ?_
    show ⌈Real.log 2 / η⌉ + (kl : ℤ) ≤ ((kl + hMap : ℕ) : ℤ)
    rw [hLogIdentity_403]
    push_cast
    omega
  have hIs := MatrixInProof.measurableConditionOfApply hP h η
  have h1 : ∀ j μ, (logbPrimeSmul m η (-(kl : ℤ)) i).of_applyInProof h η j μ ≤ 1 := by
    intro j μ
    unfold MatrixInProof.of_applyInProof
    split_ifs
    · exact hP.2.1 _ _
    · exact zero_le_one
  refine ⟨hSubmoduleGtSubmoduleCard, hIs, h1, fun n hn => ?_⟩
  have htrImpl : rangeIoi n ((logbPrimeSmul m η (-(kl : ℤ)) i).of_applyInProof h η) ((logbPrimeSmul m η (-(kl : ℤ)) i).of_applyInProof h η) =
      rangeIoi m ((logbPrimeSmul m η (-(kl : ℤ)) i).of_applyInProof h η) ((logbPrimeSmul m η (-(kl : ℤ)) i).of_applyInProof h η) := by
    unfold rangeIoi
    symm
    refine Finset.sum_subset (Finset.range_mono hn) fun j _ hj => ?_
    have hj' : m ≤ j := by simpa using hj
    have hz : ∀ μ, (logbPrimeSmul m η (-(kl : ℤ)) i).of_applyInProof h η j μ = 0 := by
      intro μ
      unfold MatrixInProof.of_applyInProof
      split_ifs
      · exact hP.2.2.1 j _ hj'
      · rfl
    simp [hz]
  rw [htrImpl]
  refine (rangeIoiLeMul_2 hSubmoduleGtSubmoduleCard h1 hIs.1).trans ?_
  show (m : ℝ) * (((kl + hMap : ℕ) : ℝ) * η) ≤ m * (Real.log ε⁻¹ + 2)
  have hl := addLtLog_3 hη hε hε' hLogIdentity_7 existsDenCast
  have h2 := Real.log_two_lt_d9
  exact mul_le_mul_of_nonneg_left (by norm_num at h2; linarith) (Nat.cast_nonneg m)

theorem expBound_134 {η ε : ℝ} (hη : 0 < η) (existsCongr : η ≤ 1 / 50) (hε : 0 < ε) (hε' : ε ≤ 1 / 10) {kl hMap : ℕ}
    (hLogIdentity_7 : hMap = ⌈Real.log 2 / η⌉₊) (existsDenCast : kl = ⌈Real.log ε⁻¹ / η⌉₊) :
    Real.exp (((kl + hMap : ℕ) : ℝ) * η) ≤ 3 / ε := by
  have hl := addLtLog_3 hη hε hε' hLogIdentity_7 existsDenCast
  have h32 : 1 - (3 / 2 : ℝ)⁻¹ ≤ Real.log (3 / 2) := Real.one_sub_inv_le_log_of_pos (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at h32
  norm_num at h32
  calc Real.exp (((kl + hMap : ℕ) : ℝ) * η) ≤ Real.exp (Real.log ε⁻¹ + Real.log 3) :=
        Real.exp_le_exp.2 (by linarith)
    _ = 3 / ε := by
        rw [Real.exp_add, Real.exp_log (inv_pos.2 hε), Real.exp_log (by norm_num)]
        ring

end ArtinLSeries.Base.SubringMatrixCondition_2.NatCastCeilEqCeilToNNRealOneTheory
