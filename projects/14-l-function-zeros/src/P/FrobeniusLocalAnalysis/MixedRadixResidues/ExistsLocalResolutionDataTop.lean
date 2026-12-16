module
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.SubmoduleExpIdentity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace IsGaloisNeZeroTheory_3

private theorem notNonemptyIffEqEmptySumEmptyLe_3 (E : LocalResolutionData L) : (7 : ℝ) ≤ E.sc.Y := by
  have hNeInProof : E.sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := E.sc.ω.expLeAdd
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P, hP⟩ := hNeInProof
  obtain ⟨-, h2⟩ := E.sc.existsComputableEffectiveCase P hP
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast E.sc.ω.naturalInProof P hP
  exact h7.trans h2

private theorem cardBound_293 (E : LocalResolutionData L) (hE : E.SubringLamCondition 7) :
    (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) ≤ E.sc.T := by
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.hZBound
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.one_lt.le
  have hP0 : (0 : ℝ) < (E.P : ℝ) := lt_of_lt_of_le one_pos hP1
  have htop : ((E.top : ℕ) : ℝ) = (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by simp [LocalResolutionData.top]
  rw [htop, Real.log_pow]
  have hLogLeS : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos hP0 _) E.pow_le
  have hCardEqBy_3 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos hZ0).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hPowEqPowMul_3 : E.Z ≤ E.Z ^ 6 := by
    calc E.Z = E.Z ^ 1 := (pow_one _).symm
      _ ≤ E.Z ^ 6 := pow_le_pow_right₀ hZ1 (by norm_num)
  calc (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ))
        = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := by
        apply mul_le_mul hceil (hLogLeS.trans hCardEqBy_3) _ (by positivity)
        exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hP1)
    _ ≤ E.Z ^ 7 := by
        nlinarith [mul_nonneg (sub_nonneg.2 hPowEqPowMul_3) (by linarith : (0 : ℝ) ≤ E.Z - 1),
          mul_nonneg hZ0.le (by linarith [E.hZBound] : (0 : ℝ) ≤ E.Z - 2)]
    _ ≤ E.sc.T := hE.2.1

private theorem sqrtBound_63 (E : LocalResolutionData L) : (E.υ : ℝ) ≤ 1 + 2 * Real.sqrt E.Z := by
  have hP1 : (1 : ℝ) < (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.one_lt
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have hValueNonneg_30 : 1 ≤ Real.log (E.P : ℝ) := by
    rw [Real.le_log_iff_exp_le hP0]
    have h5 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.mBound
    have := Real.exp_one_lt_d9
    linarith
  have hpos : (0 : ℝ) < (E.P : ℝ) ^ E.υ := pow_pos hP0 _
  have hle : (E.P : ℝ) ^ E.υ ≤ (E.P : ℝ) * E.sc.lo ^ 2 := E.hPowBound_21
  have hLogEqBy_2 : E.sc.lo ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hle
    linarith
  have differentiableOnEqExp := Real.log_le_log hpos hle
  rw [Real.log_pow, Real.log_mul hP0.ne' hLogEqBy_2, Real.log_pow] at differentiableOnEqExp
  have hs : 0 ≤ Real.sqrt E.Z := Real.sqrt_nonneg _
  have h1 : (E.υ : ℝ) * Real.log (E.P : ℝ) ≤ (1 + 2 * Real.sqrt E.Z) * Real.log (E.P : ℝ) := by
    have := E.hLogLeSqrt_2
    push_cast at differentiableOnEqExp
    nlinarith
  exact le_of_mul_le_mul_right h1 (by linarith)


theorem topBound_3 : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ m r : ℕ, (m : ℝ) ≤ E.Z → (r : ℝ) ≤ E.Z ^ 3 →
    E.NumberFieldCloseLogHeightSetupData m r (topInProof_23 E 2) ∧ E.NumberFieldCloseLogHeightSetupData m r (topInProof_23 E 3) ∧ E.NumberFieldCloseLogHeightSetupData m r E.top ∧
      E.P ^ r ∣ topInProof_23 E 2 ∧ E.P ^ r ∣ topInProof_23 E 3 ∧ E.P ^ r ∣ E.top ∧
      topInProof_23 E 3 * E.Υ ≤ topInProof_23 E 2 ∧ topInProof_23 E 2 * E.Υ ≤ E.top ∧ topInProof_23 E 2 ≤ E.top ∧
      topInProof_23 E 3 ≤ E.top ∧ r ≤ ⌈E.Z ^ 5⌉₊ := by
  refine ⟨7, fun E hE m r hm hr => ?_⟩
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZBound_4 : (100 : ℝ) ≤ E.Z := E.hZBound
  have hP1 : (1 : ℝ) < (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.one_lt
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have hSumMemRange : 1 ≤ E.P := E.p.1.P.prop.one_lt.le
  have hValueNonneg_30 : 1 ≤ Real.log (E.P : ℝ) := by
    rw [Real.le_log_iff_exp_le hP0]
    have h5 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.mBound
    have := Real.exp_one_lt_d9
    linarith
  set N := ⌈E.Z ^ 5⌉₊ with hN
  have hNZ : E.Z ^ 5 ≤ (N : ℝ) := Nat.le_ceil _
  have hs0 : 0 ≤ Real.sqrt E.Z := Real.sqrt_nonneg _
  have hss : Real.sqrt E.Z * Real.sqrt E.Z = E.Z := Real.mul_self_sqrt (by linarith)
  have hs1 : 1 ≤ Real.sqrt E.Z := by nlinarith
  have hsZ : Real.sqrt E.Z ≤ E.Z := by nlinarith
  have hArithmeticIdentity := sqrtBound_63 E
  have hZ2 : (15 : ℝ) ≤ E.Z ^ 2 := by nlinarith
  have hPowEqLeTrans_7 : E.Z ^ 3 = E.Z * E.Z ^ 2 := by ring
  have hPowEqPowLePowRight_6 : E.Z ^ 5 = E.Z ^ 3 * E.Z ^ 2 := by ring
  have hPowIdentity_519 : 15 * E.Z ≤ E.Z ^ 3 := by nlinarith
  have hSubringEqMulLeMulOfNonnegLeft : E.Z ^ 2 ≤ E.Z ^ 3 := by nlinarith
  have hPowEqMulLeMulOfNonnegLeft_13 : E.Z ^ 3 * 15 ≤ E.Z ^ 5 := by rw [hPowEqPowLePowRight_6]; exact mul_le_mul_of_nonneg_left hZ2 (by positivity)
  have hColIdentityIdentity_3 : E.Z ^ 2 + 10 * E.Z + 5 ≤ E.Z ^ 5 := by nlinarith
  have hPowIdentity_640 : 2 * E.Z ^ 3 ≤ E.Z ^ 5 := by nlinarith
  have hIntegrableOnIdentity_3 : (r : ℝ) + 5 * (E.υ : ℝ) + 5 ≤ (N : ℝ) := by nlinarith
  have hexpImpl : r + 5 * E.υ + 5 ≤ N := by exact_mod_cast hIntegrableOnIdentity_3
  have hOneBound_29 : ((E.Υ : ℕ) : ℝ) = (E.P : ℝ) ^ E.υ := by simp [LocalResolutionData.Υ]
  have hsdImpl : ∀ j, ((IsGaloisNeZeroTheory_3.topInProof_23 E j : ℕ) : ℝ) = (E.P : ℝ) ^ (N - j * E.υ) := fun j => by
    simp [IsGaloisNeZeroTheory_3.topInProof_23, hN]
  have htop : E.top = E.P ^ N := rfl
  have hPowEqPowLtOne := notNonemptyIffEqEmptySumEmptyLe_3 E
  have hLogIdentity_207 : Real.log E.sc.Y ≤ Real.sqrt E.Z := E.hLogLeSqrt
  have hSubgroupZModEqSubmodule : E.sc.Y ^ m * ((E.Υ : ℕ) : ℝ) ^ 2 ≤ (E.P : ℝ) ^ (N - 3 * E.υ) := by
    rw [hOneBound_29, ← Real.log_le_log_iff (mul_pos (pow_pos (by linarith) _) (pow_pos (pow_pos hP0 _) _)) (pow_pos hP0 _),
      Real.log_mul (pow_pos (by linarith) _).ne' (pow_pos (pow_pos hP0 _) _).ne']
    simp only [Real.log_pow]
    rw [Nat.cast_sub (by omega)]
    push_cast
    have hLLeY : 0 ≤ Real.log E.sc.Y := Real.log_nonneg (by linarith)
    have hMBound_7 : (m : ℝ) * Real.log E.sc.Y ≤ E.Z * Real.sqrt E.Z :=
      mul_le_mul hm hLogIdentity_207 hLLeY (by linarith)
    have hLogIdentity_230 : (E.υ : ℝ) * Real.log (E.P : ℝ) ≤ (1 + 2 * Real.sqrt E.Z) * Real.log (E.P : ℝ) :=
      mul_le_mul_of_nonneg_right hArithmeticIdentity (by linarith)
    have hkeyImpl : E.Z * Real.sqrt E.Z + 5 + 10 * Real.sqrt E.Z ≤ (N : ℝ) := by nlinarith
    have hk2Impl : (E.Z * Real.sqrt E.Z + 5 + 10 * Real.sqrt E.Z) * Real.log (E.P : ℝ) ≤ N * Real.log (E.P : ℝ) :=
      mul_le_mul_of_nonneg_right hkeyImpl (by linarith)
    have hk3 : E.Z * Real.sqrt E.Z ≤ E.Z * Real.sqrt E.Z * Real.log (E.P : ℝ) :=
      le_mul_of_one_le_right (by positivity) hValueNonneg_30
    nlinarith
  have hTopIdentity_46 : ∀ j, 2 ≤ j → j ≤ 3 → E.NumberFieldCloseLogHeightSetupData m r (IsGaloisNeZeroTheory_3.topInProof_23 E j) := fun j hj2 hj3Impl => by
    have hMulEqMulLeMulRight_3 : j * E.υ ≤ 3 * E.υ := Nat.mul_le_mul_right _ hj3Impl
    have hMulEqMulLeMulRight_4 : 2 * E.υ ≤ j * E.υ := Nat.mul_le_mul_right _ hj2
    refine ⟨?_, ?_, Or.inl ?_⟩
    · rw [hsdImpl j]
      refine hSubgroupZModEqSubmodule.trans (pow_le_pow_right₀ hP1.le (by omega))
    · change E.P ^ r * (E.P ^ E.υ) ^ 2 ≤ E.P ^ (N - j * E.υ)
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right hSumMemRange (by omega)
    · change E.P ^ (N - j * E.υ) * E.P ^ E.υ ≤ E.P ^ N
      rw [← pow_add]
      exact Nat.pow_le_pow_right hSumMemRange (by omega)
  have hValuationEqValuationLeOne : IsGaloisNeZeroTheory_3.topInProof_23 E 3 ≤ E.top := Nat.pow_le_pow_right hSumMemRange (by omega)
  have hEquivEqBy : IsGaloisNeZeroTheory_3.topInProof_23 E 2 ≤ E.top := Nat.pow_le_pow_right hSumMemRange (by omega)
  have frameInProof_2 : E.NumberFieldCloseLogHeightSetupData m r (IsGaloisNeZeroTheory_3.topInProof_23 E 3) := hTopIdentity_46 3 (by norm_num) le_rfl
  have hS2 : E.NumberFieldCloseLogHeightSetupData m r (IsGaloisNeZeroTheory_3.topInProof_23 E 2) := hTopIdentity_46 2 le_rfl (by norm_num)
  have hST : E.NumberFieldCloseLogHeightSetupData m r E.top := by
    refine ⟨?_, ?_, Or.inr rfl⟩
    · exact frameInProof_2.1.trans (by exact_mod_cast hValuationEqValuationLeOne)
    · exact frameInProof_2.2.1.trans hValuationEqValuationLeOne
  refine ⟨hS2, frameInProof_2, hST, pow_dvd_pow _ (by omega), pow_dvd_pow _ (by omega), pow_dvd_pow _ (by omega), ?_, ?_, hEquivEqBy,
    hValuationEqValuationLeOne, by omega⟩
  · change E.P ^ (N - 3 * E.υ) * E.P ^ E.υ ≤ E.P ^ (N - 2 * E.υ)
    rw [← pow_add]
    exact Nat.pow_le_pow_right hSumMemRange (by omega)
  · change E.P ^ (N - 2 * E.υ) * E.P ^ E.υ ≤ E.P ^ N
    rw [← pow_add]
    exact Nat.pow_le_pow_right hSumMemRange (by omega)

theorem existsLocalResolutionDataTop : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ (m r q q' : ℕ) (a : MeasurableBddAboveCarrier L), E.MatrixPosCardBitsData m a q →
    E.NumberFieldCloseLogHeightSetupData m r q' → q' ≤ E.top → E.MatrixPosCardBitsData m a q' := by
  refine ⟨7, fun E hE m r q q' a hSubalgebraIdentity_5 hPosIdentity hle => ?_⟩
  obtain ⟨h1, h2, h3, h4, -, -⟩ := hSubalgebraIdentity_5
  have hPowEqPowLtOne := notNonemptyIffEqEmptySumEmptyLe_3 E
  have hLocalResolutionDataIdentity_4 : ((E.Υ : ℕ) : ℝ) = (E.P : ℝ) ^ E.υ := by simp [LocalResolutionData.Υ]
  have hOneLeIffNeZeroIdentity : (1 : ℝ) ≤ ((E.Υ : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hlo : E.sc.lo ≤ ((E.Υ : ℕ) : ℝ) ^ 2 := by
    rcases le_total E.sc.lo 1 with hl | hl
    · nlinarith
    · have hsq : E.sc.lo ^ 2 ≤ (E.P : ℝ) ^ E.υ := E.hPowBound_9
      rw [← hLocalResolutionDataIdentity_4] at hsq
      nlinarith
  have hPowEqOneLePow_52 : (1 : ℝ) ≤ E.sc.Y ^ m := one_le_pow₀ (by linarith)
  have hq' : (0 : ℝ) < q' := by
    have := hPosIdentity.1
    nlinarith
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left hlo (by linarith)).trans hPosIdentity.1
  · refine (mul_le_mul_of_nonneg_left (Real.log_le_log hq' (show (q' : ℝ) ≤ ((E.top : ℕ) : ℝ) by exact_mod_cast hle)) (Nat.cast_nonneg _)).trans ?_
    exact cardBound_293 E hE

end IsGaloisNeZeroTheory_3

end ArtinLSeries.LocalResolutionData

end
