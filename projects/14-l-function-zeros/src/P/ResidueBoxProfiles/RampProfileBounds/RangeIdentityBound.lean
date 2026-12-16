module

public import P.ResidueBoxProfiles.RampProfileBounds.DotProduct
public import P.ResidueBoxProfiles.RampProfileBounds.MulLeMatrix

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.matrixInProof_102.IndicatorApplyEqZeroHPosTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArtinLSeries.CutOutInWeightImpl

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

theorem iffExpMulLeMulOfNonnegLeft (hh : 0 < h) (hη : 0 < η) {μ : ℝ} {k : ℤ}
    (h1 : h * Real.exp (k * η) < μ) (h2 : μ ≤ h * Real.exp ((k + 1) * η)) :
    μ ∈ expLog_3 h η k₀ ↔ RangeSubmoduleCondition η k₀ k := by
  have hexpImpl : ∀ {x y : ℝ}, x ≤ y → h * Real.exp (x * η) ≤ h * Real.exp (y * η) := fun hxy =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxy hη.le)) hh.le
  unfold expLog_3 RangeSubmoduleCondition
  change (_ < μ ∧ μ ≤ _) ↔ _
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨?_, ?_⟩
    · by_contra hk
      have hk' : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast (by omega : k + 1 ≤ k₀)
      linarith [hexpImpl hk']
    · by_contra hk
      have hk' : (logInProof_13 η : ℝ) ≤ k := by exact_mod_cast (by omega : logInProof_13 η ≤ k)
      linarith [hexpImpl hk']
  · rintro ⟨hA, hB⟩
    refine ⟨?_, ?_⟩
    · have : (k₀ : ℝ) ≤ k := by exact_mod_cast hA
      linarith [hexpImpl this]
    · have : (k : ℝ) + 1 ≤ logInProof_13 η := by exact_mod_cast (by omega : k + 1 ≤ logInProof_13 η)
      linarith [hexpImpl this]

theorem oneBound_491 (i j : ℕ) (k : ℤ) : RampProfiles.logbPrimeSmul r η k₀ i j k ≤ 1 := by
  unfold RampProfiles.logbPrimeSmul RampProfiles.subringIdentity
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  split_ifs <;> first
      | exact le_refl _
      | exact zero_le
      | exact zero_le_one
      | exact Real.toNNReal_le_one.mpr (by linarith)

theorem mulBoundInProof_284 (hN : PowBoundAddBoundLamSqLeData h η β r k₀) {b : ℝ} (hb0Impl : 0 ≤ b) (hb1 : b ≤ 1) (l : ℕ) (μ : ℝ) :
    maxMin_4 h β r b (r * b) l μ ≤ 2 / 3 := by
  have ha : 0 < artinLSeriesCutOutInWeight_3 h := by unfold artinLSeriesCutOutInWeight_3; linarith [hN.h_pos]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.hOneLeR
  have hValueNonneg_55 : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r := Nat.cast_nonneg _
  have hρ : (artinLSeriesCutOutInWeight_2 β r : ℝ) = artinLSeriesCutOutInWeight β r + 2 * r := by unfold artinLSeriesCutOutInWeight_2; push_cast; ring
  have hden : 0 < 3 * artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ) := by rw [hρ]; nlinarith
  have hab : 0 ≤ artinLSeriesCutOutInWeight_3 h * b := mul_nonneg ha.le hb0Impl
  have hAlgebraMapNeZero : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  unfold maxMin_4
  set M := max 0 (6 * min (artinLSeriesCutOutInWeight_3 h * b) μ - 3 * artinLSeriesCutOutInWeight_3 h * b - 2 * μ) with hM
  have hM0Impl : 0 ≤ M := le_max_left _ _
  have hMulIdentity_253 : M ≤ artinLSeriesCutOutInWeight_3 h * b :=
    max_le hab (by linarith [min_le_left (artinLSeriesCutOutInWeight_3 h * b) μ, min_le_right (artinLSeriesCutOutInWeight_3 h * b) μ])
  have h1 : M * ((artinLSeriesCutOutInWeight β r : ℝ) / 2 - l) ≤ artinLSeriesCutOutInWeight_3 h * b * ((artinLSeriesCutOutInWeight β r : ℝ) / 2) :=
    calc M * ((artinLSeriesCutOutInWeight β r : ℝ) / 2 - l) ≤ M * ((artinLSeriesCutOutInWeight β r : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hM0Impl
      _ ≤ artinLSeriesCutOutInWeight_3 h * b * ((artinLSeriesCutOutInWeight β r : ℝ) / 2) := mul_le_mul_of_nonneg_right hMulIdentity_253 (by positivity)
  have h2 : artinLSeriesCutOutInWeight_3 h * b * (3 * r + 2 * artinLSeriesCutOutInWeight β r) ≤ artinLSeriesCutOutInWeight_3 h * (3 * r + 2 * artinLSeriesCutOutInWeight β r) := by
    have hb' : artinLSeriesCutOutInWeight_3 h * b ≤ artinLSeriesCutOutInWeight_3 h := by nlinarith
    exact mul_le_mul_of_nonneg_right hb' (by positivity)
  have h3 : 0 ≤ artinLSeriesCutOutInWeight_3 h * r := by positivity
  rw [div_le_iff₀ hden, hρ]
  nlinarith [h1, h2, h3]

theorem leSupMemUnivLe_3 (hN : PowBoundAddBoundLamSqLeData h η β r k₀) (i l j : ℕ) (k : ℤ) :
    ((PpImpl h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) l j k : ℝ≥0) : ℝ) ≤ 1 - 10 * η := by
  have existsCongr : 10 * η ≤ 1 / 200 := by linarith [hN.hLe_3, hN.hLe_12]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.hOneLeR
  have hValueNonneg_55 : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r := Nat.cast_nonneg _
  have hρ : (artinLSeriesCutOutInWeight_2 β r : ℝ) = artinLSeriesCutOutInWeight β r + 2 * r := by unfold artinLSeriesCutOutInWeight_2; push_cast; ring
  have hb1 : (RampProfiles.logbPrimeSmul r η k₀ i j k : ℝ) ≤ 1 := by exact_mod_cast oneBound_491 i j k
  unfold PpImpl
  split_ifs with hI hW hj
  · unfold matrixInProof_201
    rw [Real.coe_toNNReal']
    refine max_le ?_ (by linarith)
    simp only [NNReal.coe_mul, NNReal.coe_natCast]
    linarith [mulBoundInProof_284 hN (NNReal.coe_nonneg (RampProfiles.logbPrimeSmul r η k₀ i j k)) hb1 l (measureUnitAddTorus h η k)]
  · rw [Real.coe_toNNReal']
    refine max_le ?_ (by linarith)
    have hden : 0 < 3 * (artinLSeriesCutOutInWeight_2 β r : ℝ) := by rw [hρ]; linarith
    rw [div_le_iff₀ hden, hρ]
    nlinarith [mul_nonneg hN.hValuePos.le hValueNonneg_55]
  all_goals simp only [NNReal.coe_zero]; linarith

theorem rangeIdentityBound_2 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : PowBoundAddBoundLamSqLeData h η β r k₀) (i : ℕ) (l : Fin (artinLSeriesCutOutInWeight β r + 1)) (j : ℕ)
    (μ : ℝ) : toNNRealOfApply h η β r k₀ i l j μ ≤ ((3 : ℕ) : ℝ≥0) * rangeIdentity_4 h β r * matrixOfApply_4 h η r k₀ j μ := by
  classical
  have hh := hN.h_pos
  have hη := hN.hValuePos_2
  have ha : 0 < artinLSeriesCutOutInWeight_3 h := by unfold artinLSeriesCutOutInWeight_3; linarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.hOneLeR
  have hρ : (artinLSeriesCutOutInWeight_2 β r : ℝ) = artinLSeriesCutOutInWeight β r + 2 * r := by unfold artinLSeriesCutOutInWeight_2; push_cast; ring
  have hDominantModulusEqLtOfLeOfNe : (0 : ℝ) < artinLSeriesCutOutInWeight_2 β r := by rw [hρ]; positivity
  have hMulEqMulNonneg_3 : 0 < artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r := mul_pos ha hDominantModulusEqLtOfLeOfNe
  have hZeroLtIffIdentity_3 : 0 < 3 * artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ) := by nlinarith
  have hMulIdentity_259 : 0 < 30 * artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ) * η := by nlinarith
  have hl : (l : ℕ) ≤ artinLSeriesCutOutInWeight β r := Nat.lt_succ_iff.mp l.isLt
  have hok := logInProof_68 hN i hl
  unfold toNNRealOfApply matrixOfApply_4 MatrixInProof.of_applyInProof
  by_cases hμ : 0 < μ
  · simp only [hμ, if_true]
    set k : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hk
    have hx : Real.log (μ / h) / η * η = Real.log (μ / h) := div_mul_cancel₀ _ hη.ne'
    have hk1Impl : (k : ℝ) < Real.log (μ / h) / η := by
      rw [hk]; push_cast; linarith [Int.ceil_lt_add_one (Real.log (μ / h) / η)]
    have hk2Impl : Real.log (μ / h) / η ≤ (k : ℝ) + 1 := by
      rw [hk]; push_cast; linarith [Int.le_ceil (Real.log (μ / h) / η)]
    have formHeightInProof_9 : 0 < μ / h := div_pos hμ hh
    have h1 : h * Real.exp (k * η) < μ := by
      have hlt : (k : ℝ) * η < Real.log (μ / h) := by rw [← hx]; exact mul_lt_mul_of_pos_right hk1Impl hη
      have he := Real.exp_lt_exp.mpr hlt
      rw [Real.exp_log formHeightInProof_9, lt_div_iff₀ hh] at he
      linarith
    have h2 : μ ≤ h * Real.exp ((k + 1) * η) := by
      have hle : Real.log (μ / h) ≤ ((k : ℝ) + 1) * η := by
        rw [← hx]; exact mul_le_mul_of_nonneg_right hk2Impl hη.le
      have he := Real.exp_le_exp.mpr hle
      rw [Real.exp_log formHeightInProof_9, div_le_iff₀ hh] at he
      linarith
    have hIcoInclusion : μ ∈ expLog_3 h η k₀ ↔ RangeSubmoduleCondition η k₀ k := iffExpMulLeMulOfNonnegLeft hh hη h1 h2
    by_cases hValuationLeOne_2 : j < r ∧ RangeSubmoduleCondition η k₀ k
    · rw [if_pos hValuationLeOne_2, if_pos hValuationLeOne_2.1, Set.indicator_apply, if_pos (hIcoInclusion.2 hValuationLeOne_2.2)]
      have hP := leSupMemUnivLe_3 hN i l j k
      rw [← NNReal.coe_le_coe]
      have hm := mul_le_mul_of_nonneg_left hP hZeroLtIffIdentity_3.le
      have hDivEqMulInvIdentity : (((3 : ℕ) : ℝ≥0) * rangeIdentity_4 h β r : ℝ) = 3 * artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r := by
        unfold rangeIdentity_4
        rw [Real.coe_toNNReal _ hMulEqMulNonneg_3.le]
        push_cast
        ring
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one, mul_one]
      rw [hDivEqMulInvIdentity, Real.coe_toNNReal _ hZeroLtIffIdentity_3.le, Real.coe_toNNReal _ hMulIdentity_259.le]
      nlinarith [hm]
    · have hP0 : PpImpl h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) l j k = 0 := by
        by_contra hNeInProof
        obtain ⟨hk₁, hk₂⟩ := hok.2.2.2 j k hNeInProof
        by_cases hj : j < r
        · exact hValuationLeOne_2 ⟨hj, hk₁, hk₂⟩
        · exact hNeInProof (hok.2.2.1 j k (not_lt.mp hj))
      have hI0 : (if j < r then (expLog_3 h η k₀).indicator
          (fun _ => Real.toNNReal (30 * artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * η)) μ else 0) = 0 := by
        split_ifs with hj
        · rw [Set.indicator_apply, if_neg (fun hm => hValuationLeOne_2 ⟨hj, hIcoInclusion.1 hm⟩)]
        · rfl
      rw [if_neg hValuationLeOne_2, hP0, hI0]
      simp
  · have hI0 : (if j < r then (expLog_3 h η k₀).indicator
        (fun _ => Real.toNNReal (30 * artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * η)) μ else 0) = 0 := by
      split_ifs with hj
      · refine Set.indicator_apply_eq_zero.mpr fun hm => ?_
        have hA : h * Real.exp (k₀ * η) < μ := hm.1
        have := mul_pos hh (Real.exp_pos (k₀ * η))
        exact absurd (this.trans hA) hμ
      · rfl
    simp only [hμ, if_false, hI0]
    simp

end ArtinLSeries.CutOutInWeightImpl.matrixInProof_102.IndicatorApplyEqZeroHPosTheory
