module

public import P.ResidueConePoints.GaloisConjugateShifts.Slice
public import P.ResidueConePoints.GaloisConjugateShifts.JSlice

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.HbEqJTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.GaloisConjugateShifts ArtinLSeries.GaloisConjugateShifts.JMinLeMinTheory

section ElimRowCondition

variable {N k M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ}

theorem sumEqMatrix_2 {r : ℕ} (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    artinLSeries_7 (n := k) f h η r h β i j μ = matrixOfApply_2 (n := k) f h η β.1 j μ +
      ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ProjectiveLineCones.matrixZMod r i).toNNReal * matrixOfApply f h η β j μ := rfl

theorem matrixOfApply_6 (t : Fin N) (j : ℕ) (μ : ℝ) :
    matrixOfApply_2 (n := k) f h η t j μ = ∑ k' : Fin k, MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 fun K => f t K - k') h η j μ := by
  simp [matrixOfApply_2, Finset.sum_apply]

theorem matrixBound_260 (g : ℤ → ℕ) {j' j : ℕ} (hjj : j' ≤ j) (μ : ℝ) :
    MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 g) h η j μ ≤ MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 g) h η j' μ := by
  unfold MatrixInProof.of_applyInProof MatrixInProof.matrixInProof_42
  split_ifs <;> first | exact le_rfl | (exfalso; omega) | norm_num

theorem matrixLeOne_8 (g : ℤ → ℕ) (j : ℕ) (μ : ℝ) : MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 g) h η j μ ≤ 1 := by
  unfold MatrixInProof.of_applyInProof MatrixInProof.matrixInProof_42
  split_ifs <;> simp

theorem addLeAddSumLeSum {r : ℕ} (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) {j' j : ℕ} (hjj : j' ≤ j) (μ : ℝ) :
    artinLSeries_7 (n := k) f h η r h β i j μ ≤ artinLSeries_7 (n := k) f h η r h β i j' μ := by
  rw [sumEqMatrix_2, sumEqMatrix_2, matrixOfApply_6, matrixOfApply_6]
  exact add_le_add (Finset.sum_le_sum fun k' _ => matrixBound_260 _ hjj μ)
    (mul_le_mul_of_nonneg_left (matrixBound_260 _ hjj μ) (by positivity))

theorem valueNeZero_82 (hIcoInclusion : ∀ t, ArtinLSeriesCondition_3 β₀ η k (f t)) {r : ℕ} (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {j : ℕ} {μ : ℝ} (hNeInProof : artinLSeries_7 (n := k) f h η r h β i j μ ≠ 0) :
    0 < μ ∧ j < k ∧ 0 ≤ logInProof_8 h η μ ∧ (logInProof_8 h η μ + 1) * η ≤ β₀ := by
  by_cases hμ : 0 < μ
  · by_cases hj : j < f β.1 (logInProof_8 h η μ)
    · have hw := hIcoInclusion β.1
      have hf : f β.1 (logInProof_8 h η μ) ≠ 0 := by omega
      exact ⟨hμ, lt_of_lt_of_le hj (hw.1 _), (hw.2 _ hf).1, (hw.2 _ hf).2⟩
    · exfalso
      apply hNeInProof
      have hz : ∀ c : ℕ, ¬ j < f β.1 (logInProof_8 h η μ) - c := fun c hc => hj (lt_of_lt_of_le hc (Nat.sub_le _ _))
      rw [sumEqMatrix_2, matrixOfApply_6]
      simp only [matrixOfApply, matrixEqLog_3 hμ, MatrixInProof.matrixInProof_42, hz, if_false, Finset.sum_const_zero, mul_zero, add_zero]
  · exfalso
    apply hNeInProof
    rw [sumEqMatrix_2, matrixOfApply_6]
    simp [MatrixInProof.of_applyInProof, hμ, matrixOfApply]

theorem evalIdentity_460 (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h) (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k)
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) {D : ℕ} (derivationAlgebraicClosure : η ≤ 1 / D) (j : ℕ) {μ μ' : ℝ}
    (hμ : 0 < μ) (hμ' : 0 < μ') (hK : logInProof_8 h η μ' = logInProof_8 h η μ) (hK0 : 0 ≤ logInProof_8 h η μ)
    (logInProof_169 : (logInProof_8 h η μ + 1) * η ≤ β₀) :
    |(D : ℝ) * (artinLSeries_7 (n := k) f h η r h β i j μ' : ℝ) / (64 * k) - D * (artinLSeries_7 (n := k) f h η r h β i j μ : ℝ) / (64 * k)| ≤ 3 / 5 := by
  have hk0Impl : (0 : ℝ) < k := by exact_mod_cast hk
  have evalIdentity_74 : matrixOfApply_2 (n := k) f h η β.1 j μ' = matrixOfApply_2 (n := k) f h η β.1 j μ := by
    rw [matrixOfApply_6, matrixOfApply_6]
    simp only [matrixEqLog_3 hμ, matrixEqLog_3 hμ', hK]
  have hb_eq : matrixOfApply f h η β j μ' = matrixOfApply f h η β j μ := by
    simp only [matrixOfApply, matrixEqLog_3 hμ, matrixEqLog_3 hμ', hK]
  have hb0Impl : (0 : ℝ) ≤ (matrixOfApply f h η β j μ : ℝ) := NNReal.coe_nonneg _
  have hb1 : (matrixOfApply f h η β j μ : ℝ) ≤ 1 := by exact_mod_cast matrixLeOne_8 _ j μ
  have hdiff : (artinLSeries_7 (n := k) f h η r h β i j μ' : ℝ) - artinLSeries_7 (n := k) f h η r h β i j μ =
      ((((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * ProjectiveLineCones.matrixZMod r i).toNNReal : ℝ) -
        (((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ProjectiveLineCones.matrixZMod r i).toNNReal : ℝ)) * (matrixOfApply f h η β j μ : ℝ) := by
    rw [sumEqMatrix_2, sumEqMatrix_2, evalIdentity_74, hb_eq]
    push_cast
    ring
  have hmem := expStrictBound_12 hh hη hμ
  have hmemImpl := expStrictBound_12 hh hη hμ'
  rw [hK] at hmemImpl
  have hLogIdentity_165 : (0 : ℝ) ≤ (logInProof_8 h η μ : ℝ) := by exact_mod_cast hK0
  have hExpEqBy_16 : |μ' - μ| ≤ h * Real.exp ((logInProof_8 h η μ + 1) * η) - h * Real.exp (logInProof_8 h η μ * η) := by
    rw [abs_le]
    constructor <;> linarith [hmem.1, hmem.2, hmemImpl.1, hmemImpl.2]
  have hLe_63 : η ≤ β₀ := by nlinarith
  have expInProof_150 : (logInProof_8 h η μ : ℝ) * η ≤ β₀ := by nlinarith
  have he1 : Real.exp η - 1 ≤ 2 * η := by
    have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_le]; constructor <;> linarith)
    rw [abs_of_pos hη] at this
    exact (le_abs_self _).trans this
  have hExpEqBy_88 : Real.exp β₀ ≤ 1 + 2 * β₀ := by
    have := Real.abs_exp_sub_one_le (x := β₀) (by rw [abs_le]; constructor <;> linarith)
    rw [abs_of_nonneg (show (0 : ℝ) ≤ β₀ by linarith)] at this
    linarith [(le_abs_self (Real.exp β₀ - 1)).trans this]
  have hELeK : Real.exp (logInProof_8 h η μ * η) ≤ Real.exp β₀ := Real.exp_le_exp.2 expInProof_150
  have topInProof_65 : h * Real.exp ((logInProof_8 h η μ + 1) * η) - h * Real.exp (logInProof_8 h η μ * η) ≤
      h * (1 + 2 * β₀) * (2 * η) := by
    have hsplit : Real.exp ((logInProof_8 h η μ + 1) * η) = Real.exp (logInProof_8 h η μ * η) * Real.exp η := by
      rw [← Real.exp_add]; ring_nf
    rw [hsplit]
    have hValueNonneg_21 : 0 ≤ Real.exp η - 1 := by linarith [Real.add_one_le_exp η]
    calc h * (Real.exp (logInProof_8 h η μ * η) * Real.exp η) - h * Real.exp (logInProof_8 h η μ * η)
        = h * Real.exp (logInProof_8 h η μ * η) * (Real.exp η - 1) := by ring
      _ ≤ h * (1 + 2 * β₀) * (2 * η) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hELeK.trans hExpEqBy_88) hh.le) he1 hValueNonneg_21 (by nlinarith)
  have hρ : |ProjectiveLineCones.matrixZMod r i| ≤ (r : ℝ) / 2 := by
    unfold ProjectiveLineCones.matrixZMod
    have hi : (i : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.isLt
    have hi0Impl : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith
  have ha : |((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * ProjectiveLineCones.matrixZMod r i) - ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ProjectiveLineCones.matrixZMod r i)|
      ≤ 2 / (3 * h) * |μ' - μ| * ((r : ℝ) / 2) := by
    have heq : ((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * ProjectiveLineCones.matrixZMod r i) - ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ProjectiveLineCones.matrixZMod r i)
        = -(2 / (3 * h)) * (μ' - μ) * ProjectiveLineCones.matrixZMod r i := by
      field_simp
      ring
    rw [heq, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 / (3 * h))]
    exact mul_le_mul_of_nonneg_left hρ (by positivity)
  have hs : |(artinLSeries_7 (n := k) f h η r h β i j μ' : ℝ) - artinLSeries_7 (n := k) f h η r h β i j μ| ≤ 34 * k * η := by
    rw [hdiff, abs_mul, abs_of_nonneg hb0Impl]
    have hmax : |((((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * ProjectiveLineCones.matrixZMod r i).toNNReal : ℝ) -
        (((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ProjectiveLineCones.matrixZMod r i).toNNReal : ℝ))| ≤
        |((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * ProjectiveLineCones.matrixZMod r i) - ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ProjectiveLineCones.matrixZMod r i)| := by
      rw [Real.coe_toNNReal', Real.coe_toNNReal']
      exact abs_max_sub_max_le_abs _ _ _
    have hvalImpl : 2 / (3 * h) * (h * (1 + 2 * β₀) * (2 * η)) * ((50 * (k : ℝ)) / 2) =
        100 / 3 * (1 + 2 * β₀) * (k * η) := by
      field_simp
      ring
    have hMulEqMulNegOfNegOfPos : 0 ≤ (k : ℝ) * η := by positivity
    calc _ ≤ |((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * ProjectiveLineCones.matrixZMod r i) - ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ProjectiveLineCones.matrixZMod r i)| * 1 :=
          mul_le_mul hmax hb1 hb0Impl (abs_nonneg _)
      _ ≤ 2 / (3 * h) * (h * (1 + 2 * β₀) * (2 * η)) * ((r : ℝ) / 2) := by
          rw [mul_one]
          refine ha.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hExpEqBy_16.trans topInProof_65) (by positivity)) (by positivity))
      _ = 100 / 3 * (1 + 2 * β₀) * (k * η) := by rw [hr]; push_cast; exact hvalImpl
      _ ≤ 34 * k * η := by nlinarith
  have valuationInProof_96 : (D : ℝ) * η ≤ 1 := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · simp [h0]
    · have hD0 : (0 : ℝ) < D := by exact_mod_cast h0
      have := (le_div_iff₀ hD0).1 derivationAlgebraicClosure
      linarith
  have hreImpl : (D : ℝ) * (artinLSeries_7 (n := k) f h η r h β i j μ' : ℝ) / (64 * k) - D * (artinLSeries_7 (n := k) f h η r h β i j μ : ℝ) / (64 * k) =
      (D / (64 * k)) * ((artinLSeries_7 (n := k) f h η r h β i j μ' : ℝ) - artinLSeries_7 (n := k) f h η r h β i j μ) := by ring
  rw [hreImpl, abs_mul, abs_of_nonneg (by positivity)]
  calc (D : ℝ) / (64 * k) * |(artinLSeries_7 (n := k) f h η r h β i j μ' : ℝ) - artinLSeries_7 (n := k) f h η r h β i j μ| ≤ (D : ℝ) / (64 * k) * (34 * k * η) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 34 / 64 * (D * η) := by field_simp
    _ ≤ 3 / 5 := by nlinarith

theorem iocExp_2 (hIcoInclusion : ∀ t, ArtinLSeriesCondition_3 β₀ η k (f t)) (hh : 0 < h) (hη : 0 < η) {r : ℕ}
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) {j : ℕ} {μ : ℝ} (hNeInProof : artinLSeries_7 (n := k) f h η r h β i j μ ≠ 0) :
    j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) := by
  obtain ⟨hμ, hjk, hK0, logInProof_169⟩ := valueNeZero_82 f hIcoInclusion β i hNeInProof
  have hmem := expStrictBound_12 hh hη hμ
  have hLogIdentity_165 : (0 : ℝ) ≤ (logInProof_8 h η μ : ℝ) := by exact_mod_cast hK0
  refine ⟨hjk, ?_, ?_⟩
  · have : h ≤ h * Real.exp (logInProof_8 h η μ * η) :=
      le_mul_of_one_le_right hh.le (Real.one_le_exp (by positivity))
    linarith [hmem.1]
  · exact hmem.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 logInProof_169) hh.le)

theorem matrixOfApply_8 (hIcoInclusion : ∀ t, ArtinLSeriesCondition_3 β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (derivationAlgebraicClosure : η ≤ 1 / D) (n : ℕ) {j : ℕ} (hj : j < n) (μ : ℝ) (α : ℕ) :
    (MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (rangeFilter_8 (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) h η n)) h η j μ = 1 ∧ (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) j μ = 1) ∨
      (MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (rangeFilter_8 (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) h η n)) h η j μ = 0 ∧ ((slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) j μ = 0 ∨ ((α : ℝ) < (D : ℝ) * (artinLSeries_7 (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (artinLSeries_7 (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2))) := by
  classical
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0Impl : (0 : ℝ) < 64 * k := by linarith
  have hanti : ∀ j' j'' μ', j' ≤ j'' → slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α j'' μ' ≤ slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α j' μ' :=
    fun j' j'' μ' hjj => sliceBound hk0Impl α (addLeAddSumLeSum f β i hjj μ')
  have hle : ∀ j' μ', slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α j' μ' ≤ 1 := fun j' μ' => min_le_left _ _
  by_cases hμ : 0 < μ
  · rw [matrixEqLog_3 hμ]
    simp only [MatrixInProof.matrixInProof_42]
    by_cases hlt : j < rangeFilter_8 (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) h η n (logInProof_8 h η μ)
    · left
      refine ⟨if_pos hlt, ?_⟩
      exact (oneIdentity_146 _ hanti hle hj _).1 hlt μ (expStrictBound_12 hh hη hμ).1 (expStrictBound_12 hh hη hμ).2
    · right
      refine ⟨if_neg hlt, ?_⟩
      by_cases hz : (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) j μ = 0
      · exact Or.inl hz
      · right
        have hpos : (α : ℝ) < (D : ℝ) * (artinLSeries_7 (n := k) f h η r h β i j μ : ℝ) / (64 * k) := by
          by_contra hc
          apply hz
          unfold slice
          rw [Real.toNNReal_eq_zero.2 (by linarith)]
          simp
        have hsne : artinLSeries_7 (n := k) f h η r h β i j μ ≠ 0 := by
          intro h0
          rw [h0] at hpos
          simp at hpos
          linarith [(Nat.cast_nonneg α : (0 : ℝ) ≤ α)]
        obtain ⟨-, -, hK0, logInProof_169⟩ := valueNeZero_82 f hIcoInclusion β i hsne
        have hnot : ¬ ∀ μ', h * Real.exp (logInProof_8 h η μ * η) < μ' → μ' ≤ h * Real.exp ((logInProof_8 h η μ + 1) * η) →
            (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) j μ' = 1 := fun hallImpl => hlt ((oneIdentity_146 _ hanti hle hj _).2 hallImpl)
        push_neg at hnot
        obtain ⟨μ', h1, h2, hne1⟩ := hnot
        have hμ' : 0 < μ' := lt_of_le_of_lt (by positivity) h1
        have hK' : logInProof_8 h η μ' = logInProof_8 h η μ := logEqK hh hη h1 h2
        have hx' : (D : ℝ) * (artinLSeries_7 (n := k) f h η r h β i j μ' : ℝ) / (64 * k) < α + 1 := by
          by_contra hc
          apply hne1
          unfold slice
          have h1Impl : (1 : ℝ≥0) ≤ Real.toNNReal ((D : ℝ) * (artinLSeries_7 (n := k) f h η r h β i j μ' : ℝ) / (64 * k) - α) := by
            rw [← Real.toNNReal_one]
            exact Real.toNNReal_le_toNNReal (by linarith)
          exact min_eq_left h1Impl
        have hvImpl := evalIdentity_460 f hβ₀ hh hη hr hk β i derivationAlgebraicClosure j hμ hμ' hK' hK0 logInProof_169
        rw [abs_le] at hvImpl
        exact ⟨hpos, by linarith [hvImpl.1, hvImpl.2]⟩
  · right
    refine ⟨by simp [MatrixInProof.of_applyInProof, hμ], Or.inl ?_⟩
    have hs0 : artinLSeries_7 (n := k) f h η r h β i j μ = 0 := by
      by_contra h0
      exact hμ (valueNeZero_82 f hIcoInclusion β i h0).1
    simp [slice, hs0]

theorem rangeFilterSlice_2 (hIcoInclusion : ∀ t, ArtinLSeriesCondition_3 β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (derivationAlgebraicClosure : η ≤ 1 / D) (n : ℕ) (hknImpl : k ≤ n) (α : ℕ) :
    ArtinLSeriesCondition_3 β₀ η k (rangeFilter_8 (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) h η n) := by
  classical
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0Impl : (0 : ℝ) < 64 * k := by linarith
  have hanti : ∀ j' j'' μ', j' ≤ j'' → slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α j'' μ' ≤ slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α j' μ' :=
    fun j' j'' μ' hjj => sliceBound hk0Impl α (addLeAddSumLeSum f β i hjj μ')
  have hle : ∀ j' μ', slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α j' μ' ≤ 1 := fun j' μ' => min_le_left _ _
  have honeImpl : ∀ (K : ℤ) (j : ℕ), (∀ μ, h * Real.exp (K * η) < μ → μ ≤ h * Real.exp ((K + 1) * η) →
      (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) j μ = 1) → j < k ∧ 0 ≤ K ∧ (K + 1) * η ≤ β₀ := by
    intro K j hP
    have hlt : h * Real.exp (K * η) < h * Real.exp ((K + 1) * η) :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) hh
    have h1 := hP _ hlt le_rfl
    have hNeInProof : artinLSeries_7 (n := k) f h η r h β i j (h * Real.exp ((K + 1) * η)) ≠ 0 := by
      intro h0
      rw [slice, h0] at h1
      simp at h1
      linarith [(Nat.cast_nonneg α : (0 : ℝ) ≤ α)]
    obtain ⟨-, hjk, hK0, logInProof_169⟩ := valueNeZero_82 f hIcoInclusion β i hNeInProof
    rw [logEqK hh hη hlt le_rfl] at hK0 logInProof_169
    exact ⟨hjk, hK0, logInProof_169⟩
  constructor
  · intro K
    unfold rangeFilter_8
    refine (Finset.card_le_card (t := Finset.range k) fun j hj => ?_).trans (Finset.card_range k).le
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact (honeImpl K j hj.2).1
  · intro K hK
    have swapApplyDef : 0 < n := by omega
    have hpos : 0 < rangeFilter_8 (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) h η n K := Nat.pos_of_ne_zero hK
    have hP := (oneIdentity_146 _ hanti hle swapApplyDef K).1 hpos
    exact ⟨(honeImpl K 0 hP).2.1, (honeImpl K 0 hP).2.2⟩

theorem sumMemRange_15 (hIcoInclusion : ∀ t, ArtinLSeriesCondition_3 β₀ η k (f t)) (hh : 0 < h) (hη : 0 < η) {r : ℕ}
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (D : ℕ) (j : ℕ) (μ : ℝ) :
    ∑ α ∈ Finset.range D, (if (α : ℝ) < (D : ℝ) * (artinLSeries_7 (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (artinLSeries_7 (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0) ≤
      2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then 1 else 0) := by
  classical
  by_cases hc : j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀)
  · rw [if_pos hc, Finset.sum_boole, mul_one]
    exact_mod_cast rangeBound_45 _ D
  · rw [if_neg hc, mul_zero]
    refine (Finset.sum_eq_zero fun α _ => if_neg fun hα => hc ?_).le
    have hNeInProof : artinLSeries_7 (n := k) f h η r h β i j μ ≠ 0 := by
      intro h0
      have := hα.1
      rw [h0] at this
      simp at this
      linarith [(Nat.cast_nonneg α : (0 : ℝ) ≤ α)]
    exact iocExp_2 f hIcoInclusion hh hη β i hNeInProof

theorem sumMemRange_8 (hIcoInclusion : ∀ t, ArtinLSeriesCondition_3 β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (derivationAlgebraicClosure : η ≤ 1 / D) (n : ℕ) (hknImpl : k ≤ n) {j : ℕ} (hj : j < n) (μ : ℝ) :
    ∑ α ∈ Finset.range D, (((slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) j μ : ℝ) -
        (MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (rangeFilter_8 (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ)) ^ 2 ≤
      2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then 1 else 0) := by
  classical
  refine le_trans (Finset.sum_le_sum fun α _ => ?_) (sumMemRange_15 f hIcoInclusion hh hη β i D j μ)
  have hS0 : (0 : ℝ) ≤ ((slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) j μ : ℝ) := NNReal.coe_nonneg _
  have hS1 : ((slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) j μ : ℝ) ≤ 1 := by exact_mod_cast (min_le_left _ _ : (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) j μ ≤ 1)
  rcases matrixOfApply_8 f hIcoInclusion hβ₀ hh hη hr hk β i derivationAlgebraicClosure n hj μ α with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
  · rw [h1, h2]
    split_ifs <;> norm_num
  · rw [h1, h2]
    split_ifs <;> norm_num
  · rw [h1, if_pos h2]
    push_cast
    nlinarith

theorem infinitePlaceLeLogHeight (hIcoInclusion : ∀ t, ArtinLSeriesCondition_3 β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (derivationAlgebraicClosure : η ≤ 1 / D) (n : ℕ) (hknImpl : k ≤ n) {j : ℕ} (hj : j < n) (μ : ℝ) :
    ∑ α ∈ Finset.range D, ((slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) j μ : ℝ) ≤
      ∑ α ∈ Finset.range D, (MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (rangeFilter_8 (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) +
        2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then 1 else 0) := by
  classical
  have htermImpl : ∀ α, ((slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) j μ : ℝ) ≤ (MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (rangeFilter_8 (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) + (if (α : ℝ) < (D : ℝ) * (artinLSeries_7 (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (artinLSeries_7 (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0) := by
    intro α
    have hS1 : ((slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) j μ : ℝ) ≤ 1 := by exact_mod_cast (min_le_left _ _ : (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) j μ ≤ 1)
    have hI0 : (0 : ℝ) ≤ (if (α : ℝ) < (D : ℝ) * (artinLSeries_7 (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (artinLSeries_7 (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    rcases matrixOfApply_8 f hIcoInclusion hβ₀ hh hη hr hk β i derivationAlgebraicClosure n hj μ α with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
    · rw [h1, h2]; push_cast; linarith
    · rw [h1, h2]; push_cast; linarith
    · rw [h1, if_pos h2]; push_cast; linarith
  calc ∑ α ∈ Finset.range D, ((slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) j μ : ℝ)
      ≤ ∑ α ∈ Finset.range D, ((MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (rangeFilter_8 (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) + (if (α : ℝ) < (D : ℝ) * (artinLSeries_7 (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (artinLSeries_7 (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0)) := Finset.sum_le_sum fun α _ => htermImpl α
    _ = ∑ α ∈ Finset.range D, (MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (rangeFilter_8 (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) + ∑ α ∈ Finset.range D, (if (α : ℝ) < (D : ℝ) * (artinLSeries_7 (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (artinLSeries_7 (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0) := Finset.sum_add_distrib
    _ ≤ _ := add_le_add le_rfl (sumMemRange_15 f hIcoInclusion hh hη β i D j μ)

end ElimRowCondition

end ArtinLSeries.GaloisConjugateShifts.HbEqJTheory
