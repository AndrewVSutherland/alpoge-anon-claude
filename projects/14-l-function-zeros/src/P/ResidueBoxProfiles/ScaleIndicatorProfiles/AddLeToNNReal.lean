module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.BoxMap
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.LeTransPushNeg

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.ToNNRealEqZeroHPosTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl ArtinLSeries.IndicatorProfiles

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

theorem expStrictBound_5 (hh : 0 < h) (hη : 0 < η) {μ : ℝ} (hμ : 0 < μ) :
    h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  have formHeightInProof_9 : 0 < μ / h := div_pos hμ hh
  set x := Real.log (μ / h) / η with hx
  constructor
  · have h1 : (((⌈x⌉ - 1 : ℤ) : ℝ)) < x := by
      push_cast; linarith [Int.ceil_lt_add_one x]
    have h2 : (((⌈x⌉ - 1 : ℤ) : ℝ)) * η < Real.log (μ / h) := by
      rw [hx] at h1; exact (lt_div_iff₀ hη).mp h1
    have h3 : Real.exp ((((⌈x⌉ - 1 : ℤ) : ℝ)) * η) < μ / h :=
      calc Real.exp ((((⌈x⌉ - 1 : ℤ) : ℝ)) * η) < Real.exp (Real.log (μ / h)) :=
          Real.exp_lt_exp.mpr h2
        _ = μ / h := Real.exp_log formHeightInProof_9
    rw [lt_div_iff₀ hh, mul_comm] at h3
    exact h3
  · have h1 : x ≤ (((⌈x⌉ - 1 : ℤ) : ℝ)) + 1 := by push_cast; linarith [Int.le_ceil x]
    have h2 : Real.log (μ / h) ≤ ((((⌈x⌉ - 1 : ℤ) : ℝ)) + 1) * η := by
      rw [hx] at h1; exact (div_le_iff₀ hη).mp h1
    have h3 : μ / h ≤ Real.exp (((((⌈x⌉ - 1 : ℤ) : ℝ)) + 1) * η) :=
      calc μ / h = Real.exp (Real.log (μ / h)) := (Real.exp_log formHeightInProof_9).symm
        _ ≤ _ := Real.exp_le_exp.mpr h2
    rw [div_le_iff₀ hh, mul_comm] at h3
    exact h3

theorem notMemOfPredEqNotLe (hN : PowBoundAddBoundLamSqLeData h η β r k₀) {k : ℤ} {μ : ℝ}
    (hk : h * Real.exp (k * η) < μ)
    (hμ : μ ∉ artinLSeries_5 (artinLSeriesCutOutInWeight_3 h)) : ¬ ExpCondition_10 h η β k := by
  rintro ⟨h1, -⟩
  simp only [artinLSeries_5, Set.mem_ofPred_eq, not_le] at hμ
  have hh := hN.h_pos
  have hβ := hN.hLe_12
  unfold artinLSeriesCutOutInWeight_3 at h1 hμ
  norm_num at hμ
  nlinarith

theorem mulBoundInProof_71 (hN : PowBoundAddBoundLamSqLeData h η β r k₀) {l : ℕ} (hl : l ≤ artinLSeriesCutOutInWeight β r) {μ b₁ b₂ : ℝ}
    (hb : b₁ ≤ b₂) :
    maxMin_4 h β r b₁ (r * b₁) l μ ≤ maxMin_4 h β r b₂ (r * b₂) l μ := by
  have ha : 0 < artinLSeriesCutOutInWeight_3 h := by unfold artinLSeriesCutOutInWeight_3; linarith [hN.h_pos]
  have hρ : (0 : ℝ) < artinLSeriesCutOutInWeight_2 β r := by
    have := hN.hOneLeR; unfold artinLSeriesCutOutInWeight_2; positivity
  unfold maxMin_4
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hab : artinLSeriesCutOutInWeight_3 h * b₁ ≤ artinLSeriesCutOutInWeight_3 h * b₂ := mul_le_mul_of_nonneg_left hb ha.le
  have hm1 : min (artinLSeriesCutOutInWeight_3 h * b₁) μ ≤ min (artinLSeriesCutOutInWeight_3 h * b₂) μ := min_le_min_right _ hab
  have hm2Impl : min (artinLSeriesCutOutInWeight_3 h * b₂) μ ≤ min (artinLSeriesCutOutInWeight_3 h * b₁) μ + (artinLSeriesCutOutInWeight_3 h * b₂ - artinLSeriesCutOutInWeight_3 h * b₁) := by
    rcases le_total (artinLSeriesCutOutInWeight_3 h * b₁) μ with h' | h'
    · rw [min_eq_left h']; linarith [min_le_left (artinLSeriesCutOutInWeight_3 h * b₂) μ]
    · rw [min_eq_right h']; linarith [min_le_right (artinLSeriesCutOutInWeight_3 h * b₂) μ]
  have hg : |max 0 (6 * min (artinLSeriesCutOutInWeight_3 h * b₂) μ - 3 * artinLSeriesCutOutInWeight_3 h * b₂ - 2 * μ) -
      max 0 (6 * min (artinLSeriesCutOutInWeight_3 h * b₁) μ - 3 * artinLSeriesCutOutInWeight_3 h * b₁ - 2 * μ)| ≤
        3 * (artinLSeriesCutOutInWeight_3 h * b₂ - artinLSeriesCutOutInWeight_3 h * b₁) := by
    rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
    refine (abs_max_sub_max_le_abs _ _ (0 : ℝ)).trans ?_
    rw [abs_le]; constructor <;> linarith
  have hl' : (l : ℝ) ≤ artinLSeriesCutOutInWeight β r := by exact_mod_cast hl
  have hs : |(artinLSeriesCutOutInWeight β r : ℝ) / 2 - l| ≤ artinLSeriesCutOutInWeight β r / 2 := by
    rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have hp : -(3 * (artinLSeriesCutOutInWeight_3 h * b₂ - artinLSeriesCutOutInWeight_3 h * b₁) * ((artinLSeriesCutOutInWeight β r : ℝ) / 2)) ≤
      (max 0 (6 * min (artinLSeriesCutOutInWeight_3 h * b₂) μ - 3 * artinLSeriesCutOutInWeight_3 h * b₂ - 2 * μ) -
        max 0 (6 * min (artinLSeriesCutOutInWeight_3 h * b₁) μ - 3 * artinLSeriesCutOutInWeight_3 h * b₁ - 2 * μ)) *
        ((artinLSeriesCutOutInWeight β r : ℝ) / 2 - l) := by
    refine le_trans ?_ (neg_abs_le _)
    rw [abs_mul, neg_le_neg_iff]
    exact mul_le_mul hg hs (abs_nonneg _) (by linarith)
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hδ : 0 ≤ 3 * artinLSeriesCutOutInWeight_3 h * r * (b₂ - b₁) :=
    mul_nonneg (mul_nonneg (by linarith) hr) (by linarith)
  nlinarith

theorem mulLeOne_5 (hN : PowBoundAddBoundLamSqLeData h η β r k₀) {l : ℕ} (hl : l ≤ artinLSeriesCutOutInWeight β r) {μ b : ℝ} (hμ : 0 ≤ μ)
    (hb0Impl : 0 ≤ b) (hb1 : b ≤ 1) : maxMin_4 h β r b (r * b) l μ ≤ 1 := by
  have ha : 0 < artinLSeriesCutOutInWeight_3 h := by unfold artinLSeriesCutOutInWeight_3; linarith [hN.h_pos]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.hOneLeR
  have hρ : ((artinLSeriesCutOutInWeight_2 β r : ℕ) : ℝ) = artinLSeriesCutOutInWeight β r + 2 * r := by unfold artinLSeriesCutOutInWeight_2; push_cast; ring
  have hw : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r := Nat.cast_nonneg _
  have kInProof : (0 : ℝ) < artinLSeriesCutOutInWeight_2 β r := by rw [hρ]; positivity
  unfold maxMin_4
  rw [div_le_one (by positivity)]
  have hg0 : 0 ≤ max 0 (6 * min (artinLSeriesCutOutInWeight_3 h * b) μ - 3 * artinLSeriesCutOutInWeight_3 h * b - 2 * μ) := le_max_left _ _
  have hg : max 0 (6 * min (artinLSeriesCutOutInWeight_3 h * b) μ - 3 * artinLSeriesCutOutInWeight_3 h * b - 2 * μ) ≤ 3 * artinLSeriesCutOutInWeight_3 h * b := by
    apply max_le (by positivity)
    linarith [min_le_left (artinLSeriesCutOutInWeight_3 h * b) μ]
  have hl' : (l : ℝ) ≤ artinLSeriesCutOutInWeight β r := by exact_mod_cast hl
  have hs : (artinLSeriesCutOutInWeight β r : ℝ) / 2 - l ≤ artinLSeriesCutOutInWeight β r / 2 := by
    linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have hp : max 0 (6 * min (artinLSeriesCutOutInWeight_3 h * b) μ - 3 * artinLSeriesCutOutInWeight_3 h * b - 2 * μ) * ((artinLSeriesCutOutInWeight β r : ℝ) / 2 - l) ≤
      3 * artinLSeriesCutOutInWeight_3 h * b * ((artinLSeriesCutOutInWeight β r : ℝ) / 2) := by
    calc _ ≤ max 0 (6 * min (artinLSeriesCutOutInWeight_3 h * b) μ - 3 * artinLSeriesCutOutInWeight_3 h * b - 2 * μ) * ((artinLSeriesCutOutInWeight β r : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hs hg0
      _ ≤ _ := mul_le_mul_of_nonneg_right hg (by positivity)
  rw [hρ]
  have h1 : artinLSeriesCutOutInWeight_3 h * b * ((r : ℝ) + artinLSeriesCutOutInWeight β r) ≤ artinLSeriesCutOutInWeight_3 h * ((r : ℝ) + artinLSeriesCutOutInWeight β r) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  nlinarith

theorem oneBound_51 (i j : ℕ) (k : ℤ) : RampProfiles.logbPrimeSmul r η k₀ i j k ≤ 1 := by
  unfold RampProfiles.logbPrimeSmul RampProfiles.subringIdentity
  split_ifs
  · rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  all_goals simp

theorem addBound_370 (i j : ℕ) (k : ℤ) :
    RampProfiles.logbPrimeSmul r η k₀ i (j + 1) k ≤ RampProfiles.logbPrimeSmul r η k₀ i j k := by
  unfold RampProfiles.logbPrimeSmul RampProfiles.subringIdentity
  split_ifs
  · apply Real.toNNReal_le_toNNReal
    have : ((i : ℝ) + j) / r ≤ ((i : ℝ) + (j + 1 : ℕ)) / r :=
      div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg _)
    linarith
  all_goals first | exact le_rfl | exact zero_le | (exfalso; omega)

theorem valueEqZero_371 {i j : ℕ} (hr : 1 ≤ r) (hj : r ≤ j) (k : ℤ) :
    RampProfiles.logbPrimeSmul r η k₀ i j k = 0 := by
  unfold RampProfiles.logbPrimeSmul RampProfiles.subringIdentity
  split_ifs
  · rw [Real.toNNReal_eq_zero]
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    have : (1 : ℝ) ≤ ((i : ℝ) + j) / r := by
      rw [le_div_iff₀ hr0]
      have : (r : ℝ) ≤ j := by exact_mod_cast hj
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    linarith
  all_goals first | rfl | (exfalso; omega)

theorem addBound_554 (hN : PowBoundAddBoundLamSqLeData h η β r k₀) (i : ℕ) {l : ℕ} (hl : l ≤ artinLSeriesCutOutInWeight β r) (j : ℕ)
    (k : ℤ) : PpImpl h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) l (j + 1) k ≤
      PpImpl h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) l j k := by
  unfold PpImpl
  split_ifs
  · unfold matrixInProof_201
    apply Real.toNNReal_le_toNNReal
    simp only [NNReal.coe_mul, NNReal.coe_natCast]
    exact mulBoundInProof_71 hN hl (NNReal.coe_le_coe.mpr (addBound_370 i j k))
  all_goals first | exact le_rfl | exact zero_le | (exfalso; omega)

theorem toNNRealBound_13 (hN : PowBoundAddBoundLamSqLeData h η β r k₀) (i : ℕ) {l : ℕ} (hl : l ≤ artinLSeriesCutOutInWeight β r) (j : ℕ)
    (k : ℤ) :
    PpImpl h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) l j k ≤
      1 + Real.toNNReal ((2 - 4 / 5 * β) * artinLSeriesCutOutInWeight β r / (3 * artinLSeriesCutOutInWeight_2 β r)) := by
  unfold PpImpl
  split_ifs
  · unfold matrixInProof_201
    refine le_trans ?_ le_self_add
    rw [Real.toNNReal_le_one]
    simp only [NNReal.coe_mul, NNReal.coe_natCast]
    exact mulLeOne_5 hN hl (by unfold measureUnitAddTorus; exact (mul_pos hN.h_pos (Real.exp_pos _)).le)
      (NNReal.coe_nonneg _) (by exact_mod_cast oneBound_51 i j k)
  · exact le_add_self
  all_goals exact zero_le

theorem valueEqZero_1326 (hN : PowBoundAddBoundLamSqLeData h η β r k₀) (i l : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    PpImpl h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) l j k = 0 := by
  unfold PpImpl
  split_ifs
  · unfold matrixInProof_201
    simp only [valueEqZero_371 hN.hOneLeR hj, mul_zero, NNReal.coe_zero, Real.toNNReal_eq_zero]
    have hμ : 0 < measureUnitAddTorus h η k := mul_pos hN.h_pos (Real.exp_pos _)
    unfold maxMin_4
    simp only [mul_zero, min_eq_left hμ.le]
    rw [max_eq_left (by linarith : 0 - 0 - 2 * measureUnitAddTorus h η k ≤ 0)]
    simp
  all_goals first | rfl | (exfalso; omega)

theorem measurableOfApply_3 (P : MatrixInProof) (j : ℕ) : Measurable (P.of_applyInProof h η j) := by
  unfold MatrixInProof.of_applyInProof
  refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
  exact (measurable_of_countable fun z : ℤ => P j (z - 1)).comp
    ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η).ceil

theorem ofApplyLeENNReal {P : MatrixInProof} {B : ℝ≥0} (hP : ∀ j k, P j k ≤ B) (j : ℕ) (μ : ℝ) :
    P.of_applyInProof h η j μ ≤ B := by
  unfold MatrixInProof.of_applyInProof
  split_ifs
  · exact hP _ _
  · exact zero_le

theorem ofApplyBound_3 {P : MatrixInProof} (hP : ∀ j k, P (j + 1) k ≤ P j k) (j : ℕ) (μ : ℝ) :
    P.of_applyInProof h η (j + 1) μ ≤ P.of_applyInProof h η j μ := by
  unfold MatrixInProof.of_applyInProof
  split_ifs
  · exact hP _ _
  · exact le_rfl

theorem ofApplyEqZero_3 {P : MatrixInProof} {j : ℕ} (hP : ∀ k, P j k = 0) : P.of_applyInProof h η j = 0 := by
  funext μ
  unfold MatrixInProof.of_applyInProof
  split_ifs
  · exact hP _
  · rfl

theorem toNNRealOfApply_2 (hN : PowBoundAddBoundLamSqLeData h η β r k₀) {n : ℕ} (hrn : r ≤ n) (i : ℕ) :
    ProjectiveLineCones.MeasurableConditionCondition (r := artinLSeriesCutOutInWeight β r) n fun l j μ => (Real.toNNReal (3 * artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) * (PpImpl h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) l).of_applyInProof h η j μ +
        (if j < r then (expLog_3 h η k₀).indicator (fun _ => Real.toNNReal (30 * artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * η)) μ else 0)) := by
  intro l
  have hl : (l : ℕ) ≤ artinLSeriesCutOutInWeight β r := Nat.lt_succ_iff.mp l.is_lt
  have hIcoInclusion : MeasurableSet (expLog_3 h η k₀) :=
    (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)
  refine ⟨fun j => ?_, ⟨Real.toNNReal (3 * artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) *
      (1 + Real.toNNReal ((2 - 4 / 5 * β) * artinLSeriesCutOutInWeight β r / (3 * artinLSeriesCutOutInWeight_2 β r))) +
      Real.toNNReal (30 * artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * η), fun j μ => ?_⟩, fun j μ => ?_, fun m hm => ?_⟩
  · refine (measurable_const.mul (measurableOfApply_3 _ j)).add ?_
    by_cases hj : j < r
    · simp only [hj, ↓reduceIte]
      exact measurable_const.indicator hIcoInclusion
    · simp only [hj, ↓reduceIte]
      exact measurable_const
  · refine add_le_add (mul_le_mul_of_nonneg_left
      (ofApplyLeENNReal (fun j k => toNNRealBound_13 hN i hl j k) j μ) zero_le) ?_
    split_ifs
    · exact Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le)
    · exact zero_le
  · refine add_le_add (mul_le_mul_of_nonneg_left
      (ofApplyBound_3 (fun j k => addBound_554 hN i hl j k) j μ) zero_le) ?_
    split_ifs <;> first | exact le_rfl | exact zero_le | (exfalso; omega)
  · funext μ
    have hm' : r ≤ m := hrn.trans hm
    simp [ofApplyEqZero_3 (fun k => valueEqZero_1326 hN i l hm' k), Nat.not_lt.mpr hm']

theorem toNNRealIdentity_25 (hN : PowBoundAddBoundLamSqLeData h η β r k₀) (i : ℕ) (l : Fin (artinLSeriesCutOutInWeight β r + 1)) (j : ℕ) {μ : ℝ}
    (hμ : μ ∉ artinLSeries_5 (artinLSeriesCutOutInWeight_3 h)) : (Real.toNNReal (3 * artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) * (PpImpl h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) l).of_applyInProof h η j μ +
        (if j < r then (expLog_3 h η k₀).indicator (fun _ => Real.toNNReal (30 * artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * η)) μ else 0)) = (Real.toNNReal (3 * artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) * (PpImpl h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) (0 : Fin (artinLSeriesCutOutInWeight β r + 1))).of_applyInProof h η j μ +
        (if j < r then (expLog_3 h η k₀).indicator (fun _ => Real.toNNReal (30 * artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * η)) μ else 0)) := by
  have hst : (PpImpl h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) l).of_applyInProof h η j μ =
      (PpImpl h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) ((0 : Fin (artinLSeriesCutOutInWeight β r + 1)) : ℕ)).of_applyInProof h η j μ := by
    unfold MatrixInProof.of_applyInProof
    split_ifs with h0
    · have hni := notMemOfPredEqNotLe hN (expStrictBound_5 hN.h_pos hN.hValuePos_2 h0).1 hμ
      unfold PpImpl
      simp only [hni, ↓reduceIte]
    · rfl
  rw [hst]

theorem addLeToNNReal (hN : PowBoundAddBoundLamSqLeData h η β r k₀) (i j : ℕ) {μ : ℝ} (hμ : μ ∉ artinLSeries_5 (artinLSeriesCutOutInWeight_3 h)) (hj : j < r)
    (hc : (countablePolynomial h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i)).of_applyInProof h η 0 μ ≠ 0) :
    3 * artinLSeriesCutOutInWeight_3 h * ((2 * r : ℝ) + artinLSeriesCutOutInWeight β r / 2) + μ * artinLSeriesCutOutInWeight β r / 2 ≤
      (((Real.toNNReal (3 * artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) * (PpImpl h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) (0 : Fin (artinLSeriesCutOutInWeight β r + 1))).of_applyInProof h η j μ +
        (if j < r then (expLog_3 h η k₀).indicator (fun _ => Real.toNNReal (30 * artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * η)) μ else 0)) : ℝ≥0) : ℝ) := by
  have hh := hN.h_pos
  have hβ := hN.hLe_12
  have filterInProof_54 := hN.hValuePos
  have hμ0 : 0 < μ := by
    by_contra h0
    apply hc
    unfold MatrixInProof.of_applyInProof
    simp only [h0, ↓reduceIte]
  obtain ⟨hlo, hhi⟩ := expStrictBound_5 hh hN.hValuePos_2 hμ0
  have hni := notMemOfPredEqNotLe hN hlo hμ
  have hw : RangeSubmoduleCondition η k₀ (⌈Real.log (μ / h) / η⌉ - 1) := by
    by_contra hw
    apply hc
    unfold MatrixInProof.of_applyInProof
    simp only [hμ0, ↓reduceIte]
    unfold countablePolynomial
    simp only [hni, hw, ↓reduceIte]
  have hmem : μ ∈ expLog_3 h η k₀ := by
    obtain ⟨hk1Impl, hk2Impl⟩ := hw
    refine ⟨lt_of_le_of_lt ?_ hlo, hhi.trans ?_⟩
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hk1Impl) hN.hValuePos_2.le)) hh.le
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right ?_ hN.hValuePos_2.le)) hh.le
      have := Int.add_one_le_iff.mpr hk2Impl
      exact_mod_cast this
  have hst :
      (PpImpl h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) ((0 : Fin (artinLSeriesCutOutInWeight β r + 1)) : ℕ)).of_applyInProof h η j μ =
      Real.toNNReal ((2 - 4 / 5 * β) * artinLSeriesCutOutInWeight β r / (3 * artinLSeriesCutOutInWeight_2 β r)) := by
    unfold MatrixInProof.of_applyInProof
    simp only [hμ0, ↓reduceIte]
    unfold PpImpl
    simp only [hni, hw, hj, ↓reduceIte]
  rw [hst, Set.indicator_of_mem hmem]
  simp only [hj, ↓reduceIte]
  have ha : 0 < artinLSeriesCutOutInWeight_3 h := by unfold artinLSeriesCutOutInWeight_3; linarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.hOneLeR
  have hw0 : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r := Nat.cast_nonneg _
  have kInProof : (0 : ℝ) < artinLSeriesCutOutInWeight_2 β r := by unfold artinLSeriesCutOutInWeight_2; push_cast; positivity
  rw [NNReal.coe_add, NNReal.coe_mul,
    Real.coe_toNNReal _ (mul_pos (mul_pos (by norm_num) ha) kInProof).le,
    Real.coe_toNNReal _ (div_nonneg (mul_nonneg (by linarith) hw0) (by positivity)),
    Real.coe_toNNReal _ (mul_pos (mul_pos (mul_pos (by norm_num) ha) kInProof) hN.hValuePos_2).le]
  have e1 : 3 * artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ) * ((2 - 4 / 5 * β) * artinLSeriesCutOutInWeight β r / (3 * artinLSeriesCutOutInWeight_2 β r)) =
      artinLSeriesCutOutInWeight_3 h * (2 - 4 / 5 * β) * artinLSeriesCutOutInWeight β r := by
    field_simp
  rw [e1]
  have hr' : (1200 : ℝ) * r ≤ artinLSeriesCutOutInWeight β r := by
    have h1 : 60 * (r : ℝ) / β ≤ artinLSeriesCutOutInWeight β r := Nat.le_ceil _
    have h2 : 1200 * (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ filterInProof_54]
      nlinarith
    linarith
  have hμ' : μ < 19 / 25 * artinLSeriesCutOutInWeight_3 h := by
    simp only [artinLSeries_5, Set.mem_ofPred_eq, not_le] at hμ
    norm_num at hμ
    linarith
  have H1 : μ * artinLSeriesCutOutInWeight β r ≤ 19 / 25 * artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight β r := mul_le_mul_of_nonneg_right hμ'.le hw0
  have H2 : artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight β r * β ≤ artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight β r * (1 / 20) :=
    mul_le_mul_of_nonneg_left hβ (mul_nonneg ha.le hw0)
  have H3Impl : artinLSeriesCutOutInWeight_3 h * (1200 * r) ≤ artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight β r := mul_le_mul_of_nonneg_left hr' ha.le
  have CharZeroIsAlgClosedCondition_2 : 0 ≤ 30 * artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * η :=
    (mul_pos (mul_pos (mul_pos (by norm_num) ha) kInProof) hN.hValuePos_2).le
  have PolynomialIsAlgebraicCondition : 0 ≤ artinLSeriesCutOutInWeight_3 h * r := mul_nonneg ha.le (by linarith)
  nlinarith

end ArtinLSeries.CutOutInWeightImpl.ToNNRealEqZeroHPosTheory
