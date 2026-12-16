module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.BoxMap

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.AbsMaxSubMaxLeAbsOneLtExpIffTheory

open ArtinLSeries.CutOutInWeightImpl

open Classical

theorem mulIdentity_1246 {h β : ℝ} {r : ℕ} (hh : 0 < h) (b c : ℝ) (l : ℕ) (E : ℝ) :
    maxMin_4 h β r b c l (h * E) = maxMin_4 1 β r b c l E := by
  unfold maxMin_4 artinLSeriesCutOutInWeight_3
  rw [show 7 / 5 * h * b = h * (7 / 5 * 1 * b) by ring, ← mul_min_of_nonneg _ _ hh.le,
    show 6 * (h * min (7 / 5 * 1 * b) E) - 3 * (7 / 5 * h) * b - 2 * (h * E) =
      h * (6 * min (7 / 5 * 1 * b) E - 3 * (7 / 5 * 1) * b - 2 * E) by ring,
    show ∀ X : ℝ, max 0 (h * X) = h * max 0 X from fun X => by
      rw [mul_max_of_nonneg _ _ hh.le, mul_zero]]
  rw [show ∀ X Y Z : ℝ, 3 * (7 / 5 * h) * X + h * Y * Z = h * (3 * (7 / 5 * 1) * X + Y * Z) from
      fun X Y Z => by ring,
    show 3 * (7 / 5 * h) * (artinLSeriesCutOutInWeight_2 β r : ℝ) = h * (3 * (7 / 5 * 1) * artinLSeriesCutOutInWeight_2 β r) by ring,
    mul_div_mul_left _ _ hh.ne']

theorem iffMulOneOneMul {h η β : ℝ} (hh : 0 < h) (k : ℤ) : ExpCondition_10 h η β k ↔ ExpCondition_10 1 η β k := by
  simp only [ExpCondition_10, artinLSeriesCutOutInWeight_3, measureUnitAddTorus, mul_one, one_mul]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩ <;> nlinarith

theorem expPos_4 {h η β : ℝ} (hh : 0 < h) (hη : 0 < η) (hβ' : β ≤ 1 / 20) {k : ℤ}
    (hk : ExpCondition_10 h η β k) :
    0 < k ∧ 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47 ∧ k < logInProof_13 η := by
  rw [iffMulOneOneMul hh] at hk
  simp only [ExpCondition_10, artinLSeriesCutOutInWeight_3, measureUnitAddTorus, one_mul] at hk
  obtain ⟨h1, h2⟩ := hk
  have e1 : (1.33 : ℝ) ≤ Real.exp (k * η) := by norm_num at h1 ⊢; linarith
  have e2 : Real.exp ((k + 1) * η) ≤ 1.47 := by norm_num at h2 ⊢; linarith
  have hk0Impl : 0 < (k : ℝ) * η := by
    rw [← Real.one_lt_exp_iff]
    norm_num at e1; linarith
  have hkInProof : (0 : ℝ) < k := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  refine ⟨by exact_mod_cast hkInProof, e1, e2, ?_⟩
  have hlt : ((k : ℝ) + 1) * η < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    norm_num at e2; linarith
  unfold logInProof_13
  rw [Int.lt_ceil, lt_div_iff₀ hη]
  nlinarith

theorem mulBoundInProof_71 {h β : ℝ} {r : ℕ} (hh : 0 < h) {l : ℕ} (hl : l ≤ artinLSeriesCutOutInWeight β r) (μ : ℝ) {b b' : ℝ}
    (hb : b ≤ b') : maxMin_4 h β r b (r * b) l μ ≤ maxMin_4 h β r b' (r * b') l μ := by
  have ha : 0 < artinLSeriesCutOutInWeight_3 h := by unfold artinLSeriesCutOutInWeight_3; positivity
  unfold maxMin_4
  apply div_le_div_of_nonneg_right _ (by positivity)
  set a := artinLSeriesCutOutInWeight_3 h
  have hab : a * b ≤ a * b' := mul_le_mul_of_nonneg_left hb ha.le
  have hm1 : min (a * b) μ ≤ min (a * b') μ := min_le_min_right _ hab
  have hm2Impl : min (a * b') μ ≤ min (a * b) μ + a * (b' - b) := by
    rcases le_total (a * b) μ with h1 | h1
    · rw [min_eq_left h1]
      exact (min_le_left _ _).trans (by nlinarith)
    · rw [min_eq_right h1, min_eq_right (h1.trans hab)]
      nlinarith
  have hg : |max 0 (6 * min (a * b') μ - 3 * a * b' - 2 * μ) - max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ)|
      ≤ 3 * (a * (b' - b)) := by
    have habs := abs_max_sub_max_le_abs (6 * min (a * b') μ - 3 * a * b' - 2 * μ)
      (6 * min (a * b) μ - 3 * a * b - 2 * μ) (0 : ℝ)
    rw [max_comm _ (0 : ℝ), max_comm _ (0 : ℝ)] at habs
    refine habs.trans ?_
    rw [abs_le]
    constructor <;> nlinarith
  obtain ⟨hg1, hg2⟩ := abs_le.1 hg
  have hl' : (l : ℝ) ≤ artinLSeriesCutOutInWeight β r := by exact_mod_cast hl
  have hd : 0 ≤ a * (b' - b) := mul_nonneg ha.le (sub_nonneg.2 hb)
  set M := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ)
  set M' := max 0 (6 * min (a * b') μ - 3 * a * b' - 2 * μ)
  rcases le_total 0 ((artinLSeriesCutOutInWeight β r : ℝ) / 2 - l) with hs | hs
  · have := mul_nonneg (by linarith : 0 ≤ M' - M + 3 * (a * (b' - b))) hs
    have := mul_nonneg hd (by positivity : (0 : ℝ) ≤ r + l)
    nlinarith
  · have := mul_nonneg (by linarith : 0 ≤ 3 * (a * (b' - b)) - (M' - M)) (neg_nonneg.2 hs)
    have := mul_nonneg hd (by linarith : (0 : ℝ) ≤ r + artinLSeriesCutOutInWeight β r - l + r)
    nlinarith

theorem antitoneGtIdeal {h η β : ℝ} {r : ℕ} (hh : 0 < h) {l : ℕ} (hl : l ≤ artinLSeriesCutOutInWeight β r) (k : ℤ) :
    Antitone fun ν => idealInProof_3 h η β r l ν k := by
  intro ν ν' hνν'
  simp only [idealInProof_3]
  split_ifs with hI
  · apply Real.toNNReal_le_toNNReal
    apply sub_le_sub_right
    apply mulBoundInProof_71 hh hl
    apply max_le_max le_rfl
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_right (by exact_mod_cast hνν') (Nat.cast_nonneg _)
  · exact le_rfl

theorem cexpNonneg {β : ℝ} (hLe_105 : β ≤ 4) (r : ℕ) : 0 ≤ cexpInProof_2 β r := by
  unfold cexpInProof_2
  exact div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity)

theorem idealEqZero_3 {h η β : ℝ} {r : ℕ} (hh : 0 < h) (hLe_105 : β ≤ 4) (l : ℕ) {ν : ℕ} (hν : r ≤ ν)
    (k : ℤ) : idealInProof_3 h η β r l ν k = 0 := by
  simp only [idealInProof_3]
  split_ifs with hI
  · rw [Real.toNNReal_eq_zero]
    have hθ := cexpNonneg hLe_105 r
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr
      have h0 : artinLSeriesCutOutInWeight_2 β 0 = 0 := by simp [artinLSeriesCutOutInWeight_2, artinLSeriesCutOutInWeight]
      simpa [maxMin_4, h0] using hθ
    · have hμ : 0 < measureUnitAddTorus h η k := by unfold measureUnitAddTorus; positivity
      have hb : max 0 (1 - (ν : ℝ) /     r) = 0 := by
        apply max_eq_left
        rw [sub_nonpos, one_le_div (by   exact_mod_cast hr)]
        exact_mod_cast hν
      rw [hb]
      have hz : maxMin_4 h β r 0 (r * 0) l (measureUnitAddTorus h η k) = 0 := by
        unfold maxMin_4
        simp only [mul_zero, zero_div,   add_zero, min_eq_left hμ.le, zero_sub]
        rw [max_eq_left (by linarith)]
        simp
      linarith
  · rfl

theorem idealLeOne_3 {h η β : ℝ} {r : ℕ} (hh : 0 < h) (hCBound_5 : β ≤ 3) (hr : 1 ≤ r)
    (l ν : ℕ) (k : ℤ) : idealInProof_3 h η β r l ν k ≤ 1 := by
  simp only [idealInProof_3]
  split_ifs with hI
  · rw [Real.toNNReal_le_one]
    have ha : 0 < artinLSeriesCutOutInWeight_3 h := by unfold artinLSeriesCutOutInWeight_3; positivity
    have hμ : 0 < measureUnitAddTorus h η k := by unfold measureUnitAddTorus; positivity
    have hABound_4 : measureUnitAddTorus h η k ≤ artinLSeriesCutOutInWeight_3 h * (1 + β) := hI.2
    have hρ : (0 : ℝ) < artinLSeriesCutOutInWeight_2 β r := by
      unfold artinLSeriesCutOutInWeight_2; have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      push_cast; positivity
    set a := artinLSeriesCutOutInWeight_3 h
    set μ := measureUnitAddTorus h η k
    set b := max 0 (1 - (ν : ℝ) / r)
    have hb0Impl : 0 ≤ b := le_max_left _ _
    have hb1 : b ≤ 1 := max_le zero_le_one (by
      have : 0 ≤ (ν : ℝ) / r := by positivity
      linarith)
    have hA : 0 < 3 * a * artinLSeriesCutOutInWeight_2 β r := by positivity
    have hLamMembership_3 : cexpInProof_2 β r * (3 * a * artinLSeriesCutOutInWeight_2 β r) = (2 - β / 2) * artinLSeriesCutOutInWeight β r * a := by
      unfold cexpInProof_2; field_simp
    set M := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ)
    have hM0Impl : 0 ≤ M := le_max_left _ _
    have hMulEqLeSqrtOfSqLe : M ≤ μ := by
      apply max_le hμ.le
      rcases le_total (a * b) μ with h1 | h1
      · rw [min_eq_left h1]; linarith
      · rw [min_eq_right h1]; linarith
    have hAlgebraMapNeZero : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    have hr' : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r := Nat.cast_nonneg _
    have hrrImpl : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have h1 : M * ((artinLSeriesCutOutInWeight β r : ℝ) / 2 - l) ≤ M * ((artinLSeriesCutOutInWeight β r : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hM0Impl
    have h2 : M * ((artinLSeriesCutOutInWeight β r : ℝ) / 2) ≤ μ * ((artinLSeriesCutOutInWeight β r : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hMulEqLeSqrtOfSqLe (by positivity)
    have h3 : μ * ((artinLSeriesCutOutInWeight β r : ℝ) / 2) ≤ a * (1 + β) * ((artinLSeriesCutOutInWeight β r : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hABound_4 (by positivity)
    have h4 : 3 * a * (r * b + artinLSeriesCutOutInWeight β r * b / 2) ≤ 3 * a * (r + artinLSeriesCutOutInWeight β r / 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    have h5 : 0 ≤ (3 - β) * (a * artinLSeriesCutOutInWeight β r) := mul_nonneg (by linarith) (by positivity)
    have h6Impl : 0 ≤ a * r := by positivity
    unfold maxMin_4
    rw [sub_le_iff_le_add, div_le_iff₀ hA, add_mul, hLamMembership_3]
    unfold artinLSeriesCutOutInWeight_2
    push_cast
    nlinarith
  · exact zero_le_one

theorem idealInProof_51 {h η β : ℝ} {r l ν : ℕ} {k : ℤ} (hNeInProof : idealInProof_3 h η β r l ν k ≠ 0) : ExpCondition_10 h η β k := by
  by_contra hI
  exact hNeInProof (by simp [idealInProof_3, hI])

theorem rangeIff_17 {r : ℕ} {p : ℕ → Prop} [DecidablePred p]
    (hdownImpl : ∀ ν ν', ν' ≤ ν → p ν → p ν') (hlt : ∀ ν, p ν → ν < r) (ν : ℕ) :
    p ν ↔ ν < ((Finset.range r).filter p).card := by
  constructor
  · intro hc
    have hsub : Finset.range (ν + 1) ⊆ (Finset.range r).filter p := by
      intro ν' hν'
      rw [Finset.mem_range] at hν'
      have := hdownImpl ν ν' (Nat.lt_succ_iff.1 hν') hc
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (hlt _ this), this⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    omega
  · intro hν
    by_contra hc
    have hsub : (Finset.range r).filter p ⊆ Finset.range ν := by
      intro ν' hν'
      rw [Finset.mem_range]
      by_contra hgeImpl
      exact hc (hdownImpl ν' ν (not_lt.1 hgeImpl) (Finset.mem_filter.1 hν').2)
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    omega


end ArtinLSeries.AbsMaxSubMaxLeAbsOneLtExpIffTheory
