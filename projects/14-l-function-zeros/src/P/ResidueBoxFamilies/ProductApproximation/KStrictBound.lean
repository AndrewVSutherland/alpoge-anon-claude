module
public import P.ResidueBoxFamilies.ProductApproximation.ArtinLSeriesCutOutInWeight

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.PermCondition

open ZeroFreeHalfPlane ArtinLSeries.FilterExpCondition ArtinLSeries.CutOutInWeightImpl

theorem mulIdentity_972 (h η : ℝ) (k : ℤ) : measureUnitAddTorus h η k = h * measureUnitAddTorus 1 η k := by
  simp [measureUnitAddTorus]

theorem mulIdentity_1271 {h : ℝ} (hh : 0 < h) (β : ℝ) (r : ℕ) (b c : ℝ) (l : ℕ) (t : ℝ) :
    maxMin_4 h β r b c l (h * t) = maxMin_4 1 β r b c l t := by
  unfold maxMin_4 artinLSeriesCutOutInWeight_3
  have h1 : min (7 / 5 * h * b) (h * t) = h * min (7 / 5 * 1 * b) t := by
    rw [mul_min_of_nonneg _ _ hh.le]; ring_nf
  have h2 : max 0 (6 * (h * min (7 / 5 * 1 * b) t) - 3 * (7 / 5 * h) * b - 2 * (h * t)) =
      h * max 0 (6 * min (7 / 5 * 1 * b) t - 3 * (7 / 5 * 1) * b - 2 * t) := by
    rw [mul_max_of_nonneg _ _ hh.le]; ring_nf
  rw [h1, h2]
  rcases eq_or_ne ((artinLSeriesCutOutInWeight_2 β r : ℕ) : ℝ) 0 with hρ | hρ
  · simp [hρ]
  · rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero three_ne_zero (mul_ne_zero (by norm_num) hh.ne')) hρ)
      (mul_ne_zero (by norm_num) hρ)]
    ring

theorem iffUnfold_3 {h : ℝ} (hh : 0 < h) (η β : ℝ) (k : ℤ) : ExpCondition_10 h η β k ↔ ExpCondition_10 1 η β k := by
  unfold ExpCondition_10 artinLSeriesCutOutInWeight_3 measureUnitAddTorus
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith

theorem idealIdentity_31 {h : ℝ} (hh : 0 < h) (η β : ℝ) (r l : ℕ) : idealInProof_3 h η β r l = idealInProof_3 1 η β r l := by
  funext ν k
  unfold idealInProof_3
  rw [mulIdentity_972 h η k, mulIdentity_1271 hh]
  by_cases hk : ExpCondition_10 1 η β k
  · simp only [(iffUnfold_3 hh η β k).2 hk, hk, ↓reduceIte]
  · have hk' : ¬ExpCondition_10 h η β k := fun h' => hk ((iffUnfold_3 hh η β k).1 h')
    simp only [hk', hk, ↓reduceIte]

theorem mulBoundInProof_71 {h : ℝ} (hh : 0 < h) (β : ℝ) (r : ℕ) {l : ℕ} (hl : l ≤ artinLSeriesCutOutInWeight β r) {b₁ b₂ : ℝ}
    (hb : b₁ ≤ b₂) (μ : ℝ) :
    maxMin_4 h β r b₁ (r * b₁) l μ ≤ maxMin_4 h β r b₂ (r * b₂) l μ := by
  unfold maxMin_4
  have ha : 0 < artinLSeriesCutOutInWeight_3 h := by unfold artinLSeriesCutOutInWeight_3; positivity
  set a := artinLSeriesCutOutInWeight_3 h
  have hl' : (l : ℝ) ≤ artinLSeriesCutOutInWeight β r := by exact_mod_cast hl
  have hAlgebraMapNeZero : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hd : |(artinLSeriesCutOutInWeight β r : ℝ) / 2 - l| ≤ (artinLSeriesCutOutInWeight β r : ℝ) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hab : a * b₁ ≤ a * b₂ := mul_le_mul_of_nonneg_left hb ha.le
  have m1 : min (a * b₁) μ ≤ min (a * b₂) μ := min_le_min_right _ hab
  have prodEqMul : min (a * b₂) μ ≤ min (a * b₁) μ + (a * b₂ - a * b₁) := by
    rcases min_cases (a * b₁) μ with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;>
      linarith [min_le_left (a * b₂) μ, min_le_right (a * b₂) μ]
  have hg : |(6 * min (a * b₂) μ - 3 * a * b₂ - 2 * μ) - (6 * min (a * b₁) μ - 3 * a * b₁ - 2 * μ)| ≤
      3 * (a * b₂ - a * b₁) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hG : |max 0 (6 * min (a * b₂) μ - 3 * a * b₂ - 2 * μ) - max 0 (6 * min (a * b₁) μ - 3 * a * b₁ - 2 * μ)| ≤
      3 * (a * b₂ - a * b₁) := by
    rw [max_comm 0, max_comm 0]; exact (abs_max_sub_max_le_abs _ _ _).trans hg
  have hP := neg_abs_le ((max 0 (6 * min (a * b₂) μ - 3 * a * b₂ - 2 * μ) -
      max 0 (6 * min (a * b₁) μ - 3 * a * b₁ - 2 * μ)) * ((artinLSeriesCutOutInWeight β r : ℝ) / 2 - l))
  rw [abs_mul] at hP
  have h3 := mul_le_mul hG hd (abs_nonneg _) (by linarith)
  have h0 : 0 ≤ a * r * (b₂ - b₁) := mul_nonneg (mul_nonneg ha.le (Nat.cast_nonneg r)) (by linarith)
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

theorem cexpNonneg {β : ℝ} (hβ : β ≤ 4) (r : ℕ) : 0 ≤ cexpInProof_2 β r := by
  unfold cexpInProof_2
  exact div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity)


theorem mulLeOne_5 {h : ℝ} (hh : 0 < h) (β : ℝ) (r : ℕ) {l : ℕ} (hl : l ≤ artinLSeriesCutOutInWeight β r) {b : ℝ}
    (hb1 : b ≤ 1) (μ : ℝ) : maxMin_4 h β r b (r * b) l μ ≤ 1 := by
  unfold maxMin_4
  have ha : 0 < artinLSeriesCutOutInWeight_3 h := by unfold artinLSeriesCutOutInWeight_3; positivity
  set a := artinLSeriesCutOutInWeight_3 h
  have hl' : (l : ℝ) ≤ artinLSeriesCutOutInWeight β r := by exact_mod_cast hl
  have hAlgebraMapNeZero : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hR0Impl : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hg : 6 * min (a * b) μ - 3 * a * b - 2 * μ ≤ a * b := by
    rcases min_cases (a * b) μ with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
  have hab : a * b ≤ a := mul_le_of_le_one_right ha.le hb1
  have hG : max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) ≤ a :=
    max_le ha.le (hg.trans hab)
  have hG0Impl : 0 ≤ max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) := le_max_left _ _
  have hd : max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) * ((artinLSeriesCutOutInWeight β r : ℝ) / 2 - l) ≤
      a * ((artinLSeriesCutOutInWeight β r : ℝ) / 2) :=
    (mul_le_mul_of_nonneg_left (by linarith) hG0Impl).trans (mul_le_mul_of_nonneg_right hG (by positivity))
  have e1 : a * r * b ≤ a * r := mul_le_of_le_one_right (by positivity) hb1
  have e2 : a * (artinLSeriesCutOutInWeight β r : ℝ) * b ≤ a * artinLSeriesCutOutInWeight β r := mul_le_of_le_one_right (by positivity) hb1
  have hρ : ((artinLSeriesCutOutInWeight_2 β r : ℕ) : ℝ) = artinLSeriesCutOutInWeight β r + 2 * r := by simp [artinLSeriesCutOutInWeight_2]
  apply div_le_one_of_le₀ _ (by positivity)
  rw [hρ]
  nlinarith [mul_nonneg ha.le hR0Impl, mul_nonneg ha.le hr0]

theorem idealLeOne_3 {h : ℝ} (hh : 0 < h) (η : ℝ) {β : ℝ} (hβ : β ≤ 4) (r : ℕ) {l : ℕ} (hl : l ≤ artinLSeriesCutOutInWeight β r)
    (ν : ℕ) (k : ℤ) : idealInProof_3 h η β r l ν k ≤ 1 := by
  unfold idealInProof_3
  split_ifs
  · rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_one]
    have hb1 : max 0 (1 - (ν : ℝ) / r) ≤ 1 :=
      max_le (by norm_num) (sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    have := mulLeOne_5 hh β r hl hb1 (measureUnitAddTorus h η k)
    linarith [cexpNonneg hβ r]
  · exact zero_le_one

theorem antitoneGtIdeal {h : ℝ} (hh : 0 < h) (η β : ℝ) (r : ℕ) {l : ℕ} (hl : l ≤ artinLSeriesCutOutInWeight β r) (k : ℤ) :
    Antitone fun ν => idealInProof_3 h η β r l ν k := by
  intro ν₁ ν₂ hν
  simp only [idealInProof_3]
  split_ifs
  · apply Real.toNNReal_le_toNNReal
    apply sub_le_sub_right
    apply mulBoundInProof_71 hh β r hl
    apply max_le_max le_rfl
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_right (by exact_mod_cast hν) (Nat.cast_nonneg _)
  · exact le_rfl

theorem idealEqZero_3 {h : ℝ} (hh : 0 < h) (η : ℝ) {β : ℝ} (hβ : β ≤ 4) (r l : ℕ) {ν : ℕ} (hν : r ≤ ν)
    (k : ℤ) : idealInProof_3 h η β r l ν k = 0 := by
  unfold idealInProof_3
  split_ifs
  · rw [Real.toNNReal_eq_zero, sub_nonpos]
    have hθ := cexpNonneg hβ r
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have h0 : artinLSeriesCutOutInWeight_2 β 0 = 0 := by simp [artinLSeriesCutOutInWeight_2, artinLSeriesCutOutInWeight]
      simp [maxMin_4, h0, hθ]
    · have hb : max 0 (1 - (ν : ℝ) / r) = 0 := by
        apply max_eq_left
        rw [sub_nonpos, le_div_iff₀ (by exact_mod_cast hr), one_mul]
        exact_mod_cast hν
      rw [hb]
      have hμ : 0 < measureUnitAddTorus h η k := by unfold measureUnitAddTorus; exact mul_pos hh (Real.exp_pos _)
      have hz : maxMin_4 h β r 0 (r * 0) l (measureUnitAddTorus h η k) = 0 := by
        unfold maxMin_4
        rw [mul_zero, mul_zero, mul_zero, min_eq_left hμ.le, max_eq_left (by linarith)]
        simp
      rw [hz]; exact hθ
  · rfl

theorem idealReduceIte {h η β : ℝ} {r l ν : ℕ} {k : ℤ} (hP : idealInProof_3 h η β r l ν k ≠ 0) : ExpCondition_10 h η β k := by
  by_contra hk
  exact hP (by simp only [idealInProof_3, hk, ↓reduceIte])

theorem expBound_133 {η β : ℝ} (hβ : β ≤ 1 / 20) {k : ℤ} (hk : ExpCondition_10 1 η β k) :
    1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47 := by
  obtain ⟨h1, h2⟩ := hk
  simp only [artinLSeriesCutOutInWeight_3, measureUnitAddTorus] at h1 h2
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

theorem kNonneg {η : ℝ} (hη : 0 < η) {k : ℤ} (h1 : 1 < Real.exp (k * η)) : 0 ≤ k := by
  by_contra hk
  rw [not_le] at hk
  have h2 : (k : ℝ) * η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hk.le) hη.le
  have h3 := Real.exp_le_one_iff.mpr h2
  linarith

theorem kStrictBound_3 {η : ℝ} (hη : 0 < η) {k : ℤ} (h2 : Real.exp ((k + 1) * η) < 2) : k < logInProof_13 η := by
  unfold logInProof_13
  have h3 : ((k : ℝ) + 1) * η < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr h2
  have h4 : (k : ℝ) + 1 < Real.log 2 / η := (lt_div_iff₀ hη).mpr h3
  exact Int.lt_ceil.mpr (by linarith)

end ArtinLSeries.CutOutInWeightImpl.PermCondition
