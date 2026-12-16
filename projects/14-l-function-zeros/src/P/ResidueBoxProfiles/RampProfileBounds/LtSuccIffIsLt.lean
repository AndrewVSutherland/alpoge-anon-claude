module

public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.CexpToNNReal

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.PermCondition

open ArtinLSeries.CutOutInWeightImpl

theorem mulBoundInProof_299 {h β : ℝ} {r : ℕ} (hh : 0 < h) {b b' : ℝ} (hbbImpl : b ≤ b') {l : ℕ}
    (hl : l ≤ artinLSeriesCutOutInWeight β r) (μ : ℝ) :
    maxMin_4 h β r b (r * b) l μ ≤ maxMin_4 h β r b' (r * b') l μ := by
  have ha : 0 < artinLSeriesCutOutInWeight_3 h := by unfold artinLSeriesCutOutInWeight_3; positivity
  have hden : 0 ≤ 3 * artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) ha.le) (Nat.cast_nonneg _)
  unfold maxMin_4
  apply div_le_div_of_nonneg_right _ hden
  have hl' : (l : ℝ) ≤ artinLSeriesCutOutInWeight β r := by exact_mod_cast hl
  have hAlgebraMapNeZero : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set a := artinLSeriesCutOutInWeight_3 h
  set r' := (artinLSeriesCutOutInWeight β r : ℝ)
  have hd : 0 ≤ a * (b' - b) := mul_nonneg ha.le (by linarith)
  have hm1 : min (a * b) μ ≤ min (a * b') μ := min_le_min_right μ (by nlinarith)
  have hm2Impl : min (a * b') μ ≤ min (a * b) μ + a * (b' - b) := by
    rcases le_total (a * b) μ with h1 | h1
    · rw [min_eq_left h1]
      have := min_le_left (a * b') μ
      linarith
    · rw [min_eq_right h1]
      have := min_le_right (a * b') μ
      linarith
  set T := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) with hT
  set T' := max 0 (6 * min (a * b') μ - 3 * a * b' - 2 * μ) with hT'
  have hT0Impl : 0 ≤ T := le_max_left _ _
  have hValueNeZero_25 : 0 ≤ T' := le_max_left _ _
  have hg : 6 * min (a * b) μ - 3 * a * b - 2 * μ ≤ T := le_max_right _ _
  have hg' : 6 * min (a * b') μ - 3 * a * b' - 2 * μ ≤ T' := le_max_right _ _
  have hD1 : T' ≤ T + 3 * (a * (b' - b)) := by
    apply max_le (by linarith)
    nlinarith
  have hD2Impl : T ≤ T' + 3 * (a * (b' - b)) := by
    apply max_le (by linarith)
    nlinarith
  have key : -(3 * (a * (b' - b))) * r' ≤ 2 * ((T' - T) * (r' / 2 - l)) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 3 * (a * (b' - b)) + (T' - T)) (by linarith : 0 ≤ r' - l),
      mul_nonneg (by linarith : 0 ≤ 3 * (a * (b' - b)) - (T' - T)) hAlgebraMapNeZero]
  have hlinImpl : 3 * a * ((r : ℝ) * b' + r' * b' / 2) - 3 * a * ((r : ℝ) * b + r' * b / 2) =
      3 * r * (a * (b' - b)) + 3 * (a * (b' - b)) * (r' / 2) := by ring
  nlinarith [mul_nonneg hr0 hd]

theorem mulLeOne_36 {h β : ℝ} {r : ℕ} (hh : 0 < h) (hr : 1 ≤ r) {b : ℝ} (hb1 : b ≤ 1)
    {l : ℕ} (hl : l ≤ artinLSeriesCutOutInWeight β r) (μ : ℝ) : maxMin_4 h β r b (r * b) l μ ≤ 1 := by
  have ha : 0 < artinLSeriesCutOutInWeight_3 h := by unfold artinLSeriesCutOutInWeight_3; positivity
  have hρ : (artinLSeriesCutOutInWeight_2 β r : ℝ) = artinLSeriesCutOutInWeight β r + 2 * r := by unfold artinLSeriesCutOutInWeight_2; push_cast; ring
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hValueNonneg_55 : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r := Nat.cast_nonneg _
  have hden : 0 < 3 * artinLSeriesCutOutInWeight_3 h * (artinLSeriesCutOutInWeight_2 β r : ℝ) := by
    rw [hρ]
    exact mul_pos (mul_pos (by norm_num) ha) (by linarith)
  unfold maxMin_4
  rw [div_le_one hden, hρ]
  have hl' : (l : ℝ) ≤ artinLSeriesCutOutInWeight β r := by exact_mod_cast hl
  have hAlgebraMapNeZero : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  set a := artinLSeriesCutOutInWeight_3 h
  set r' := (artinLSeriesCutOutInWeight β r : ℝ)
  set T := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) with hT
  have hT0Impl : 0 ≤ T := le_max_left _ _
  have hab : a * b ≤ a := by nlinarith
  have hEqInProof_37 : T ≤ a := by
    apply max_le ha.le
    have := min_le_left (a * b) μ
    have := min_le_right (a * b) μ
    linarith
  have h1 : T * (r' / 2 - l) ≤ a * (r' / 2) := by nlinarith
  have h2 : 3 * a * ((r : ℝ) * b + r' * b / 2) ≤ 3 * a * (r + r' / 2) := by nlinarith
  nlinarith

theorem valueEqZero_323 {h β : ℝ} {r : ℕ} (l : ℕ) {μ : ℝ} (hμ : 0 < μ) : maxMin_4 h β r 0 0 l μ = 0 := by
  unfold maxMin_4
  have hm : max 0 (6 * min (artinLSeriesCutOutInWeight_3 h * 0) μ - 3 * artinLSeriesCutOutInWeight_3 h * 0 - 2 * μ) = 0 := by
    rw [mul_zero, min_eq_left hμ.le]
    exact max_eq_left (by linarith)
  rw [hm]
  simp

theorem mulEqToNNReal {h η β : ℝ} {r : ℕ} (ω : MatrixInProof) (l j : ℕ) (k : ℤ) :
    matrixInProof_201 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k =
      (maxMin_4 h β r (ω j k) (r * ω j k) l (measureUnitAddTorus h η k)).toNNReal := by
  simp [matrixInProof_201]

theorem mulEqZero_82 {h η β : ℝ} {r : ℕ} (hh : 0 < h) {ω : MatrixInProof} {l j : ℕ} {k : ℤ} (h0 : ω j k = 0) :
    matrixInProof_201 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k = 0 := by
  rw [mulEqToNNReal, h0]
  have hμ : 0 < measureUnitAddTorus h η k := by unfold measureUnitAddTorus; positivity
  simp only [NNReal.coe_zero, mul_zero]
  rw [valueEqZero_323 l hμ]
  simp

theorem mulLeOne_26 {h η β : ℝ} {r : ℕ} (hh : 0 < h) (hr : 1 ≤ r) {ω : MatrixInProof} {l j : ℕ} {k : ℤ}
    (hl : l ≤ artinLSeriesCutOutInWeight β r) (h1 : ω j k ≤ 1) :
    matrixInProof_201 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k ≤ 1 := by
  rw [mulEqToNNReal, Real.toNNReal_le_one]
  exact mulLeOne_36 hh hr (by exact_mod_cast h1) hl _

theorem addLeMul_55 {h η β : ℝ} {r : ℕ} (hh : 0 < h) {ω : MatrixInProof} {l j : ℕ} {k : ℤ}
    (hl : l ≤ artinLSeriesCutOutInWeight β r) (hs : ω (j + 1) k ≤ ω j k) :
    matrixInProof_201 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l (j + 1) k ≤
      matrixInProof_201 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k := by
  rw [mulEqToNNReal, mulEqToNNReal]
  exact Real.toNNReal_le_toNNReal
    (mulBoundInProof_299 hh (by exact_mod_cast hs) hl _)

theorem oneBound_51 (r : ℕ) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (k : ℤ) : RampProfiles.logbPrimeSmul r η k₀ i j k ≤ 1 := by
  unfold RampProfiles.logbPrimeSmul RampProfiles.subringIdentity
  split_ifs
  · rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  all_goals simp

theorem addBound_370 (r : ℕ) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (k : ℤ) :
    RampProfiles.logbPrimeSmul r η k₀ i (j + 1) k ≤ RampProfiles.logbPrimeSmul r η k₀ i j k := by
  unfold RampProfiles.logbPrimeSmul RampProfiles.subringIdentity
  split_ifs with h1 h2 h3 h4
  · apply Real.toNNReal_le_toNNReal
    have : ((i : ℝ) + j) / r ≤ ((i : ℝ) + (j + 1 : ℕ)) / r :=
      div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg r)
    linarith
  all_goals first | exact le_rfl | exact bot_le | (exfalso; omega)

theorem valueEqZero_371 {r : ℕ} (hr : 1 ≤ r) (η : ℝ) (k₀ : ℤ) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    RampProfiles.logbPrimeSmul r η k₀ i j k = 0 := by
  unfold RampProfiles.logbPrimeSmul RampProfiles.subringIdentity
  split_ifs with h1 h2 h3
  · apply Real.toNNReal_of_nonpos
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    have : (1 : ℝ) ≤ ((i : ℝ) + j) / r := by
      rw [le_div_iff₀ hr0, one_mul]
      have : (r : ℝ) ≤ j := by exact_mod_cast hj
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    linarith
  all_goals first | rfl | (exfalso; omega)

theorem valuePos_204 {η : ℝ} (hη : 0 < η) : 0 < logInProof_13 η := by
  unfold logInProof_13
  exact Int.ceil_pos.2 (div_pos (Real.log_pos (by norm_num)) hη)

theorem unfoldValuePosLe {r : ℕ} {η : ℝ} (hη : 0 < η) {k₀ : ℤ} (hk₀ : k₀ ≤ 0) {i j : ℕ} {k : ℤ}
    (hNeInProof : RampProfiles.logbPrimeSmul r η k₀ i j k ≠ 0) : k₀ ≤ k ∧ k < logInProof_13 η := by
  unfold RampProfiles.logbPrimeSmul at hNeInProof
  split_ifs at hNeInProof with h1 h2 h3
  · exact ⟨hk₀.trans h1.1, h1.2⟩
  · exact ⟨h2.1, h2.2.trans (valuePos_204 hη)⟩
  · exact absurd rfl hNeInProof
  · exact absurd rfl hNeInProof

theorem logUnfoldMatrix {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η)
    (hr : 1 ≤ r) (hk₀ : k₀ ≤ 0) {finiteIndexInProof_18 : Φ × Fin (r + 1) → MatrixInProof}
    (realInProof_174 : ∀ α j k, (finiteIndexInProof_18 α j k : ℝ) ≤ r * ((finiteIndexInProof_18 α j k : ℝ) - finiteIndexInProof_18 α (j + 1) k))
    (hle : ∀ α j k, finiteIndexInProof_18 α j k ≤ RampProfiles.logbPrimeSmul r η k₀ α.2 j k) (x : SubringOrderExponentTestData Φ β r) :
    (matrixInProof_144 (β := β) h η finiteIndexInProof_18 x).SubringLamCondition r k₀ (logInProof_13 η) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hl : (x.2 : ℕ) ≤ artinLSeriesCutOutInWeight β r := Nat.lt_succ_iff.1 x.2.isLt
  have hs : ∀ j k, finiteIndexInProof_18 x.1 (j + 1) k ≤ finiteIndexInProof_18 x.1 j k := by
    intro j k
    have h1 := realInProof_174 x.1 j k
    have h2 : (0 : ℝ) ≤ finiteIndexInProof_18 x.1 j k := NNReal.coe_nonneg _
    have h3 : ((finiteIndexInProof_18 x.1 (j + 1) k : ℝ≥0) : ℝ) ≤ finiteIndexInProof_18 x.1 j k := by
      by_contra hc
      have hc' := not_le.1 hc
      nlinarith
    exact_mod_cast h3
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, fun j k => ?_, fun j k hj => ?_,
    fun j k hNeInProof => ?_⟩
  · exact addLeMul_55 hh hl (hs j k)
  · exact mulLeOne_26 hh hr hl ((hle _ _ _).trans (oneBound_51 _ _ _ _ _ _))
  · apply mulEqZero_82 hh
    exact le_antisymm ((hle _ _ _).trans (valueEqZero_371 hr η k₀ _ hj k).le) bot_le
  · have h0 : finiteIndexInProof_18 x.1 j k ≠ 0 := fun h0 => hNeInProof (mulEqZero_82 hh h0)
    have h1 : RampProfiles.logbPrimeSmul r η k₀ x.1.2 j k ≠ 0 := fun h1 =>
      h0 (le_antisymm (h1 ▸ hle _ _ _) bot_le)
    exact unfoldValuePosLe hη hk₀ h1

theorem ltSuccIffIsLt_3 {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η) (hβ : 0 < β)
    (hβ' : β ≤ 1 / 20) (hr : 1 ≤ r) (hk₀ : k₀ ≤ 0) (x : SubringOrderExponentTestData Φ β r) :
    (matrixInProof_145 (β := β) h η k₀ x).SubringLamCondition r k₀ (logInProof_13 η) := by
  have hl : (x.2 : ℕ) ≤ artinLSeriesCutOutInWeight β r := Nat.lt_succ_iff.1 x.2.isLt
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, fun j k => ?_, fun j k hj => ?_,
    fun j k hNeInProof => ?_⟩
  · by_cases hI : ExpCondition_10 h η β k
    · simp only [matrixInProof_145, PpImpl, hI, ↓reduceIte]
      exact addLeMul_55 hh hl (addBound_370 _ _ _ _ _ _)
    · simp only [matrixInProof_145, PpImpl, hI, ↓reduceIte]
      split_ifs <;> first | exact le_rfl | exact bot_le | (exfalso; omega)
  · simp only [matrixInProof_145, PpImpl]
    split_ifs with hI hW hj
    · exact mulLeOne_26 hh hr hl (oneBound_51 _ _ _ _ _ _)
    · rw [Real.toNNReal_le_one]
      have hρ : (artinLSeriesCutOutInWeight_2 β r : ℝ) = artinLSeriesCutOutInWeight β r + 2 * r := by unfold artinLSeriesCutOutInWeight_2; push_cast; ring
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have hValueNonneg_55 : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r := Nat.cast_nonneg _
      rw [div_le_one (by rw [hρ]; linarith), hρ]
      nlinarith [mul_nonneg hβ.le hValueNonneg_55]
    all_goals simp
  · simp only [matrixInProof_145, PpImpl]
    split_ifs with hI hW hj'
    · exact mulEqZero_82 hh (valueEqZero_371 hr η k₀ _ hj k)
    all_goals first | rfl | (exfalso; omega)
  · simp only [matrixInProof_145, PpImpl] at hNeInProof
    split_ifs at hNeInProof with hI hW
    · obtain ⟨-, hk0Impl, hk1Impl⟩ := expConditionBound hh hη hβ' hI
      exact ⟨hk₀.trans hk0Impl, hk1Impl⟩
    all_goals first | exact hW | exact absurd rfl hNeInProof

end ArtinLSeries.CutOutInWeightImpl.PermCondition
