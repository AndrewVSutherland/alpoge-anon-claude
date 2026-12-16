module

public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.BoxMap

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.PermCondition

open ArtinLSeries.CutOutInWeightImpl

theorem mulBoundInProof_343 (β : ℝ) (r : ℕ) : 60 * (r : ℝ) / β ≤ artinLSeriesCutOutInWeight β r := by
  unfold artinLSeriesCutOutInWeight
  exact Nat.le_ceil _

theorem mulBoundInProof_358 {β : ℝ} (hβ : 0 < β) (r : ℕ) : 6 * (r : ℝ) ≤ β * artinLSeriesCutOutInWeight β r := by
  have h1 := (div_le_iff₀ hβ).1 (mulBoundInProof_343 β r)
  have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith

theorem maxLeMul_6 {h β : ℝ} {r : ℕ} (hh : 0 < h) (hβ : 0 < β) (hβ' : β ≤ 1 / 20) {b : ℝ}
    (hb1 : b ≤ 1) (l : ℕ) {μ : ℝ} (hμ : artinLSeriesCutOutInWeight_3 h * (1 + β) ≤ μ ∨ μ ≤ artinLSeriesCutOutInWeight_3 h * (1 - β / 2)) :
    3 * artinLSeriesCutOutInWeight_3 h * ((r : ℝ) * b + artinLSeriesCutOutInWeight β r * b / 2) +
        max 0 (6 * min (artinLSeriesCutOutInWeight_3 h * b) μ - 3 * artinLSeriesCutOutInWeight_3 h * b - 2 * μ) * ((artinLSeriesCutOutInWeight β r : ℝ) / 2 - l) ≤
      (2 - β / 2) * artinLSeriesCutOutInWeight β r * artinLSeriesCutOutInWeight_3 h := by
  have ha : 0 < artinLSeriesCutOutInWeight_3 h := by unfold artinLSeriesCutOutInWeight_3; positivity
  have hrrImpl := mulBoundInProof_358 hβ r
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hValueNonneg_55 : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r := Nat.cast_nonneg _
  have hAlgebraMapNeZero : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  set a := artinLSeriesCutOutInWeight_3 h
  set r' := (artinLSeriesCutOutInWeight β r : ℝ)
  set T := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ)
  have hT0Impl : 0 ≤ T := le_max_left _ _
  have hSubmoduleLeH : T * (r' / 2 - l) ≤ T * (r' / 2) := by nlinarith
  have hOneBound_24 : 3 * a * ((r : ℝ) * b + r' * b / 2) ≤ 3 * a * (r + r' / 2) := by
    have : (r : ℝ) * b + r' * b / 2 ≤ r + r' / 2 := by nlinarith
    nlinarith
  rcases hμ with hμ | hμ
  · have hT : T ≤ a * (1 - 2 * β) := by
      apply max_le
      · nlinarith
      · have := min_le_left (a * b) μ
        nlinarith
    have : T * (r' / 2) ≤ a * (1 - 2 * β) * (r' / 2) := by nlinarith
    nlinarith
  · by_cases hc : 4 * μ - 3 * a * b ≤ 0
    · have hT : T ≤ 0 := by
        apply max_le le_rfl
        have := min_le_right (a * b) μ
        nlinarith
      have hT' : T = 0 := le_antisymm hT hT0Impl
      rw [hT', zero_mul, add_zero]
      have k1Impl : 3 * (r : ℝ) + 3 * r' / 2 ≤ (2 - β / 2) * r' := by
        nlinarith [mul_le_mul_of_nonneg_right hβ' hValueNonneg_55]
      have k2Impl := mul_le_mul_of_nonneg_left k1Impl ha.le
      nlinarith
    · replace hc := not_le.mp hc
      have hT : T ≤ 4 * μ - 3 * a * b := by
        apply max_le hc.le
        have := min_le_right (a * b) μ
        nlinarith
      have h2 : T * (r' / 2) ≤ (4 * μ - 3 * a * b) * (r' / 2) := by nlinarith
      have h3 : 3 * a * ((r : ℝ) * b + r' * b / 2) + (4 * μ - 3 * a * b) * (r' / 2) =
          3 * a * b * r + 2 * μ * r' := by ring
      have h4 : 3 * a * b * r ≤ 3 * a * r := by
        have := mul_le_mul_of_nonneg_left hb1 (by positivity : (0 : ℝ) ≤ 3 * a * r)
        linarith
      have h5 : 2 * μ * r' ≤ 2 * (a * (1 - β / 2)) * r' := by nlinarith
      nlinarith

theorem mulLeCexp_3 {h β : ℝ} {r : ℕ} (hh : 0 < h) (hβ : 0 < β) (hβ' : β ≤ 1 / 20) (hr : 1 ≤ r) {b : ℝ}
    (hb1 : b ≤ 1) (l : ℕ) {μ : ℝ} (hμ : artinLSeriesCutOutInWeight_3 h * (1 + β) ≤ μ ∨ μ ≤ artinLSeriesCutOutInWeight_3 h * (1 - β / 2)) :
    maxMin_4 h β r b (r * b) l μ ≤ cexpInProof_2 β r := by
  have ha : 0 < artinLSeriesCutOutInWeight_3 h := by unfold artinLSeriesCutOutInWeight_3; positivity
  have hρ : (artinLSeriesCutOutInWeight_2 β r : ℝ) = artinLSeriesCutOutInWeight β r + 2 * r := by unfold artinLSeriesCutOutInWeight_2; push_cast; ring
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hDominantModulusEqLtOfLeOfNe : 0 < (artinLSeriesCutOutInWeight_2 β r : ℝ) := by
    rw [hρ]; have : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r := Nat.cast_nonneg _
    linarith
  have hN := maxLeMul_6 (r := r) hh hβ hβ' hb1 l hμ
  unfold maxMin_4 cexpInProof_2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (3 * artinLSeriesCutOutInWeight_3 h * ((r : ℝ) * b + artinLSeriesCutOutInWeight β r * b / 2) +
        max 0 (6 * min (artinLSeriesCutOutInWeight_3 h * b) μ - 3 * artinLSeriesCutOutInWeight_3 h * b - 2 * μ) * ((artinLSeriesCutOutInWeight β r : ℝ) / 2 - l)) * (3 * artinLSeriesCutOutInWeight_2 β r) ≤
      (2 - β / 2) * artinLSeriesCutOutInWeight β r * artinLSeriesCutOutInWeight_3 h * (3 * artinLSeriesCutOutInWeight_2 β r) := by nlinarith
  linarith

theorem expConditionBound {h η β : ℝ} (hh : 0 < h) (hη : 0 < η) (hβ' : β ≤ 1 / 20) {k : ℤ} (hI : ExpCondition_10 h η β k) :
    RampProfiles.ExpCondition_12 η β k ∧ 0 ≤ k ∧ k < logInProof_13 η := by
  obtain ⟨h1, h2⟩ := hI
  unfold artinLSeriesCutOutInWeight_3 at h1 h2
  unfold measureUnitAddTorus at h2
  have e1 : 7 / 5 * (1 - β) ≤ Real.exp (k * η) := by
    by_contra hc
    have := mul_lt_mul_of_pos_left (not_le.1 hc) hh
    nlinarith
  have e2 : Real.exp ((k + 1) * η) ≤ 7 / 5 * (1 + β) := by
    by_contra hc
    have := mul_lt_mul_of_pos_left (not_le.1 hc) hh
    nlinarith
  have e3Impl : Real.exp (k * η) < Real.exp ((k + 1) * η) := Real.exp_lt_exp.2 (by nlinarith)
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
  · by_contra hk
    have hk' : (k : ℝ) < 0 := by exact_mod_cast not_le.1 hk
    have : Real.exp (k * η) < 1 := by
      have := Real.exp_lt_exp.2 (show (k : ℝ) * η < 0 by nlinarith)
      rwa [Real.exp_zero] at this
    linarith
  · have h3 : (k + 1) * η < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).2 (by linarith)
    have h4 : (k : ℝ) + 1 < Real.log 2 / η := (lt_div_iff₀ hη).2 h3
    have h5 : (k : ℝ) < (logInProof_13 η : ℤ) := by
      unfold logInProof_13
      linarith [Int.le_ceil (Real.log 2 / η)]
    exact_mod_cast h5

theorem addLeMul_58 {h η β : ℝ} (hh : 0 < h) (hη : 0 < η) (hLe_63 : η ≤ β / 100) (hβ' : β ≤ 1 / 20)
    {k : ℤ} (hI : ¬ ExpCondition_10 h η β k) :
    artinLSeriesCutOutInWeight_3 h * (1 + β) ≤ measureUnitAddTorus h η k ∨ measureUnitAddTorus h η k ≤ artinLSeriesCutOutInWeight_3 h * (1 - β / 2) := by
  unfold ExpCondition_10 at hI
  rcases not_and_or.1 hI with h1 | h1
  · right
    have ha : 0 < artinLSeriesCutOutInWeight_3 h := by unfold artinLSeriesCutOutInWeight_3; positivity
    have hexpImpl : Real.exp η ≤ 1 + β / 50 := by
      have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη]; linarith)
      rw [abs_of_pos hη] at this
      linarith [le_abs_self (Real.exp η - 1)]
    have hsplit : measureUnitAddTorus h η k = h * Real.exp (k * η) * Real.exp η := by
      unfold measureUnitAddTorus
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    rw [hsplit]
    have h2 : h * Real.exp (k * η) ≤ artinLSeriesCutOutInWeight_3 h * (1 - β) := (not_le.1 h1).le
    have h3 : h * Real.exp (k * η) * Real.exp η ≤ artinLSeriesCutOutInWeight_3 h * (1 - β) * (1 + β / 50) :=
      mul_le_mul h2 hexpImpl (Real.exp_pos η).le (by nlinarith)
    have h4 : (1 - β) * (1 + β / 50) ≤ 1 - β / 2 := by nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 ha.le
    nlinarith
  · left
    exact (not_le.1 h1).le

theorem cexpNonneg_2 (β : ℝ) (hβ' : β ≤ 1 / 20) (r : ℕ) : 0 ≤ cexpInProof_2 β r := by
  unfold cexpInProof_2
  apply div_nonneg
  · have : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r := Nat.cast_nonneg _
    nlinarith
  · positivity

theorem toNNRealIdentity_31 {A θ : ℝ} (hθ : 0 ≤ θ) : A.toNNReal - θ.toNNReal = (A - θ).toNNReal := by
  rw [NNReal.sub_def, Real.coe_toNNReal _ hθ, Real.coe_toNNReal']
  rcases le_total A 0 with hA | hA
  · rw [max_eq_right hA, Real.toNNReal_of_nonpos (by linarith : (0 : ℝ) - θ ≤ 0),
      Real.toNNReal_of_nonpos (by linarith : A - θ ≤ 0)]
  · rw [max_eq_left hA]

theorem cexpToNNReal_4 {h η β : ℝ} {r : ℕ} {Φ : Type} (hh : 0 < h) (hη : 0 < η) (hLe_63 : η ≤ β / 100)
    (hβ : 0 < β) (hβ' : β ≤ 1 / 20) (hr : 1 ≤ r) {finiteIndexInProof_18 : Φ × Fin (r + 1) → MatrixInProof}
    (hle : ∀ α j k, finiteIndexInProof_18 α j k ≤ 1) (heq : ∀ α j k, RampProfiles.ExpCondition_12 η β k → finiteIndexInProof_18 α j k = RampProfiles.subringIdentity r α.2 j k)
    (x : SubringOrderExponentTestData Φ β r) (j : ℕ) (k : ℤ) :
    matrixInProof_144 (β := β) h η finiteIndexInProof_18 x j k - (cexpInProof_2 β r).toNNReal = matrixInProof_167 (Φ := Φ) (β := β) (r := r) h η x j k := by
  simp only [matrixInProof_144, submoduleMatrix_50, matrixInProof_201, matrixInProof_167, idealInProof_3]
  split_ifs with hI
  · rw [heq _ _ _ (expConditionBound hh hη hβ' hI).1, toNNRealIdentity_31 (cexpNonneg_2 β hβ' r)]
    simp [RampProfiles.subringIdentity]
    rw [max_comm _ (0 : ℝ)]
  · apply tsub_eq_zero_of_le
    apply Real.toNNReal_le_toNNReal
    have hb : ((finiteIndexInProof_18 x.1 j k : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hle _ _ _
    have := mulLeCexp_3 (r := r) hh hβ hβ' hr hb x.2 (addLeMul_58 hh hη hLe_63 hβ' hI)
    simpa using this

theorem cexpToNNReal_3 {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η) (hβ : 0 < β)
    (hβ' : β ≤ 1 / 20)
    (x : SubringOrderExponentTestData Φ β r) (j : ℕ) (k : ℤ) :
    matrixInProof_145 (β := β) h η k₀ x j k - (cexpInProof_2 β r).toNNReal = matrixInProof_167 (Φ := Φ) (β := β) (r := r) h η x j k := by
  simp only [matrixInProof_145, PpImpl, matrixInProof_201, matrixInProof_167, idealInProof_3]
  split_ifs with hI hW hj
  · obtain ⟨-, hk0Impl, hk1Impl⟩ := expConditionBound hh hη hβ' hI
    have hom : RampProfiles.logbPrimeSmul r η k₀ x.1.2 j k = RampProfiles.subringIdentity r x.1.2 j k := by
      have hk1' : k < ⌈Real.log 2 / η⌉ := hk1Impl
      unfold RampProfiles.logbPrimeSmul
      simp [hk0Impl, hk1']
    rw [hom, toNNRealIdentity_31 (cexpNonneg_2 β hβ' r)]
    simp [RampProfiles.subringIdentity]
    rw [max_comm _ (0 : ℝ)]
  · apply tsub_eq_zero_of_le
    apply Real.toNNReal_le_toNNReal
    unfold cexpInProof_2
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r := Nat.cast_nonneg _
    nlinarith [mul_nonneg hβ.le this]
  · exact zero_tsub _
  · exact zero_tsub _

end ArtinLSeries.CutOutInWeightImpl.PermCondition
