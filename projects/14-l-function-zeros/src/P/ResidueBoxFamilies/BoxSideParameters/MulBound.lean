module
public import P.ResidueBoxFamilies.RationalPointProperty.NeZeroMatrixToNNRealData
public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.NSideTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.RampProfiles

open Classical

theorem logNonneg_16 {σ₀ : Type} {η : ℝ} {m : ℕ} {g : σ₀ → ℤ → ℕ} (hη : 0 < η) (hg : ExpCondition_2 η m g) :
    ∀ α k, g α k ≠ 0 → 0 ≤ k ∧ k < logInProof_3 η := by
  intro α k hk
  obtain ⟨h1, h2⟩ := hg.2 α k hk
  have hHjj : (1.33 : ℝ) = 133 / 100 := by norm_num
  have hHjj_2 : (1.47 : ℝ) = 147 / 100 := by norm_num
  have memComplSingletonIff_4 : (1.8 : ℝ) = 9 / 5 := by norm_num
  rw [hHjj] at h1
  rw [hHjj_2] at h2
  have hk0Impl : 0 < (k : ℝ) * η := by
    by_contra h
    push_neg at h
    have := Real.exp_le_exp.mpr h
    rw [Real.exp_zero] at this
    linarith
  have hkInProof : (0 : ℝ) < k := by
    by_contra h
    push_neg at h
    nlinarith
  refine ⟨by exact_mod_cast hkInProof.le, ?_⟩
  have hlt : ((k : ℝ) + 1) * η < Real.log 1.8 := by
    have := Real.log_lt_log (Real.exp_pos _) (show Real.exp (((k : ℝ) + 1) * η) < 1.8 by rw [memComplSingletonIff_4]; linarith)
    rwa [Real.log_exp] at this
  unfold logInProof_3
  rw [Int.lt_ceil, lt_div_iff₀ hη]
  nlinarith

theorem logInProof_37 {η : ℝ} {r m : ℕ} (hr : 1 ≤ r) {g : ℤ → ℕ} (hg : ∀ k, g k ≤ m)
    (hs : ∀ k, g k ≠ 0 → 0 ≤ k ∧ k < logInProof_3 η) (l : ℕ) : (matrixInProof_103 r g l).SubringLamCondition m 0 (logInProof_3 η) := by
  have key : ∀ n : ℕ, n ≤ 10 * r → (n : ℝ≥0) / (10 * r : ℝ≥0) ≤ 1 := fun n hn =>
    div_le_one_of_le₀ (by exact_mod_cast hn) (_root_.zero_le)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [matrixInProof_103]
    split_ifs <;> first
      | exact le_refl _
      | exact _root_.zero_le
      | (exfalso; omega)
      | exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (_root_.zero_le)
  · intro j k
    simp only [matrixInProof_103]
    split_ifs
    · exact key _ (by omega)
    · exact zero_le_one
  · intro j k hj
    simp only [matrixInProof_103]
    rw [if_neg (by have := hg k; omega)]
  · intro j k hNeInProof
    simp only [matrixInProof_103] at hNeInProof
    split_ifs at hNeInProof with h
    · exact hs k (by omega)
    · exact absurd rfl hNeInProof

theorem matrixLog_6 {η : ℝ} {r : ℕ} (hη : 0 < η) (hr : 1 ≤ r) {k₀ : ℤ} (hk₀ : k₀ ≤ 0) (i : ℕ) :
    (matrixInProof_139 r η k₀ i).SubringLamCondition r k₀ ⌈Real.log 2 / η⌉ := by
  have key : ∀ n : ℕ, n ≤ 5 * r → (n : ℝ≥0) / (5 * r : ℝ≥0) ≤ 1 := fun n hn =>
    div_le_one_of_le₀ (by exact_mod_cast hn) (_root_.zero_le)
  have hC : (0 : ℤ) < ⌈Real.log 2 / η⌉ := Int.ceil_pos.mpr (div_pos (Real.log_pos (by norm_num)) hη)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [matrixInProof_139]
    split_ifs <;> first
      | exact le_refl _
      | exact _root_.zero_le
      | (exfalso; omega)
      | exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (_root_.zero_le)
  · intro j k
    simp only [matrixInProof_139]
    split_ifs <;> first
      | exact le_refl _
      | exact zero_le_one
      | exact _root_.zero_le
      | exact key _ (by omega)
  · intro j k hj
    simp only [matrixInProof_139]
    split_ifs <;> first
      | rfl
      | (exfalso; omega)
      | (rw [show r - (i + j) = 0 by omega]; simp)
  · intro j k hNeInProof
    simp only [matrixInProof_139] at hNeInProof
    split_ifs at hNeInProof <;> first
      | exact absurd rfl hNeInProof
      | exact ⟨by omega, by omega⟩

theorem expConditionGt_2 {cp η : ℝ} {m r : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ} (hP : ExpCondition_14 cp m η f)
    (hf : ∀ ℓ k, f ℓ k ≤ m) : ExpCondition_2 η m (fun α : DerivationParCondition m r Λ => artinLSeries_20 f α) := by
  refine ⟨fun α k => ?_, fun α k hNeInProof => ?_⟩
  · simp only [artinLSeries_20]
    have := hf α.1.1 k
    have := α.1.2.isLt
    omega
  · simp only [artinLSeries_20] at hNeInProof
    have rEqZero : f α.1.1 k ≠ 0 := by
      have := α.1.2.isLt
      omega
    exact hP.2 _ _ rEqZero

theorem mulBoundInProof_206 {cp η β : ℝ} {m : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ} (hcp : 0 < cp) (hη : 0 < η)
    (hOneBound_22 : η ≤ 1 / 10000) (hβ : 0 < β) (hAddBound_15 : β ≤ 1 / 500) (hP : ExpCondition_14 cp m η f) :
    ∀ (α : DerivationParCondition m ⌊cp * m / 2⌋₊ Λ) (k : ℤ), ExpCondition_12 η β k → ⌊cp * m / 2⌋₊ ≤ artinLSeries_20 f α k := by
  intro α k hk
  obtain ⟨hlo, hhi⟩ := hk
  have depCondition_6 : (1.4 : ℝ) = 7 / 5 := by norm_num
  have e1 : Real.exp (((k : ℝ) + 1) * η) = Real.exp ((k : ℝ) * η) * Real.exp η := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp ((k : ℝ) * η) = Real.exp (((k : ℝ) + 1) * η) * Real.exp (-η) := by
    rw [← Real.exp_add]; congr 1; ring
  have hneg : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have hupImpl : Real.exp η ≤ 1 + 2 * η := by
    have h1 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    have h3 : Real.exp η * (1 - η) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hneg (Real.exp_pos _).le).trans h1.le
    by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_right hc (by linarith : (0 : ℝ) < 1 - η)
    nlinarith
  have hL : 1.4 * (1 - 1 / 400) ≤ Real.exp ((k : ℝ) * η) := by
    have ha : 7 / 5 * (1 - 1 / 500) ≤ Real.exp (((k : ℝ) + 1) * η) := by nlinarith
    have hb : (1 : ℝ) - 1 / 10000 ≤ Real.exp (-η) := by linarith
    have hprodImpl := mul_le_mul ha hb (by norm_num) (Real.exp_pos _).le
    rw [e2, depCondition_6]
    linarith
  have hU : Real.exp (((k : ℝ) + 1) * η) ≤ 1.4 * (1 + 1 / 400) := by
    have hb : Real.exp ((k : ℝ) * η) ≤ 7 / 5 * (1 + 1 / 500) := by nlinarith
    have hc : Real.exp η ≤ 1 + 2 / 10000 := by linarith
    have hprodImpl := mul_le_mul hb hc (Real.exp_pos _).le (by norm_num)
    rw [e1, depCondition_6]
    linarith
  have hf := hP.1 α.1.1 k hL hU
  have hr : (⌊cp * m / 2⌋₊ : ℝ) ≤ cp * m / 2 :=
    Nat.floor_le (div_nonneg (mul_nonneg hcp.le (Nat.cast_nonneg _)) (by norm_num))
  have hAddNeZero : 2 * ⌊cp * m / 2⌋₊ ≤ f α.1.1 k := by
    have : ((2 * ⌊cp * m / 2⌋₊ : ℕ) : ℝ) ≤ (f α.1.1 k : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have edgeInProof_6 := α.2
  simp only [artinLSeries_20]
  omega

end ArtinLSeries.RampProfiles.NSideTheory
