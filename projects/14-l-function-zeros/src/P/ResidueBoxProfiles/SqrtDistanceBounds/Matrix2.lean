module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.BoxMap

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory

open ArtinLSeries.CutOutInWeightImpl

def matrixInProof_481 (η : ℝ) (r : ℕ) (k₀ : ℤ) : MatrixInProof := fun j k =>
  if (k₀ ≤ k ∧ k < logInProof_13 η) ∧ j < r then 1 else 0

theorem matrixInProof_478 (η : ℝ) (r : ℕ) (k₀ : ℤ) : (matrixInProof_481 η r k₀).SubringLamCondition r k₀ (logInProof_13 η) := by
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hjk => ?_⟩
  · intro i j hij
    simp only [matrixInProof_481]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | exact absurd (lt_of_le_of_lt hij h1.2) (by omega)
  · simp only [matrixInProof_481]; split_ifs <;> simp
  · simp only [matrixInProof_481]; split_ifs with h
    · omega
    · rfl
  · simp only [matrixInProof_481] at hjk
    split_ifs at hjk with h
    · exact h.1
    · exact absurd rfl hjk

theorem matrixUnfold_2 {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hk : k₀ ≤ 0) (hr : 1 ≤ r) (hη : 0 < η)
    (x : SubringOrderExponentTestData Φ β r) (j : ℕ) (k : ℤ) : matrixInProof_93 (β := β) h η k₀ x j k ≤ matrixInProof_481 η r k₀ j k := by
  have hρ : (0 : ℝ≥0) < (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) := by
    have : 1 ≤ artinLSeriesCutOutInWeight_2 β r := by unfold artinLSeriesCutOutInWeight_2; omega
    exact_mod_cast this
  set ω := RampProfiles.logbPrimeSmul r η k₀ (x.1.2 : ℕ) with hω
  have pEqZero_2 : ∀ i j k, r ≤ j → RampProfiles.subringIdentity r i j k = 0 := by
    intro i j k hj
    simp only [RampProfiles.subringIdentity, Real.toNNReal_eq_zero, sub_nonpos]
    rw [le_div_iff₀ (by exact_mod_cast hr)]
    have : (r : ℝ) ≤ j := by exact_mod_cast hj
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  have hom1 : ∀ i j k, RampProfiles.subringIdentity r i j k ≤ 1 := by
    intro i j k
    simp only [RampProfiles.subringIdentity]
    rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  have hOneDistinct_2 : ω j k ≤ 1 := by
    simp only [hω, RampProfiles.logbPrimeSmul]
    split_ifs
    · exact hom1 _ _ _
    · exact le_rfl
    · exact zero_le_one
    · exact zero_le_one
  have hValueNeZero_18 : (¬ (k₀ ≤ k ∧ k < logInProof_13 η) ∨ r ≤ j) → ω j k = 0 := by
    intro hc
    simp only [hω, RampProfiles.logbPrimeSmul]
    split_ifs with h1 h2 h3
    · rcases hc with hc | hc
      · exact absurd ⟨hk.trans h1.1, h1.2⟩ hc
      · exact pEqZero_2 _ _ _ hc
    · rcases hc with hc | hc
      · exact absurd ⟨h2.1, h2.2.trans_le (Int.ceil_nonneg (div_nonneg (Real.log_nonneg one_le_two) hη.le))⟩ hc
      · omega
    · rfl
    · rfl
  simp only [matrixInProof_93, matrixInProof_102, matrixInProof_481]
  split_ifs with hw
  · rw [div_le_one hρ]
    have hb : matrixInProof_86 h η β r k₀ ω j k ≤ 1 := by
      simp only [matrixInProof_86]; split_ifs
      · exact hOneDistinct_2
      · exact le_rfl
      · exact zero_le_one
      · exact zero_le_one
    have hc : countablePolynomial h η β r k₀ ω j k ≤ 2 * r := by
      simp only [countablePolynomial]; split_ifs
      · calc (r : ℝ≥0) * ω j k ≤ r * 1 := mul_le_mul_of_nonneg_left hOneDistinct_2 (by positivity)
          _ ≤ 2 * r := by rw [mul_one]; exact le_mul_of_one_le_left (by positivity) one_le_two
      · push_cast [Nat.cast_sub (by omega : j ≤ 2 * r)]
        exact tsub_le_self
      · exact bot_le
      · exact bot_le
    calc ((artinLSeriesCutOutInWeight β r - (x.2 : ℕ) : ℕ) : ℝ≥0) * matrixInProof_86 h η β r k₀ ω j k + countablePolynomial h η β r k₀ ω j k
        ≤ ((artinLSeriesCutOutInWeight β r - (x.2 : ℕ) : ℕ) : ℝ≥0) * 1 + 2 * r := add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) hc
      _ ≤ (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) := by
        rw [mul_one]
        have : artinLSeriesCutOutInWeight β r - (x.2 : ℕ) + 2 * r ≤ artinLSeriesCutOutInWeight_2 β r := by unfold artinLSeriesCutOutInWeight_2; omega
        exact_mod_cast this
  · have h0 : ω j k = 0 := hValueNeZero_18 (by by_contra hc; push Not at hc; exact hw ⟨hc.1, hc.2⟩)
    have hb : matrixInProof_86 h η β r k₀ ω j k = 0 := by
      simp only [matrixInProof_86]; split_ifs with h1 h2 h3 <;> first | exact h0 | rfl | (exfalso; exact hw ⟨h2, h3⟩)
    have hc : countablePolynomial h η β r k₀ ω j k = 0 := by
      simp only [countablePolynomial]; split_ifs with h1 h2 h3 <;> first | (rw [h0, mul_zero]) | rfl | (exfalso; exact hw ⟨h2, h3⟩)
    rw [hb, hc, mul_zero, zero_add, zero_div]

end ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory
