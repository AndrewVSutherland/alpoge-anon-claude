import Mathlib
import P.EllipticTranscendence.PeriodLattices.IdealConditionCondition
import P.EllipticTranscendence.PeriodLattices.ArithmeticAbelianHeights

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.G.MaxSynthPendingDepthMemZmultiplesTheory

noncomputable section

theorem isUnitEqZero (τ : ℂ) (a0 b0Impl c0 : ℤ) (ha0 : a0 ≠ 0)
    (hq : (a0 : ℂ) * τ ^ 2 + (b0Impl : ℂ) * τ + (c0 : ℂ) = 0) :
    ∃ a b c : ℤ, 0 < a ∧ (∀ e : ℤ, e ∣ a → e ∣ b → e ∣ c → IsUnit e) ∧
      (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0 := by
  obtain ⟨a1, b1Impl, c1, k, hk, rfl, rfl, rfl, hp⟩ := JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory.existsIsUnit_3 (b := b0Impl) (c := c0) ha0
  have hq1Impl : (a1 : ℂ) * τ ^ 2 + (b1Impl : ℂ) * τ + (c1 : ℂ) = 0 := by
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have e : (k : ℂ) * ((a1 : ℂ) * τ ^ 2 + (b1Impl : ℂ) * τ + (c1 : ℂ)) = 0 := by
      push_cast at hq
      linear_combination hq
    rcases mul_eq_zero.mp e with e | e
    · exact absurd e hk'
    · exact e
  have ha1Impl : a1 ≠ 0 := by
    rintro rfl
    exact ha0 (by simp)
  rcases lt_or_gt_of_ne ha1Impl with h | h
  · refine ⟨-a1, -b1Impl, -c1, by omega, fun e h1 h2 h3 => hp e ((dvd_neg).mp h1) ((dvd_neg).mp h2)
      ((dvd_neg).mp h3), ?_⟩
    push_cast
    linear_combination -hq1Impl
  · exact ⟨a1, b1Impl, c1, h, hp, hq1Impl⟩

theorem unfoldCeilMonoLe {A : ℝ} (hA : 0 ≤ A) (B : ℕ) {m n : ℕ} (h : m ≤ n) :
    IsogenyEstimates.CutOutInWeightContainsSpecial A B m ≤ IsogenyEstimates.CutOutInWeightContainsSpecial A B n := by
  unfold IsogenyEstimates.CutOutInWeightContainsSpecial
  apply Nat.ceil_mono
  have hmn : (6 * (m : ℝ)) ≤ 6 * (n : ℝ) := by
    have : (m : ℝ) ≤ n := by exact_mod_cast h
    linarith
  have hp : (6 * (m : ℝ)) ^ (B + 4) ≤ (6 * (n : ℝ)) ^ (B + 4) :=
    pow_le_pow_left₀ (by positivity) hmn _
  have hLogIdentity_42 : (0 : ℝ) ≤ 1024 * A := by linarith
  exact mul_le_mul_of_nonneg_left hp hLogIdentity_42

theorem logBound_43 {A : ℝ} (hA : 0 ≤ A) (B : ℕ) {d' d : ℕ} (h : d' ≤ 12 * d) {C : ℝ} (hC : 0 ≤ C) :
    (8 * (6 * (d' : ℝ)) * (IsogenyEstimates.CutOutInWeightContainsSpecial A B (6 * d') : ℝ) ^ IsogenyEstimates.k1Impl + C) ^ 4 ≤ logLeSubmodule A B d C := by
  unfold logLeSubmodule
  have h1 : 6 * (d' : ℝ) ≤ 72 * (d : ℝ) := by
    have : (d' : ℝ) ≤ 12 * d := by exact_mod_cast h
    linarith
  have h2 : (IsogenyEstimates.CutOutInWeightContainsSpecial A B (6 * d') : ℝ) ≤ (IsogenyEstimates.CutOutInWeightContainsSpecial A B (72 * d) : ℝ) := by
    exact_mod_cast unfoldCeilMonoLe hA B (by omega)
  have h3 : (IsogenyEstimates.CutOutInWeightContainsSpecial A B (6 * d') : ℝ) ^ IsogenyEstimates.k1Impl ≤ (IsogenyEstimates.CutOutInWeightContainsSpecial A B (72 * d) : ℝ) ^ IsogenyEstimates.k1Impl :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h2 _
  have h4 : 6 * (d' : ℝ) * (IsogenyEstimates.CutOutInWeightContainsSpecial A B (6 * d') : ℝ) ^ IsogenyEstimates.k1Impl ≤
      72 * (d : ℝ) * (IsogenyEstimates.CutOutInWeightContainsSpecial A B (72 * d) : ℝ) ^ IsogenyEstimates.k1Impl :=
    mul_le_mul h1 h3 (pow_nonneg (Nat.cast_nonneg _) _) (by positivity)
  have h5 : 8 * (6 * (d' : ℝ)) * (IsogenyEstimates.CutOutInWeightContainsSpecial A B (6 * d') : ℝ) ^ IsogenyEstimates.k1Impl + C ≤
      8 * (72 * (d : ℝ)) * (IsogenyEstimates.CutOutInWeightContainsSpecial A B (72 * d) : ℝ) ^ IsogenyEstimates.k1Impl + C := by
    nlinarith
  exact pow_le_pow_left₀ (add_nonneg (mul_nonneg (by positivity) (pow_nonneg (Nat.cast_nonneg _) _)) hC) h5 4

theorem subgroupInProof_122 (hr : IntermediateFieldFiniteDimensional_12) (hh : SubfieldIntermediateFieldCondition_2) : subgroupInProof_6 := by
  obtain ⟨C, hC0Impl, hC⟩ := hh
  refine ⟨C, hC0Impl, ?_⟩
  intro A B hA hU F hF x hx hcmImpl
  obtain ⟨τ, a0, b0Impl, c0, ha0, hq0Impl, rfl⟩ := hcmImpl
  obtain ⟨a, b, c, ha, hp, hq⟩ := isUnitEqZero (τ : ℂ) a0 b0Impl c0 ha0 hq0Impl
  have hτ : (τ : ℂ) ∈ HsInProof := τ.im_pos
  have hRangeNeSubtype : upperHalfPlaneOfComplex (τ : ℂ) ∈ F := by rw [unfoldUpperHalfPlaneEq]; exact hx
  obtain ⟨F', hFinrankIdentity_7, hDvdNeg, hdegImpl, hj, r, hGt_12, hr2Impl⟩ := hr F hF τ a b c hτ ha hp hq hRangeNeSubtype
  have hRingHomIdentity_7 : (a : ℂ) * τ ∈ HsInProof := by
    show 0 < ((a : ℂ) * τ).im
    have : ((a : ℂ) * (τ : ℂ)).im = (a : ℝ) * (τ : ℂ).im := by simp
    rw [this]
    exact mul_pos (by exact_mod_cast ha) τ.im_pos
  have hq' : ((a : ℂ) * τ) ^ 2 + (b : ℂ) * ((a : ℂ) * τ) + ((a * c : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (a : ℂ) * hq
  have hD : b ^ 2 - 4 * (a * c) = b ^ 2 - 4 * a * c := by ring
  have hsq : ∃ r ∈ F', r ^ 2 = ((b ^ 2 - 4 * (a * c) : ℤ) : ℂ) := ⟨r, hGt_12, by rw [hr2Impl, hD]⟩
  have hbdImpl := hC A B hA hU F' hDvdNeg ((a : ℂ) * τ) b (a * c) hRingHomIdentity_7 hq' hj hsq
  rw [hD] at hbdImpl
  set κ : ℤ := (3 - b) / 2 with hκ
  have hκ' : 2 * κ + b = 2 ∨ 2 * κ + b = 3 := by omega
  obtain ⟨hM, hP, hlo, hhi⟩ := JInvariantUnlikelyIntersections.J.hyNPos_3.2.2.2.1 τ a b c κ hτ ha.ne' hq hp hκ'
  have hrel := JInvariantUnlikelyIntersections.J.hyNPos_3.2.1.1 (JInvariantUnlikelyIntersections.J.matrixInProof_407 a b c κ) τ τ hτ hM
  rw [JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory.oneIdentity_115 hP] at hrel
  simp only [Nat.cast_one, one_pow, Int.ediv_one] at hrel
  rw [unfoldUpperHalfPlaneEq] at hrel
  set g := (JInvariantUnlikelyIntersections.J.matrixInProof_407 a b c κ).det with hg
  have h2 : (2 : ℝ) ≤ (g : ℝ) := le_trans (le_max_left _ _) hlo
  have h2' : 2 ≤ g := by exact_mod_cast h2
  refine ⟨g.toNat, by omega, ?_, hrel⟩
  have hCoeffLeN : ((g.toNat : ℕ) : ℝ) = (g : ℝ) := by
    have : ((g.toNat : ℕ) : ℤ) = g := Int.toNat_of_nonneg (by omega)
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) this
  rw [hCoeffLeN]
  have hLtOfLtOfLeIdentity_2 : (g : ℝ) ≤ ((|b ^ 2 - 4 * a * c| : ℤ) : ℝ) := by exact_mod_cast hhi
  exact le_trans hLtOfLtOfLeIdentity_2 (le_trans hbdImpl (logBound_43 (by linarith) B hdegImpl hC0Impl))

end

end JInvariantUnlikelyIntersections.G.MaxSynthPendingDepthMemZmultiplesTheory

namespace JInvariantUnlikelyIntersections.G

theorem subgroupInProof_74 (hr : IntermediateFieldFiniteDimensional_12) (hh : SubfieldIntermediateFieldCondition_2) : subgroupInProof_6 := MaxSynthPendingDepthMemZmultiplesTheory.subgroupInProof_122 hr hh

end JInvariantUnlikelyIntersections.G
