module
public import P.NumberFieldHouses.CandidateOrderBounds.MaxCandidateOrder

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.BinaryForms
open Finset

private theorem rangeLePow_18 (d : ℝ) (hd : 1 ≤ d) (n : ℕ) :
    (d - 1) * ∑ i ∈ range (n + 1), (8 * d) ^ (i + 1) ≤ (d - 7 / 8) * (8 * d) ^ (n + 1) := by
  induction n with
  | zero => simp; nlinarith
  | succ n ih =>
    rw [sum_range_succ, mul_add]
    have hx : 0 ≤ (8 * d) ^ (n + 1) := by positivity
    have hpowImpl : (8 * d) ^ (n + 1 + 1) = (8 * d) ^ (n + 1) * (8 * d) := pow_succ _ _
    rw [hpowImpl]
    nlinarith

private theorem aevalIdentityLeMax (d K κ : ℝ) (hd : 1 ≤ d) (hK : 0 ≤ K) (hκ : 0 ≤ κ) (n : ℕ) :
    d * (K + κ) + (d - 1) * ∑ i ∈ range (n + 1), (8 * d) ^ (i + 1) * (K + κ + 1) ≤
      (8 * d) ^ (n + 1) * (K + κ + 1) * (d - 3 / 4) := by
  rw [← sum_mul]
  have hg := rangeLePow_18 d hd n
  have hE : 0 ≤ K + κ + 1 := by linarith
  have hx : 8 * d ≤ (8 * d) ^ (n + 1) := le_self_pow₀ (by linarith) (by omega)
  nlinarith [mul_le_mul_of_nonneg_right hg hE, mul_le_mul_of_nonneg_right hx hE]

private theorem addBound_326 (s m κ d q t : ℕ) (hd : 1 ≤ d) (hq : 3 ≤ q) :
    10 * d * (2 * submoduleMaxBeta_2 q m + 9 * d * q) ≤ arithmeticAbelianHeights_8 s m κ d q t := by
  have hr : 1 ≤ maxCandidateOrder q t ^ 4 := Nat.one_le_pow _ _ (by unfold maxCandidateOrder; positivity)
  have hE : 1 ≤ submoduleMaxBeta_5 q s (cardMaxCandidateOrder s q t) m κ := by unfold submoduleMaxBeta_5; omega
  have hx : 8 * d ≤ (8 * d) ^ (d + 1) := Nat.le_self_pow (by omega) _
  have hG : d ≤ submoduleMaxBeta_3 d q s (cardMaxCandidateOrder s q t) m κ (d + 1) := by
    simp only [submoduleMaxBeta_3]; nlinarith
  unfold arithmeticAbelianHeights_8 cardInProof
  set X := submoduleMaxBeta_4 s (cardMaxCandidateOrder s q t) m + submoduleMaxBeta q s (cardMaxCandidateOrder s q t) m
  set K' := submoduleMaxBeta_2 q m
  set G := submoduleMaxBeta_3 d q s (cardMaxCandidateOrder s q t) m κ (d + 1)
  set R := maxCandidateOrder q t ^ 4
  have h1 : 2 * K' + 9 * d * q ≤ 10 * q * (K' + X + G) := by nlinarith
  calc 10 * d * (2 * K' + 9 * d * q) ≤ 10 * d * (10 * q * (K' + X + G)) := by gcongr
    _ = 100 * d * q * 1 * (K' + X + G) := by ring
    _ ≤ 100 * d * q * R * (K' + X + G) := by gcongr
    _ = _ := by simp only [X]; ring

private theorem maxCandidateOrderNonneg (q t : ℕ) (hq : 3 ≤ q) (h o A J : ℝ) (w : IhCases (maxCandidateOrder q t) → ℝ)
    (hJImpl : 0 < J) (hh : 0 < h) (ho : 0 ≤ o) :
    0 ≤ maxBeta q (maxCandidateOrder q t) (betaInProof q (maxCandidateOrder q t) h o A J w) ∧
      maxBeta q (maxCandidateOrder q t) (betaInProof q (maxCandidateOrder q t) h o A J w) ≤ (h + o) / J := by
  have hr : (0 : ℝ) < maxCandidateOrder q t := by unfold maxCandidateOrder; push_cast; positivity
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  simp only [maxBeta, betaInProof]
  simp
  refine ⟨?_, ?_⟩
  · exact Or.inl (by positivity)
  have hβ : (maxCandidateOrder q t : ℝ) * ((q * h - A + o) / (maxCandidateOrder q t * J)) = (q * h - A + o) / J := by
    field_simp
  rw [hβ, ← add_div, div_div, div_le_div_iff₀ (by positivity) hJImpl]
  nlinarith [mul_nonneg (mul_nonneg ho hJImpl.le) (by linarith : (0 : ℝ) ≤ q - 2)]

theorem hdUnfold : MaxCandidateOrderInlCondition_2 := by
  intro d q t s m κ h o A w hd hq hh ho hsMem _ _ j hj1 hjd
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hJImpl : 0 < arithmeticInProof_25 d q m h := by unfold arithmeticInProof_25; positivity
  obtain ⟨hOneDivPosIdentity_2, hAevalEqPow⟩ := maxCandidateOrderNonneg q t hq h o A (arithmeticInProof_25 d q m h) w hJImpl hh ho
  have hk : 10 * (d : ℝ) * (2 * (submoduleMaxBeta_2 q m : ℝ) + 9 * d * q) ≤ (arithmeticAbelianHeights_8 s m κ d q t : ℝ) := by
    exact_mod_cast addBound_326 s m κ d q t hd hq
  simp only [inlInProof_4, submoduleMaxBeta_3, submoduleMaxBeta_5]
  push_cast
  set J := arithmeticInProof_25 d q m h with hJdef
  set χ := maxBeta q (maxCandidateOrder q t) (betaInProof q (maxCandidateOrder q t) h o A J w)
  set K := (submoduleMaxBeta q s (cardMaxCandidateOrder s q t) m : ℝ)
  set k := (arithmeticAbelianHeights_8 s m κ d q t : ℝ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hκ : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  set G := (8 * (d : ℝ)) ^ (i + 1) * (K + κ + 1)
  have hC := aevalIdentityLeMax d K κ hd' hK hκ i
  have hC0Impl : 0 ≤ d * (K + κ) + (d - 1) * ∑ x ∈ range (i + 1), (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1) := by
    have : 0 ≤ ∑ x ∈ range (i + 1), (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1) :=
      sum_nonneg fun x _ => by positivity
    have : (0 : ℝ) ≤ d - 1 := by linarith
    positivity
  refine ⟨mul_nonneg hC0Impl hOneDivPosIdentity_2, ?_⟩
  have hG : 8 ≤ G := by
    have h8Impl : 8 * (d : ℝ) ≤ (8 * d) ^ (i + 1) := le_self_pow₀ (by linarith) (by omega)
    have : 1 ≤ K + κ + 1 := by linarith
    nlinarith
  have hJLeLog : J ≤ h * k := by
    rw [hJdef, arithmeticInProof_25]
    nlinarith [mul_le_mul_of_nonneg_right hk hh.le]
  have hk0Impl : 0 < k := by
    have : 0 < 10 * (d : ℝ) * (2 * (submoduleMaxBeta_2 q m : ℝ) + 9 * d * q) := by
      have : (3 : ℝ) ≤ q := by exact_mod_cast hq
      positivity
    linarith
  have hKLeJ : 1 / k ≤ h / J := by
    rw [div_le_div_iff₀ hk0Impl hJImpl]
    linarith
  have hsize : (d * (K + κ) + (d - 1) * ∑ x ∈ range (i + 1), (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1)) * χ ≤
      G * (d - 3 / 4) * ((h + o) / J) :=
    mul_le_mul hC hAevalEqPow hOneDivPosIdentity_2 (by nlinarith)
  have key : G * (d - 3 / 4) * (h + o) + h ≤ G * (d * (h - o)) := by
    nlinarith [mul_le_mul_of_nonneg_left hsMem (by linarith : (0 : ℝ) ≤ G), mul_nonneg (by linarith : (0 : ℝ) ≤ G) ho,
      mul_nonneg (by linarith : (0 : ℝ) ≤ G - 2) hh.le]
  calc _ ≤ G * (d - 3 / 4) * ((h + o) / J) + h / J := add_le_add hsize hKLeJ
    _ = (G * (d - 3 / 4) * (h + o) + h) / J := by ring
    _ ≤ G * (d * (h - o)) / J := div_le_div_of_nonneg_right key hJImpl.le
    _ = G * (d * (h - o) / J) := by ring

end Arithmetic.BinaryForms
