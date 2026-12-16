module
public import P.NumberFieldHouses.CandidateOrderBounds.MaxCandidateOrder

@[expose] public section

namespace Arithmetic.BinaryForms

namespace CardMaxCandidateOrderCondition

theorem addBound_404 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ a * b + 1 := by
  nlinarith

theorem addBound_261 {d q s l m κ j : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) (hj : j ≤ d + 1) :
    submoduleMaxBeta_3 d q s l m κ j ≤ submoduleMaxBeta q s l m + submoduleMaxBeta_3 d q s l m κ (d + 1) := by
  cases j with
  | zero =>
    have h : submoduleInProof_77 s l m ≤ submoduleMaxBeta_2 q m * submoduleInProof_77 s l m :=
      Nat.le_mul_of_pos_left _ (by unfold submoduleMaxBeta_2; positivity)
    simp only [submoduleMaxBeta_3, submoduleMaxBeta]
    omega
  | succ i =>
    have h : (8 * d) ^ (i + 1) ≤ (8 * d) ^ (d + 1) := Nat.pow_le_pow_right (by omega) hj
    simp only [submoduleMaxBeta_3]
    exact le_add_left (Nat.mul_le_mul_right _ h)

theorem mulLeAdd_42 {d q s l m κ : ℕ} (hd : 1 ≤ d) : 8 * d ≤ submoduleMaxBeta_3 d q s l m κ (d + 1) := by
  have h₁ : 8 * d ≤ (8 * d) ^ (d + 1) := Nat.le_self_pow (by omega) _
  have h₂ : 1 ≤ submoduleMaxBeta_5 q s l m κ := by unfold submoduleMaxBeta_5; omega
  simp only [submoduleMaxBeta_3]
  calc 8 * d ≤ (8 * d) ^ (d + 1) := h₁
    _ ≤ (8 * d) ^ (d + 1) * submoduleMaxBeta_5 q s l m κ := Nat.le_mul_of_pos_right _ h₂

end CardMaxCandidateOrderCondition

open CardMaxCandidateOrderCondition in
theorem maxCandidateOrderUnfold : CardMaxCandidateOrderCondition := by
  intro s m κ d q t hd hq
  have hr : 18 ≤ maxCandidateOrder q t := by unfold maxCandidateOrder; nlinarith
  have hl : 5 * s + 2 ≤ cardMaxCandidateOrder s q t := by
    have h : 5 ≤ 6 * (t + 1) * (q + 1) := by nlinarith
    have h' := Nat.mul_le_mul_right (s + 1) h
    unfold cardMaxCandidateOrder
    omega
  have hK : 12 ≤ submoduleMaxBeta_2 q m := by unfold submoduleMaxBeta_2; nlinarith
  have hlast := mulLeAdd_42 (q := q) (s := s) (l := cardMaxCandidateOrder s q t) (m := m) (κ := κ) hd
  have hC : arithmeticAbelianHeights_8 s m κ d q t = 100 * d * q * maxCandidateOrder q t ^ 4 *
      (submoduleMaxBeta_2 q m + submoduleMaxBeta_4 s (cardMaxCandidateOrder s q t) m + submoduleMaxBeta q s (cardMaxCandidateOrder s q t) m +
        submoduleMaxBeta_3 d q s (cardMaxCandidateOrder s q t) m κ (d + 1)) := rfl
  generalize maxCandidateOrder q t = r at hr hC ⊢
  generalize cardMaxCandidateOrder s q t = l at hl hC hlast ⊢
  generalize hS : submoduleMaxBeta_2 q m + submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m + submoduleMaxBeta_3 d q s l m κ (d + 1) = S at hC
  have hSK : submoduleMaxBeta_2 q m + submoduleMaxBeta_3 d q s l m κ (d + 1) ≤ S := by omega
  have hMvPolynomialIdentity_18 : ∀ j ≤ d, submoduleMaxBeta_3 d q s l m κ j ≤ S := fun j hj => by
    have := addBound_261 (s := s) (l := l) (m := m) (κ := κ) (by omega : 1 ≤ q) hd (by omega : j ≤ d + 1)
    omega
  have hr4 : r ^ 2 + 10 ≤ r ^ 4 := by nlinarith [pow_le_pow_left₀ (by omega : 0 ≤ 18) hr 2]
  generalize hR : r ^ 4 = R at hC hr4 ⊢
  have hS1 : 1 ≤ S := by omega
  have hR1 : 1 ≤ R := by omega
  have hDLtQ : 1 ≤ d * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hMulLeM : 1 ≤ q * R := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hP : 100 * R ≤ 100 * d * q * R := by
    rw [show 100 * d * q * R = 100 * R * (d * q) by ring]; exact Nat.le_mul_of_pos_right _ hDLtQ
  have hNatDegreeLeN : 100 * d ≤ 100 * d * q * R := by
    rw [show 100 * d * q * R = 100 * d * (q * R) by ring]; exact Nat.le_mul_of_pos_right _ hMulLeM
  have realInProof_31 : 100 * d * q ≤ 100 * d * q * R := Nat.le_mul_of_pos_right _ hR1
  have errInProof_14 : 100 * d * q * R ≤ arithmeticAbelianHeights_8 s m κ d q t := by rw [hC]; exact Nat.le_mul_of_pos_right _ hS1
  have hSC : S ≤ arithmeticAbelianHeights_8 s m κ d q t := by rw [hC]; exact Nat.le_mul_of_pos_left _ (by nlinarith)
  refine ⟨fun j hj => (hMvPolynomialIdentity_18 j hj).trans hSC, ?_, by omega, by omega, ?_, ?_, by omega, hl, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · have : m + 1 ≤ submoduleMaxBeta_2 q m := by unfold submoduleMaxBeta_2; nlinarith
    omega
  · have h := addBound_404 (a := 100 * d * q * R) (b := S) (by nlinarith) hS1
    rw [← hC] at h
    nlinarith
  · have h : 100 * d * q * R * (submoduleMaxBeta_2 q m + 8 * d) ≤ arithmeticAbelianHeights_8 s m κ d q t := by
      rw [hC]; exact Nat.mul_le_mul_left _ (by omega)
    nlinarith
