import P.AbcPolynomialMethod.ExplicitFieldCounting.BirationalData

section

namespace ExplicitBounds.CountingFieldsBounds.TowerConstants.ExplicitBoundsCountingFieldsBounds_10
open CountingFields _root_.AbcStatement

theorem towerBoundInProof_5 (h x : ℕ) : tower h x + 1 ≤ tower h (x + 1) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    show 2 ^ tower h x + 1 ≤ 2 ^ tower h (x + 1)
    have h₁ : 1 ≤ 2 ^ tower h x := Nat.one_le_two_pow
    have h₂ : 2 ^ (tower h x + 1) ≤ 2 ^ tower h (x + 1) := Nat.pow_le_pow_right two_pos ih
    rw [pow_succ] at h₂
    omega

theorem monotoneTower {h x y : ℕ} (hxy : x ≤ y) : tower h x ≤ tower h y := by
  induction h with
  | zero => exact hxy
  | succ h ih => exact Nat.pow_le_pow_right two_pos ih

theorem yLeTower (h x : ℕ) : x ≤ tower h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans (Nat.lt_two_pow_self).le

theorem towerBoundInProof_16 (h x : ℕ) : tower (h + 2) x ^ 2 ≤ tower (h + 2) (x + 1) := by
  show (2 ^ tower (h + 1) x) ^ 2 ≤ 2 ^ tower (h + 1) (x + 1)
  rw [← pow_mul]
  refine Nat.pow_le_pow_right two_pos ?_
  show 2 ^ tower h x * 2 ≤ 2 ^ tower h (x + 1)
  rw [← pow_succ]
  exact Nat.pow_le_pow_right two_pos (towerBoundInProof_5 h x)

theorem lamIdentityLeTower (g : ℕ) : lamIdentity_6 (fun g => tower 6 (7 * (g + 4) ^ 4)) g ≤
    tower 6 ((g + 2) ^ 27) := by
  show tower 6 (7 * ((g + 1) ^ 3 + 4) ^ 4) ≤ tower 6 ((g + 2) ^ 27)
  refine monotoneTower ?_
  have hy : 2 ≤ g + 2 := Nat.le_add_left 2 g
  have h₁ : (g + 1) ^ 3 + 4 ≤ (g + 2) ^ 3 := by ring_nf; omega
  have h₂ : 8 ≤ (g + 2) ^ 3 := by simpa using Nat.pow_le_pow_left hy 3
  have h₃ : (g + 2) ^ 15 ≤ (g + 2) ^ 24 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc 7 * ((g + 1) ^ 3 + 4) ^ 4 ≤ (g + 2) ^ 3 * ((g + 2) ^ 3) ^ 4 :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h₁ 4)
    _ = (g + 2) ^ 15 := by ring
    _ ≤ (g + 2) ^ 27 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem torsionBoundLeJump (g : ℕ) :
    torsionBoundImpl (lamIdentity_6 fun g => tower 6 (7 * (g + 4) ^ 4)) g ≤ tower 6 ((g + 2) ^ 27) := by
  show (g + 1) ^ (g + 3) * tower 6 (7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4) ≤ tower 6 ((g + 2) ^ 27)
  have hb : (g ^ 2 + 1) ^ 3 + 4 ≤ (g + 2) ^ 6 := by
    have h₁ : (g ^ 2 + 1) ^ 3 + 4 ≤ (g ^ 2 + 4) ^ 3 := by ring_nf; omega
    have h₂ : g ^ 2 + 4 ≤ (g + 2) ^ 2 := by ring_nf; omega
    calc (g ^ 2 + 1) ^ 3 + 4 ≤ ((g + 2) ^ 2) ^ 3 := h₁.trans (Nat.pow_le_pow_left h₂ 3)
      _ = (g + 2) ^ 6 := by ring
  have hx : 7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4 + 1 ≤ (g + 2) ^ 27 := by
    have hy : 2 ≤ g + 2 := Nat.le_add_left 2 g
    have h₂ : 8 ≤ (g + 2) ^ 3 := by simpa using Nat.pow_le_pow_left hy 3
    have h₃ : 1 ≤ (g + 2) ^ 24 := Nat.one_le_pow _ _ (by omega)
    calc 7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4 + 1 ≤ 7 * ((g + 2) ^ 6) ^ 4 + (g + 2) ^ 24 :=
          Nat.add_le_add (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left hb 4)) h₃
      _ = 8 * (g + 2) ^ 24 := by ring
      _ ≤ (g + 2) ^ 3 * (g + 2) ^ 24 := Nat.mul_le_mul_right _ h₂
      _ = (g + 2) ^ 27 := by ring
  have ha : (g + 1) * (g + 3) ≤ 7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4 := by
    have h₁ : g ^ 2 + 1 ≤ (g ^ 2 + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h₂ : (g ^ 2 + 1) ^ 3 + 4 ≤ ((g ^ 2 + 1) ^ 3 + 4) ^ 4 := Nat.le_self_pow (by norm_num) _
    nlinarith
  generalize 7 * ((g ^ 2 + 1) ^ 3 + 4) ^ 4 = x at hx ha
  have hp : (g + 1) ^ (g + 3) ≤ tower 6 x := by
    have h₁ : (g + 1) ^ (g + 3) ≤ 2 ^ ((g + 1) * (g + 3)) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    have h₂ : 2 ^ ((g + 1) * (g + 3)) ≤ 2 ^ tower 5 x :=
      Nat.pow_le_pow_right two_pos (ha.trans (yLeTower 5 x))
    exact h₁.trans h₂
  calc (g + 1) ^ (g + 3) * tower 6 x ≤ tower 6 x * tower 6 x := Nat.mul_le_mul_right _ hp
    _ = tower (4 + 2) x ^ 2 := (sq _).symm
    _ ≤ tower (4 + 2) (x + 1) := towerBoundInProof_16 4 x
    _ ≤ tower 6 ((g + 2) ^ 27) := monotoneTower hx

theorem countingFieldsBoundsAllCountsWith_4 {G G' : ℕ → ℕ} (hf : ∀ g, lamIdentity_6 G g ≤ G' g)
    (ht : ∀ g, torsionBoundImpl (lamIdentity_6 G) g ≤ G' g) (core : AtMostFinrankCondition G) :
        CountingFieldsBounds.AllCountsWith G' := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := CountingFieldsBounds.ArithmeticCondition_3.fieldCountAndTorsionBounds core
  exact ⟨fun g d hd m hm => CountingFieldsBounds.ArithmeticCondition_3.atMost (h₁ g d hd m hm) subset_rfl
    (CountingFieldsBounds.powBoundInProof_156 (hf g) (Nat.cast_nonneg m) _), fun g d hd D hD =>
    CountingFieldsBounds.ArithmeticCondition_3.atMost (h₂ g d hd D hD) subset_rfl (CountingFieldsBounds.powBoundInProof_156 (hf g)
        (Nat.cast_nonneg D) _), fun g d hd X
    hX => CountingFieldsBounds.ArithmeticCondition_3.atMost (h₃ g d hd X hX) subset_rfl
        (CountingFieldsBounds.powBoundInProof_156 (hf g) (zero_le_one.trans hX) _),
        fun g d a hd ha X hX => CountingFieldsBounds.ArithmeticCondition_3.atMost (h₄ g d a hd ha X hX) subset_rfl
            (CountingFieldsBounds.powBoundInProof_156 (hf g) (zero_le_one.trans hX) _),
    fun g l hl hg K _ _ hK => (h₅ g l hl hg K hK).trans
        (CountingFieldsBounds.powBoundInProof_156 (ht g) (abs_nonneg _) _)⟩

end ExplicitBounds.CountingFieldsBounds.TowerConstants.ExplicitBoundsCountingFieldsBounds_10

namespace ExplicitBounds.CountingFieldsBounds.TowerConstants

theorem explicitBoundsCountingFieldsBounds_3 : ExplicitBoundsCountingFieldsBounds_10 :=
  ExplicitBoundsCountingFieldsBounds_10.countingFieldsBoundsAllCountsWith_4 ExplicitBoundsCountingFieldsBounds_10.lamIdentityLeTower
      ExplicitBoundsCountingFieldsBounds_10.torsionBoundLeJump

end ExplicitBounds.CountingFieldsBounds.TowerConstants
