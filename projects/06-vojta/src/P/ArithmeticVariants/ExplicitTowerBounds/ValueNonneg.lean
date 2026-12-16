import P.ArithmeticVariants.ExplicitTowerBounds.TowerConditionTowerCondition2

namespace Arithmetic.PointsImpl.IterateZeroApplyLogHeightZeroTheory
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps

private theorem monotoneInProof_44 (hSLImpl : NumberFieldLogFinrankCondition) (F : Type) [Field F] [NumberField F] {B B' : ℕ}
    (h : B ≤ B') : sizeMvPolynomial B F ≤ sizeMvPolynomial B' F := by
  obtain ⟨-, hL⟩ := hSLImpl F
  obtain ⟨h1, hB, hm⟩ := hL B
  obtain ⟨-, hB', -⟩ := hL B'
  rw [hB, hB']
  exact mul_le_mul (by exact_mod_cast h) (hm B' h) (by linarith) (Nat.cast_nonneg _)

private theorem le_threshold (hSLImpl : NumberFieldLogFinrankCondition) (F : Type) [Field F] [NumberField F] (B : ℕ) :
    (B : ℝ) ≤ sizeMvPolynomial B F := by
  obtain ⟨-, hL⟩ := hSLImpl F
  obtain ⟨h1, hB, -⟩ := hL B
  rw [hB]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1

private theorem mulBoundInProof_366 (hSLImpl : NumberFieldLogFinrankCondition) (F : Type) [Field F] [NumberField F] (B c : ℕ) :
    (c : ℝ) * sizeMvPolynomial B F ≤ sizeMvPolynomial (c * B) F := by
  obtain ⟨-, hL⟩ := hSLImpl F
  obtain ⟨-, hB, hm⟩ := hL B
  obtain ⟨-, hCBound_2, -⟩ := hL (c * B)
  rw [hB, hCBound_2, ← mul_assoc]
  push_cast
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc
    simp
  · exact mul_le_mul_of_nonneg_left (hm _ (Nat.le_mul_of_pos_left B hc)) (by positivity)

theorem addBound_245 (hSLImpl : NumberFieldLogFinrankCondition) (F : Type) [Field F] [NumberField F] {m R a b : ℕ}
    (h : 2 * (m * a + (m + 2) * R) ≤ b) : (m : ℝ) * sizeMvPolynomial a F + (m + 2) * R ≤ sizeMvPolynomial b F := by
  set s := m * a + (m + 2) * R
  have h1 : (m : ℝ) * sizeMvPolynomial a F ≤ sizeMvPolynomial s F :=
    (mulBoundInProof_366 hSLImpl F a m).trans (monotoneInProof_44 hSLImpl F (Nat.le_add_right _ _))
  have h2 : ((m : ℝ) + 2) * R ≤ sizeMvPolynomial s F := by
    have := le_threshold hSLImpl F ((m + 2) * R)
    push_cast at this
    exact this.trans (monotoneInProof_44 hSLImpl F (Nat.le_add_left _ (m * a)))
  have h3 : ((2 : ℕ) : ℝ) * sizeMvPolynomial s F ≤ sizeMvPolynomial b F :=
    (mulBoundInProof_366 hSLImpl F s 2).trans (monotoneInProof_44 hSLImpl F h)
  push_cast at h3
  linarith

theorem valueNonneg_154 (hSLImpl : NumberFieldLogFinrankCondition) (F : Type) [Field F] [NumberField F] (B : ℕ) : 0 ≤ sizeMvPolynomial B F :=
  (Nat.cast_nonneg B).trans (le_threshold hSLImpl F B)

end Arithmetic.PointsImpl.IterateZeroApplyLogHeightZeroTheory
