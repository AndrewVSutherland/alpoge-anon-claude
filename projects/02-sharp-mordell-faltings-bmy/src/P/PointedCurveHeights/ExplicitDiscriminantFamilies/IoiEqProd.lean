import P.PointedCurveHeights.ExplicitDiscriminantFamilies.IoiConditionLift

noncomputable section

open NumberField Module Polynomial

namespace Arithmetic.MilnorWood.CosSinDistCondition
open CoversAndRothBounds

namespace IoiCondition

theorem normIdentity_85 {x y : ℂ} (hx : 1 - x ^ 2 ≠ 0) (hy : 1 - y ^ 2 ≠ 0) :
    ‖ioiCondition x - ioiCondition y‖ * (‖1 - x ^ 2‖ * ‖1 - y ^ 2‖) = 2 * (‖x - y‖ * ‖x + y‖) := by
  have h : (ioiCondition x - ioiCondition y) * ((1 - x ^ 2) * (1 - y ^ 2)) = 2 * ((x - y) * (x + y)) := by
    unfold ioiCondition
    field_simp
    ring
  simpa using congrArg norm h

theorem ioiEqUniv {d : ℕ} (w : Fin d → ℂ) :
    ∏ i, ∏ j ∈ Finset.Ioi i, ‖w i - w j‖ ^ 2 = ∏ i, ∏ j ∈ Finset.univ.erase i, ‖w i - w j‖ := by
  simpa using (congrArg norm (hrootsInjective.univEqIoi w)).symm

variable {n : ℕ} {t : ℂ} {z : Fin (n + 1) → ℂ}

theorem univEqNorm_3 (hn : 0 < n) (he : Even n) (ht : t ≠ 0)
    (hz : lift n t = ∏ i, (X - C (z i))) (i : Fin (n + 1)) :
    (∏ j ∈ Finset.univ.erase i, ‖ioiCondition (z i) - ioiCondition (z j)‖) * ‖1 - z i ^ 2‖ ^ n * (4 * ‖t‖) * ‖z i‖ *
      ‖1 + z i‖ ^ 2 = ‖1 - z i ^ 2‖ * (2 ^ (n + 1) * ‖t‖ ^ 2) * ‖n + 2 * z i - n * z i ^ 2‖ := by
  have h := Finset.prod_congr (s₁ := Finset.univ.erase i) rfl fun j _ =>
    normIdentity_85 (powNeZero_8 ht hz i) (powNeZero_8 ht hz j)
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at h
  have h1 := prodEqNorm_3 hz
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at h1
  have h2 := univEqNorm hn he ht hz i
  have h3 := univEqNorm_2 hz i
  rw [← h1]
  linear_combination (‖1 - z i ^ 2‖ * ‖z i‖ * ‖1 + z i‖ ^ 2) * h +
    (‖1 - z i ^ 2‖ * 2 ^ n * (‖z i‖ * ‖1 + z i‖ * ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖)) * h2 +
    (‖1 - z i ^ 2‖ * 2 ^ n * (2 * ‖t‖)) * h3

theorem ioiEqProd (hn : 0 < n) (he : Even n) (ht : t ≠ 0) (hz : lift n t = ∏ i, (X - C (z i))) :
    ‖t‖ * 4 ^ (2 * n + 1) * ∏ i, ∏ j ∈ Finset.Ioi i, ‖ioiCondition (z i) - ioiCondition (z j)‖ ^ 2 =
      (2 ^ (n + 1)) ^ (n + 1) * ∏ i, ‖n + 2 * z i - n * z i ^ 2‖ := by
  have h := Finset.prod_congr (s₁ := Finset.univ) rfl fun i _ => univEqNorm_3 hn he ht hz i
  simp only [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    prodEqNorm_5 hn hz, prodEqNorm_6 hz, prodEqNorm_3 hz] at h
  have h0 : 4 * ‖t‖ ^ (2 * n + 3) ≠ 0 := by positivity
  rw [ioiEqUniv fun i => ioiCondition (z i)]
  apply mul_left_cancel₀ h0
  linear_combination h

end IoiCondition

end Arithmetic.MilnorWood.CosSinDistCondition
