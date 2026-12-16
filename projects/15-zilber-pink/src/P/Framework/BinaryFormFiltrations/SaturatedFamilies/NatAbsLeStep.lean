module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubStep
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubIsCompl
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction
namespace BinaryForms
namespace SubSatTheory
open SubmoduleSystem SubmoduleSystem.Sub
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

section Cells
variable {c : TopIntSmulSubData M} {π : ℤ → M.toSubmoduleSystem.subalgebraEnd}

theorem subLeStep (evalDistinct : ∀ m, Sub.subInProof_3 (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) (n : ℕ) (m : ℤ) :
    Sub.subInProof_3 (π m) ⊤ ≤ ((n : ℝ≥0) • c.z).step (n * m) := by
  rw [evalDistinct]; refine inf_le_left.trans ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [L2Filtration.stepEqBot]
  · rw [L2Filtration.stepBoundInProof (by exact_mod_cast hn), NNReal.coe_natCast, mul_div_cancel_left₀ _ (by exact_mod_cast hn)]

theorem stepEqBot_12 (supportIdentity : ∀ m m', m ≠ m' → π m * π m' = 0)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.subInProof_3 (π i) ⊤) (n : ℕ) {m : ℤ} {b : ℝ} (hb : n * m < b) :
    (((n : ℝ≥0) • c.z).step b).subInProof_3 (π m) = ⊥ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, zero_mul] at hb
    simp [L2Filtration.stepEqBot, not_le.2 hb, SubmoduleSystem.Sub.subEqBot_5]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hle : ((n : ℝ≥0) • c.z).step b ≤ c.z.step (m + 1 : ℤ) := by
    rw [L2Filtration.stepBoundInProof (by exact_mod_cast hn), NNReal.coe_natCast, c.int.1]
    exact c.z.anti (Int.cast_le.2 (Int.lt_ceil.2 ((lt_div_iff₀ hn').2 (by linarith))))
  refine le_bot_iff.1 ((Sub.galoisConnectionSub _).le_iff_le.2 (hle.trans ?_))
  rw [steps]; refine iSup₂_le fun i hi => (Sub.galoisConnectionSub _).le_iff_le.1 ?_
  rw [← Sub.mulIdentity_15, supportIdentity m i (by omega), Sub.botIdentity]

theorem stepBoundInProof_26 (supportIdentity : ∀ m m', m ≠ m' → π m * π m' = 0)
    (total : ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, π m = 1)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.subInProof_3 (π i) ⊤) {x y : M.F} {n : ℕ}
    (h : ∀ (m : ℤ) a, (x.step a).subInProof_3 (π m) ≤ y.step (a + n * m)) (a b : ℝ) :
    x.step a ⊓ ((n : ℝ≥0) • c.z).step b ≤ y.step (a + b) := by
  refine (Sub.aIdentity_4 _).symm.le.trans (total ▸ sumLeB fun m _ => ?_)
  by_cases hm : (n : ℝ) * m < b
  · exact ((Sub.galoisConnectionSub _).monotone_l inf_le_right).trans
      ((stepEqBot_12 supportIdentity steps n hm).le.trans bot_le)
  · exact ((Sub.galoisConnectionSub _).monotone_l inf_le_left).trans ((h m a).trans (y.anti (by linarith)))

theorem natAbsLeStep (evalDistinct : ∀ m, Sub.subInProof_3 (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) {x : M.F}
    (keep : ∀ a m, (x.step a).subInProof_3 (π m) ≤ x.step a) (n : ℕ) (m : ℤ) (a : ℝ) :
    ((x.shift (n * m : ℤ)).step a).subInProof_3 (π m) ≤ (x ⊞₂ (n : ℝ≥0) • c.z).step a := by
  rw [L2Filtration.natAbsEqStep]
  refine (le_inf (keep _ m) (((Sub.galoisConnectionSub _).monotone_l le_top).trans (subLeStep evalDistinct n m))).trans ?_
  convert L2Filtration.stepBoundInProof_3 x _ (a - ((n * m : ℤ) : ℝ)) (n * m) using 2; push_cast; ring
end Cells
end SubSatTheory
end BinaryForms
end ArithmeticProofFramework
