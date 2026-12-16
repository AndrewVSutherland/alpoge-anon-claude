module
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OnePointInfty

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
namespace SubVecMulTheory
open RadialMetricAction IsCompleteCAT0 BinaryForms SubmoduleSystem.Sub FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem rangeIdentity_132 (a : ℕ → ℝ) (q : ℕ) :
    ∑ d ∈ Finset.range q, ∑ j ∈ Finset.range (d + 1), a j = ∑ j ∈ Finset.range q, (q - j : ℝ) * a j := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : ∀ j : ℕ, (((q + 1 : ℕ) : ℝ) - j) * a j = (q - j) * a j + a j := fun j => by push_cast; ring
    simp_rw [Finset.sum_range_succ (fun d => ∑ j ∈ Finset.range (d + 1), a j), ih, e, Finset.sum_add_distrib,
      Finset.sum_range_succ (fun j => ((q : ℝ) - j) * a j), sub_self, zero_mul, add_zero]

theorem rangeEqMul_2 (s : ℕ) : ∑ j ∈ Finset.range s, (j : ℝ) = s * (s - 1) / 2 := by
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem stepEqTop_5 {x : M.F} {R : ℕ} (h : IsIntegerStepWithin x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ :=
  top_le_iff.1 (h.2.1 ▸ x.anti ha)

theorem rangeIdentity_61 {x : M.F} {c : ℕ} (h : IsIntegerStepWithin x c) :
    ∑ j ∈ Finset.range (2 * c), (M.mass - rank (x.step (c - j))) = onePoint_11 x c := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← h.addEqRange]
  delta onePoint_11; push_cast; ring

theorem rangeIdentity_129 {x : M.F} {c : ℕ} (h : IsIntegerStepWithin x c) :
    ∑ j ∈ Finset.range (2 * c), (j : ℝ) * (M.mass - rank (x.step (c - j))) = onePoint_10 x c := by
  have h2 := h.powEqFinrank
  have h4 : ∑ i ∈ Finset.range (2 * c), (2 * (c - i : ℝ) - 1) * rank (x.step (c - i)) =
      (2 * c - 1) * ∑ i ∈ Finset.range (2 * c), rank (x.step (c - i)) -
        2 * ∑ i ∈ Finset.range (2 * c), (i : ℝ) * rank (x.step (c - i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h4] at h2
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, rangeEqMul_2]
  delta onePoint_10; push_cast at *
  linear_combination (-1 / 2 : ℝ) * h2 + ((2 * c - 1) / 2 : ℝ) * h.addEqRange

theorem rangeEqMul {x : M.F} {c : ℕ} (h : IsIntegerStepWithin x c) {q : ℕ} (hq : 2 * c ≤ q) :
    ∑ d ∈ Finset.range q, ∑ j ∈ Finset.range (d + 1), (M.mass - rank (x.step (c - j))) =
      q * onePoint_11 x c - onePoint_10 x c := by
  have hz : ∀ j ∈ Finset.Ico (2 * c) q, ((q : ℝ) - j) * (M.mass - rank (x.step (c - j))) = 0 := by
    intro j hj
    have : (2 * c : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.1 hj).1
    rw [stepEqTop_5 h (by linarith)]
    simp only [FiniteMassSubmoduleSystem.mass, sub_self, mul_zero]
  rw [rangeIdentity_132, ← Finset.sum_range_add_sum_Ico _ hq, Finset.sum_eq_zero hz, add_zero]
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, rangeIdentity_61 h, rangeIdentity_129 h]

end SubVecMulTheory
end ArithmeticProofFramework.ResidueGeometry
