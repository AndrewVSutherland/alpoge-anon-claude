import P.AbcPolynomialMethod.FieldCountingCorollaries.ClassGroupTorsionWithCondition
import Mathlib.Data.Set.Card.Arithmetic

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds.IsAlgClosedCharZeroCondition_6
open NumberField Module CountingFields

namespace AtMostFinrankCondition_2

def subfieldsInProof_4 (d D : ℕ) : Set Subfields := {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D}

theorem subfieldsSubsetIcc (d : ℕ) (X : ℝ) :
    {K : Subfields | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} ⊆
      ⋃ D ∈ Finset.Icc 1 ⌊X⌋₊, subfieldsInProof_4 d D := by
  rintro K ⟨hd, hX⟩
  have h0 : (discr K.1).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero K.1)
  have hcast : ((discr K.1).natAbs : ℝ) = |(discr K.1 : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  simp only [Set.mem_iUnion, Finset.mem_Icc]
  exact ⟨_, ⟨Nat.one_le_iff_ne_zero.2 h0, Nat.le_floor (hcast ▸ hX)⟩, hd, rfl⟩

end AtMostFinrankCondition_2

open AtMostFinrankCondition_2 in
theorem castNonnegIcc : DiscriminantMultiplicityWithNearly := by
  intro C hC d g X hX
  set ε : ℝ := 1 / (g + 1 : ℝ)
  have hε : 0 ≤ ε := by positivity
  have hC0Impl : (0 : ℝ) ≤ C d g := Nat.cast_nonneg _
  have hsub := subfieldsSubsetIcc d X
  have hfin : (⋃ D ∈ Finset.Icc 1 ⌊X⌋₊, subfieldsInProof_4 d D).Finite :=
    (Finset.Icc 1 ⌊X⌋₊).finite_toSet.biUnion fun D hD => (hC d g D (Finset.mem_Icc.1 hD).1).1
  refine ⟨hfin.subset hsub, ?_⟩
  have hsum : ∀ D ∈ Finset.Icc 1 ⌊X⌋₊, ((subfieldsInProof_4 d D).ncard : ℝ) ≤ C d g * X ^ ε :=
      fun D hD => by
    have hDX : (D : ℝ) ≤ X := (Nat.cast_le.2 (Finset.mem_Icc.1 hD).2).trans
        (Nat.floor_le (by linarith))
    exact (hC d g D (Finset.mem_Icc.1 hD).1).2.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hDX hε) hC0Impl)
  calc (({K : Subfields | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X}).ncard : ℝ)
      ≤ ((⋃ D ∈ Finset.Icc 1 ⌊X⌋₊, subfieldsInProof_4 d D).ncard : ℝ) :=
        Nat.cast_le.2 (Set.ncard_le_ncard hsub hfin)
    _ ≤ ∑ D ∈ Finset.Icc 1 ⌊X⌋₊, ((subfieldsInProof_4 d D).ncard : ℝ) := by
        exact_mod_cast Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ dataInProof_11 ∈ Finset.Icc 1 ⌊X⌋₊, (C d g : ℝ) * X ^ ε := Finset.sum_le_sum hsum
    _ = (⌊X⌋₊ : ℝ) * (C d g * X ^ ε) := by simp
    _ ≤ X * (C d g * X ^ ε) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (mul_nonneg hC0Impl (by positivity))
    _ = C d g * X ^ (1 + ε) := by rw [Real.rpow_add (by linarith), Real.rpow_one]; ring

end ExplicitBounds.CountingFieldsBounds.IsAlgClosedCharZeroCondition_6
