import P.AbcPolynomialMethod.FieldCountingCorollaries.CountingFieldsCondition
import Mathlib.Data.Set.Card.Arithmetic

section

noncomputable section
namespace ExplicitBounds.CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.CountingFieldsCondition_4
open CountingFields NumberField Module

def subfieldsInProof_3 (d D : ℕ) : Set Subfields := {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D}

def unramifiedOutsideWithLamIdentity (d m : ℕ) : Set Subfields :=
  {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}

theorem subfieldsInclusion (d D : ℕ) : subfieldsInProof_3 d D ⊆ unramifiedOutsideWithLamIdentity d D := by
  rintro K ⟨hd, hD⟩
  exact ⟨hd, fun p _ hp => hD ▸ Int.natCast_dvd.1 hp⟩

theorem subfieldsSubsetIcc (d : ℕ) (X : ℝ) :
    {K : Subfields | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} ⊆ ⋃ D ∈ Finset.Icc 1 ⌊X⌋₊,
        subfieldsInProof_3 d D := by
  rintro K ⟨hd, hX⟩
  have h0 : (discr K.1).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero K.1)
  have hcast : ((discr K.1).natAbs : ℝ) = |(discr K.1 : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  simp only [Set.mem_iUnion, Finset.mem_Icc]
  exact ⟨_, ⟨Nat.one_le_iff_ne_zero.2 h0, Nat.le_floor (hcast ▸ hX)⟩, hd, rfl⟩

end ExplicitBounds.CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.CountingFieldsCondition_4
