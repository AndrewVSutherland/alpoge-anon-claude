import P.AbcPolynomialMethod.FieldCountingCorollaries.ClassGroupTorsionWithCondition

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds.IsAlgClosedCharZeroCondition_6
open NumberField Module CountingFields

namespace CharZeroIsAlgClosedCondition_59

theorem pDivisibility_2 (d D : ℕ) :
    {K : Subfields | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D} ⊆
      {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ D} := by
  rintro K ⟨hd, hD⟩
  exact ⟨hd, fun p _ hp => hD ▸ Int.natCast_dvd.1 hp⟩

end CharZeroIsAlgClosedCondition_59

theorem hcardPDivisibility : UnramifiedOutsideWithDiscriminant := by
  intro C hC d g D hD
  obtain ⟨hfin, hcard⟩ := hC d g D hD
  have hsub := CharZeroIsAlgClosedCondition_59.pDivisibility_2 d D
  exact ⟨hfin.subset hsub, le_trans (Nat.cast_le.2 (Set.ncard_le_ncard hsub hfin)) hcard⟩

end ExplicitBounds.CountingFieldsBounds.IsAlgClosedCharZeroCondition_6
