import P.NumberFieldHouses.RestrictionOfScalars.NumberFieldBasisCondition2

noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

theorem cardLeFinrank_6 (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* WittVectorSubfieldCarrier P)) : s.card ≤ finrank ℚ 𝔽 := by
  have e : (𝓞 𝔽 →+* WittVectorSubfieldCarrier P) ≃ (𝓞 𝔽 →ₐ[ℤ] WittVectorSubfieldCarrier P) := RingHom.equivIntAlgHom _ _
  have : Finite (𝓞 𝔽 →+* WittVectorSubfieldCarrier P) := Finite.of_equiv _ e.symm
  calc s.card ≤ Nat.card (𝓞 𝔽 →+* WittVectorSubfieldCarrier P) :=
        (Nat.card_eq_finsetCard s).symm.trans_le (Finite.card_subtype_le _)
    _ = Nat.card (𝓞 𝔽 →ₐ[ℤ] WittVectorSubfieldCarrier P) := Nat.card_congr e
    _ ≤ finrank ℤ (𝓞 𝔽) := card_algHom_le_finrank ℤ (𝓞 𝔽) (WittVectorSubfieldCarrier P)
    _ = finrank ℚ 𝔽 := RingOfIntegers.rank 𝔽

end Arithmetic.AllDegreesForm
