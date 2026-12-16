module
public import P.BombieriLangHeights.HeightTransferSites.SubringIsNoetherianRingCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.Neron.NumberFieldSubalgebraCondition_6

open NumberField

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def submonoidInProof_33 (B O : Subalgebra (𝓞 L) K) : Submonoid B where
  carrier := {s | (s : K) ≠ 0 ∧ (s : K)⁻¹ ∈ O}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by simpa using mul_ne_zero ha hb, ?_⟩
    simpa [mul_inv] using O.mul_mem hb' ha'
  one_mem' := ⟨by simp, by simpa using O.one_mem⟩

public theorem letISubalgebra : NumberFieldSubalgebraCondition_17 := by
  intro L K _ _ _ _ B O hB hBSubsetO hfr
  obtain ⟨-, -, hft, hsmImpl⟩ := hB
  letI : Algebra B O := (Subalgebra.inclusion hBSubsetO).toRingHom.toAlgebra
  haveI : IsScalarTower (𝓞 L) B O := IsScalarTower.of_algebraMap_eq fun r => rfl
  haveI : IsLocalization (submonoidInProof_33 B O) O := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨s, hs0, hSMemO⟩
      exact isUnit_iff_exists_inv.mpr ⟨⟨_, hSMemO⟩, Subtype.ext (show (s : K) * (s : K)⁻¹ = 1 from
        mul_inv_cancel₀ hs0)⟩
    · rintro ⟨z, hz⟩
      obtain ⟨b, hb, s, hs, hs0, hSMemO, rfl⟩ := hfr z hz
      exact ⟨(⟨b, hb⟩, ⟨⟨s, hs⟩, hs0, hSMemO⟩), Subtype.ext (show b * s⁻¹ * s = b by
        rw [mul_assoc, inv_mul_cancel₀ hs0, mul_one])⟩
    · intro x y h
      exact ⟨1, by rw [Subalgebra.inclusion_injective hBSubsetO h]⟩
  have h1 : Algebra.EssFiniteType B O := Algebra.EssFiniteType.of_isLocalization (S := O) (submonoidInProof_33 B O)
  have h2 : Algebra.FormallySmooth B O := Algebra.FormallySmooth.of_isLocalization (Rₘ := O) (submonoidInProof_33 B O)
  exact ⟨Algebra.EssFiniteType.comp (R := 𝓞 L) (S := B) (T := O),
    Algebra.FormallySmooth.comp (R := 𝓞 L) (A := B) (B := O)⟩

end Arithmetic.AbelianHeights.Neron.NumberFieldSubalgebraCondition_6
