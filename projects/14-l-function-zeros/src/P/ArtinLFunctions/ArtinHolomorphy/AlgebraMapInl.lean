module

public import P.RationalPointApproximation.PlaceApproximation.LocEqPos

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.PlaceApproximation.ClosedImpl
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem algebraMapInl_2 : AlgebraMapToExtCondition L := by
  obtain ⟨c₀, hc₀, hS⟩ := locEqPos (L := L)
  refine ⟨c₀, hc₀, fun h algebraMapInProof m0 hL => ⟨inlInProof_7 h.toExt, ?_⟩⟩
  intro p ι _ ℓ A R B ρ o E hA hρ ho ho' logHeightLeNum hpr hn hE hι hR hB hMulLeExp_5 hEqInProof_46 hLeTransIdentity_29 hAlgebraMapLeT
  obtain ⟨U, hlen, hb⟩ := hS h algebraMapInProof m0 hL p ι ℓ A R B ρ o E hA hρ ho ho' logHeightLeNum hpr hn hE hι hR hB hMulLeExp_5 hEqInProof_46
    hLeTransIdentity_29 hAlgebraMapLeT
  have kInProof : 0 < ρ := by linarith
  have hinv : ρ⁻¹ ≤ ρ / 2 := by
    rw [inv_le_iff_one_le_mul₀ kInProof]
    nlinarith
  exact ⟨U.s.toExtInProof_2, hlen, U.pEqZero (by linarith) hn (ho'.trans hinv) hb⟩

end ArtinLSeries.PlaceApproximation
