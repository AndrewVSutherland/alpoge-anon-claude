module
public import Mathlib
public import P.GaloisGeometryBaseChange.IntegralBasisCoordinates.HouseBound

@[expose] public section

open NumberField
open scoped BigOperators Classical

noncomputable section

namespace ZeroFreeHalfPlane.Field

variable {L : Type*} [Field L] [NumberField L] {κ : Type*} [Fintype κ] [DecidableEq κ]

def toAffinePoint_3 (ω : Module.Basis κ ℤ (𝓞 L)) (y : κ → ℤ) : 𝓞 L :=
  ∑ j, y j • ω j

end ZeroFreeHalfPlane.Field
