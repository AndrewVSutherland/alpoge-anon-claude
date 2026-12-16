module
public import P.GaloisPrimeEstimates.ResidueCoordinates.BasisRepr

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

variable {O : Type} [CommRing O] {D : Type} [Fintype D] {T : Type} [Fintype T] {m : ℕ}

def euclideanSpaceSpace (b : Module.Basis D ℤ O) (ρ : T → O →+* ZMod m) (x : D → ZMod m) : T → ZMod m :=
  fun τ => ∑ j, x j * ρ τ (b j)

end ZeroFreeHalfPlane.Field
