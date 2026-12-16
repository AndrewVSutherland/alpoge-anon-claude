module
public import P.GaloisGaussianGeometry.BaseGeometryExistence.Pair
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ResidueGeometry

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

def expIdentity_2 (b : Module.Basis D ℤ O) (q : ℕ) (t : O) : expIdentity D q := fun j => ((b.repr t j : ℤ) : ZMod q)

def expIdentity_3 (b : Module.Basis D ℤ O) {q : ℕ} (x : expIdentity D q) (t : O) : expIdentity D q := x + expIdentity_2 b q t

def univSup_2 (b : Module.Basis D ℤ O) (t : O) : ℕ := Finset.univ.sup fun j => (b.repr t j).natAbs

def elimInProof_10 {q : ℕ} (Ω : ℕ) (x : expIdentity D q) : D → ℕ := fun j => (x j).val / Ω

end ZeroFreeHalfPlane.Field
