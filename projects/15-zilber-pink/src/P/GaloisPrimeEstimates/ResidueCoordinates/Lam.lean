module
public import P.GaloisPrimeEstimates.PrimeDigitElements.Small

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.BasisLamTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : BasisPrimesNeZeroData b c)

def lam : MixedSampleSpace → 𝓞 L := fun ω => ∑ k ∈ Finset.range G.n, (G.s : 𝓞 L) ^ k * lieLeNorm b (G.X k ω)

def top (j : ℕ) : MixedSampleSpace → expIdentity D (G.M 0) := fun ω =>
  expIdentity_2 b (G.M 0) (lam G ω + G.equivPerm_2 * lieLeNorm b (G.unpairPair j ω) + (G.S : 𝓞 L) * lieLeNorm b (G.ZcImpl j ω))

end ZeroFreeHalfPlane.Field.BasisLamTheory
