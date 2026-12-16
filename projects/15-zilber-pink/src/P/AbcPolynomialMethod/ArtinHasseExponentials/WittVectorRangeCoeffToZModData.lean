module
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.DepRestrictSupport
import P.AbcPolynomialMethod.ArtinHasseExponentials.RangeCoeff

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

def rangeCoeff_3 (c : ℕ → ℕ) (n : ℕ) {S : Type} [CommRing S] (ξ : WittVector p S) (ν : S) : S :=
  ∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (p ^ n), (c i : S) * (ξ.coeff k * ν ^ p ^ k) ^ i

variable (p) in
structure WittVectorRangeCoeffToZModData (c : ℕ → ℕ) : Prop where
  zero : c 0 = 1
  one : c 1 = 1
  add : ∀ (S : Type) [CommRing S], (p : S) = 0 → ∀ (n : ℕ) (ν : S), ν ^ p ^ n = 0 →
    ∀ ξ η : WittVector p S,
    rangeCoeff_3 c n (ξ + η) ν = rangeCoeff_3 c n ξ ν * rangeCoeff_3 c n η ν

theorem rangeCoeffIdentity (c : ℕ → ℕ) (n : ℕ) {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')
    (ξ : WittVector p S) (ν : S) : f (rangeCoeff_3 c n ξ ν) = rangeCoeff_3 c n (WittVector.map f ξ) (f ν) := by
  simp only [rangeCoeff_3, map_prod, map_sum, map_mul, map_pow, map_natCast, WittVector.map_coeff]

theorem existsPowIdentityPadicInt : ∃ c, WittVectorRangeCoeffToZModData p c := by
  obtain ⟨b, h0, h1, hJImpl⟩ := PowCompXCompTheory.powIdentity_137 p
  refine ⟨fun i => (PadicInt.toZMod (b i)).val, by simp [h0, ZMod.val_one],
    by simp [h1, ZMod.val_one], fun S _ hS n ν hν ξ η => ?_⟩
  have := PowCompXCompTheory.rangeCoeffIdentity_2 h0 (hJImpl n)
    ((ZMod.castHom (ringChar.dvd hS) S).comp PadicInt.toZMod) hν ξ η
  simpa [rangeCoeff_3, PowCompXCompTheory.rangeCoeff_7, ← ZMod.natCast_val] using this

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
