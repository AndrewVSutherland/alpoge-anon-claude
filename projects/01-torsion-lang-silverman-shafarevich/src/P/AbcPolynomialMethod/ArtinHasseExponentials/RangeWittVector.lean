import P.AbcPolynomialMethod.ArtinHasseExponentials.LiftIdentity

noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepWittVectorTheory_2
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

variable (p) in
def wittVector_28 {S : Type} [CommRing S] (i : ℕ) (ξ : WittVector p S) : WittVector p S :=
  (⇑(WittVector.frobenius (p := p) (R := S)))^[i] ξ

variable (dep : ι → ℕ) (c : ℕ → ℕ) (K : Type) [CommRing K] in
def depInProof_26 (y : Pt p ι K) : idealMvPowerSeries K dep :=
  ∏ β : elimInr dep, rangeCoeff_3 c (dep β.1.1)
    (WittVector.map (C : K →+* idealMvPowerSeries K dep) (wittVector_28 p (dep β.1.1 - 1 - β.1.2) (y β.1.1))) (X β)

variable {dep : ι → ℕ} (c : ℕ → ℕ) {K A : Type} [CommRing K] [CommRing A] [Algebra K A] in
def rangeWittVector_2 (D : ℕ) (n : elimInr dep → ℕ → A) (β : elimInr dep) (ξ : WittVector p K) : A :=
  ∏ i ∈ Finset.range D, rangeCoeff_3 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (-wittVector_28 p i ξ)) (n β i)

end Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepWittVectorTheory_2
