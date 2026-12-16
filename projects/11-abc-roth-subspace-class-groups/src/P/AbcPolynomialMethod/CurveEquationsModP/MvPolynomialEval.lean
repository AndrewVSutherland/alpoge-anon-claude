import P.AbcPolynomialMethod.CurveEquationsModP.PrimeIsAlgClosedCondition

noncomputable section
namespace ExplicitBounds.CurvesImpl
open Polynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

def explicitBoundsCurves_12 : Fin 3 → Fin 5 := ![0, 1, 2]

def elimInr_32 (l : Fin 5) (j : Fin 2) : elimInr explicitBoundsCurves_7 := ⟨(l, (j : ℕ)), j.isLt⟩

def mvPolynomialRename_5 (K : Type) [CommRing K] : mvPolynomialInProof_148 K →ₐ[K] idealMvPowerSeries K explicitBoundsCurves_7 :=
  MvPolynomial.rename fun v => elimInr_32 (explicitBoundsCurves_12 v.1) v.2

def coeffInProof_23 {p : ℕ} {K : Type} (ζ : Fin 5 → WittVector p K) : Fin 3 × Fin 2 → K :=
  fun v => (ζ (explicitBoundsCurves_12 v.1)).coeff v.2

def wittVector_78 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]
    (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) :
    Fin 2 → WittVector p (idealMvPowerSeries K explicitBoundsCurves_7) :=
  fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aevalIdentity p explicitBoundsCurves_7 K)
    (mvPolynomialInProof_122 G m0 q)

def mvPolynomialEval_16 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]
    (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (i : ℕ) : mvPolynomialInProof_148 K :=
  (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVectorMvPolynomial_3 p K)
    (mvPolynomialInProof_161 G)).coeff i

end ExplicitBounds.CurvesImpl
