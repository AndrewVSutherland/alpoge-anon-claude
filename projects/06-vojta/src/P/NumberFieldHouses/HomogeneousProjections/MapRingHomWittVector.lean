import P.NumberFieldHouses.HomogeneousProjections.Lift
import P.NumberFieldHouses.EffectiveCurveHeights.ArithmeticCondition
import P.NumberFieldHouses.HomogeneousProjections.AdjoinRootDerivative

noncomputable section
namespace Arithmetic.IntegralPoints
open NumberField Polynomial ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials IsDedekindDomain
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)
open D (notAlgebraicIndependent isReducedIdeal primeWittVector)

section
variable {R : Type} [CommRing R]
structure DepTauCardDepData (a N : ℕ) (G : R[X][X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  wt : ∀ i, (G.coeff i).natDegree ≤ a * (N - i)
def idealEqLog (G H : R[X][X]) : R[X] := Algebra.norm R[X] (AdjoinRoot.mk G H)
def mvPolynomialInProof_125 (a N : ℕ) (G : R[X][X]) : MvPolynomial (Fin 3) R :=
  G.sum fun i c => c.sum fun j k => MvPolynomial.C k * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ i *
    MvPolynomial.X 2 ^ (2 * N * (a * N - a * i - j))
def matrixZMod (a N : ℕ) (G : R[X][X]) (m0 : R) : Fin 2 → MvPolynomial (Fin 5) R :=
  ![MvPolynomial.rename ![(0 : Fin 5), 1, 2] (mvPolynomialInProof_125 a N G),
    MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2]
end

structure DataImpl {K : Type} [Field K] (a N l : ℕ) (G : K[X][X]) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  shape : DepTauCardDepData a N G
  ne : idealEqLog G (derivative G) ≠ 0
  R : ∀ h : K[X], h ∣ idealEqLog G (derivative G) → h ∣ idealEqLog G ((l : K[X][X]) * derivative G - D.vandermondeGtDet G) →
    h.natDegree + N < (idealEqLog G (derivative G)).natDegree

def submoduleInProof_26 (a N : ℕ) : ℕ := 16 * a * N ^ 2
def algebraMapNeZero (a N : ℕ) : ℕ := submoduleInProof_26 a N * (a * N * (N - 1) + a + 2) + 2 * a * (N - 1)
def pImpl (a N : ℕ) : ℕ := submoduleInProof_26 a N * (a * N * (N - 1)) + algebraMapNeZero a N
def primeWittVector_2 (a N : ℕ) : ℕ := 300 * a ^ 2 * N ^ 5
def wt (a N : ℕ) : Fin 5 → ℝ := ![1, a, 1 / (2 * N), 1, 1]

def SubfieldSubmoduleDepCondition_2 (a N p : ℕ) [Fact p.Prime] (G : (WittVector p (PrimeFieldClosure p))[X][X]) (m0 : WittVector p (PrimeFieldClosure p))
    (ζ : Fin 5 → WittVector p (PrimeFieldClosure p)) : Prop :=
  ∃ P : idealMvPowerSeries (PrimeFieldClosure p) notAlgebraicIndependent, P ∈ submoduleDep p notAlgebraicIndependent (PrimeFieldClosure p) 1 (primeWittVector_2 a N) ∧ P ∈ submoduleDep p notAlgebraicIndependent (PrimeFieldClosure p) (wt a N) (pImpl a N) ∧
    P ∈ (Submodule.span (PrimeFieldClosure p) {grpOver p notAlgebraicIndependent (PrimeFieldClosure p) (MvPolynomial.X 0) ^ (pImpl a N + 1)} ⊔
        submoduleInProof_15 p (PrimeFieldClosure p) 2 (primeWittVector_2 a N)
          (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aevalIdentity p notAlgebraicIndependent (PrimeFieldClosure p)) (matrixZMod a N G m0 q))) *
      submoduleDep p notAlgebraicIndependent (PrimeFieldClosure p) 1 (primeWittVector_2 a N) ∧
    ev (PrimeFieldClosure p) notAlgebraicIndependent ζ P ≠ 0

structure ValuationCondition (a N l p : ℕ) [Fact p.Prime] (G : (WittVector p (PrimeFieldClosure p))[X][X]) (m0 : WittVector p (PrimeFieldClosure p))
    (ζ : Fin 5 → WittVector p (PrimeFieldClosure p)) : Prop where
  shape : DepTauCardDepData a N G
  data : DataImpl a N l (G.map (mapRingHom isReducedIdeal))
  vanishingIdealEqIdeal : Irreducible (G.map (mapRingHom (isReducedIdeal (p := p) (K := PrimeFieldClosure p))))
  metricStrictBound : (idealEqLog (G.map (mapRingHom isReducedIdeal)) (derivative (G.map (mapRingHom isReducedIdeal)))).eval
    (isReducedIdeal (ζ 0) / isReducedIdeal (ζ 2) ^ (2 * N)) ≠ 0
  x0 : isReducedIdeal (ζ 0) ≠ 0
  finsuppStrictBound : isReducedIdeal (ζ 2) ≠ 0
  m0' : isReducedIdeal m0 ≠ 0
  rel : ∀ q, MvPolynomial.eval ζ (matrixZMod a N G m0 q) = 0

def PrimeMvPolynomialCondition_2 : Prop := ∀ (a N l p : ℕ) [Fact p.Prime], primeWittVector_2 a N < p →
  ∀ (G : (WittVector p (PrimeFieldClosure p))[X][X]) (m0 : WittVector p (PrimeFieldClosure p)) (ζ : Fin 5 → WittVector p (PrimeFieldClosure p)),
    ValuationCondition a N l p G m0 ζ → SubfieldSubmoduleDepCondition_2 a N p G m0 ζ

def matrixInProof_188 {F : Type} [Field F] [NumberField F] (G : F[X][X]) : ℝ := ∑ i ∈ G.support, D.hU (G.coeff i)

def PolyIsHomogeneousCondition : Prop := ∀ (a N l d : ℕ) (F : Type) [Field F] [NumberField F] (G : F[X][X])
  (S : Finset (HeightOneSpectrum (𝓞 F))) (s t : F), Module.finrank ℚ F = d → DataImpl a N l G →
    Irreducible (G.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) → D.aevalIdentity_25 G t s = 0 →
    (∀ v ∉ S, v.valuation F t ≤ 1) →
    AbcStatement.ht t ≤ (30 * a * N ^ 2 * d : ℝ) ^ (17 * 10 ^ 7 * d) *
        (1 + matrixInProof_188 G + Real.log (l + 1) + Real.log |(discr F : ℝ)| + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) +
      (30 * a * N ^ 2 * d : ℝ) ^ (31 * 10 ^ 14 * d)
def LiftConditionCondition_4 : Prop := PrimeMvPolynomialCondition_2 → PolyIsHomogeneousCondition

end Arithmetic.IntegralPoints
