module
public import P.AbcPolynomialMethod.DerivativeIdealElimination.Factorial
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.RatFuncWittVector

@[expose] public section

noncomputable section
namespace Arithmetic.BinaryForms.MonicCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

def PrimeWittVectorCondition_27 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ) (S : Type) [CommRing S] [Algebra K S]
    (φ : idealMvPowerSeries K (depInProof 3 (m + 1)) →ₐ[K] S) (θ : WittVector p K) (e : ℕ),
    Pt.map (φ : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* S) (finrankIdentityDep p K m θ e) =
      WittVectorDegrees.arithmeticActionImpl (matrixInProof_236 θ)
        ![Pt.map (φ : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* S) (aevalIdentity p (depInProof 3 (m + 1)) K) 1 ^ e *
            Pt.map (φ : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* S) (aevalIdentity p (depInProof 3 (m + 1)) K) 2,
          Pt.map (φ : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* S) (aevalIdentity p (depInProof 3 (m + 1)) K) 0]

def PrimeCharPCondition_93 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K] (m q : ℕ)
    (θ : Fin q → WittVector p K) (μ₁ μ₂ T : ℕ) (Q : idealMvPowerSeries K (depInProof 2 (m + 1))),
    WittVectorDegrees.elimInProof_2 (fun v => matrixInProof_236 (θ v)) m μ₁ μ₂ T (rename (fun v : elimInr (depInProof 2 (m + 1)) => v.1) Q) →
    ∀ (v : Fin q) (e : ℕ), ¬ p ∣ e → ∀ (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) (a : ProjectiveVarietiesCondition (depInProof 3 (m + 1))),
      a ∈ (ev K _ (finrankIdentityDep p K m (θ v) e) (D p K I Q)).support →
      μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * XNeZeroWeightTheory.wt p I ≤ a (succPos m)

def PrimeFinsuppCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))),
    asIdealEqP p 1 a = (Finsupp.weight (WittVectorDegrees.depInProof_15 p) (a.mapDomain fun v : elimInr (depInProof 2 (m + 1)) => v.1) : ℝ) / (p : ℝ) ^ m

def ArithmeticMonicConditionCondition : Prop := ∀ q c m l : ℕ, PrimeCharPCondition_50 2 q c m l → PrimeInfiniteCondition q (c + 2) m l

end Arithmetic.BinaryForms.MonicCondition
