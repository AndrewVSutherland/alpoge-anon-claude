module
public import P.ArithmeticVariants.ParameterDependence.WittVectorCardCondition

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.BlowupSubstitution
open MvPolynomial WittVectorDegrees ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.WittVectorMethod.CharPAuxiliary

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def SubalgebraEndMvPolynomialCondition {R : Type} [CommRing R] [Algebra K R] {s m : ℕ} (V : Submodule K R) (κ : ℕ) (q : mvPolynomialWittVector_2 R s m)
    (e : Fin s → ℤ) (ε N : ℕ) : Prop :=
  ∃ subalgebraEnd_3 : MvPolynomial (jacInProof s m) R, (∀ a, subalgebraEnd_3.coeff a ∈ V) ∧ PolynomialCondition (smoothTransitionLog p) κ subalgebraEnd_3 ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (x u' : Fin s → WittVector p A) (u : WittVector p A)
      (x' t : Fin s → A), (∀ i, (x i).coeff 0 * x' i = 1) → IsUnit (u.coeff 0) →
      (∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ ε) →
      (∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j) →
      u.coeff 0 ^ N * eval₂ f.toRingHom (fun v => (x v.1).coeff (v.2 + 1) * x' v.1 ^ p ^ (v.2 + 1 : ℕ)) q =
        eval₂ f.toRingHom (elimCoeff p u u' t) subalgebraEnd_3

def SubmoduleCoeffCondition_3 : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R) (q : mvPolynomialWittVector_2 R s m),
  (∀ b, q.coeff b ∈ V) → PolynomialCondition (analyticAtMatrix p) W q → SubalgebraEndMvPolynomialCondition p K V (2 * W) q 0 0 0

def SubmoduleCoeffCondition_2 : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R) (q : mvPolynomialWittVector_2 R s m),
  (∀ b, q.coeff b ∈ V) → PolynomialCondition (analyticAtMatrix p) W q → ∀ (e : Fin s → ℤ) (i₀ : Fin s) (N : ℕ), ¬ (p : ℤ) ∣ e i₀ →
    PolynomialCondition (mvPolynomialWittVector_3 p i₀) N (aevalInlIdentity p R m e i₀ q) → SubalgebraEndMvPolynomialCondition p K V (4 * W) q e 0 (min N W)

def SubmoduleCoeffCondition_4 : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R) (q : mvPolynomialWittVector_2 R s m),
  (∀ b, q.coeff b ∈ V) → PolynomialCondition (analyticAtMatrix p) W q → ∀ e : Fin s → ℤ, SubalgebraEndMvPolynomialCondition p K V (2 * W) q e 1 W

def CharPWittVectorCondition_2 : Prop := ∀ (A : Type) [CommRing A] [CharP A p] (m : ℕ) (e : ℤ) (x u u' : WittVector p A) (x' a : A),
  x.coeff 0 * x' = 1 → u.coeff 0 * a = 1 → (∀ j ≤ m, (x * u ^ (-e).toNat).coeff j = (u ^ e.toNat * u').coeff j) →
  ∀ j ≤ m, (WittVector.teichmuller p x' * x).coeff j =
    ((WittVector.teichmuller p a * u) ^ (e % (p : ℤ) ^ m).toNat *
      (WittVector.teichmuller p (x' * u.coeff 0 ^ e.toNat * a ^ (-e).toNat) * u')).coeff j

def MvPolynomialPolynomialCondition_9 : Prop := ∀ (R A ι κ : Type) [CommRing R] [CommRing A] (f : R →+* A) (d : ι → ℕ) (N : ℕ)
  (q : MvPolynomial ι R) (y : ι → A) (G : ι → MvPolynomial κ R) (z : κ → A) (i₀ : κ), PolynomialCondition d N q →
  (∀ v, z i₀ ^ d v * y v = eval₂ f z (G v)) →
  z i₀ ^ N * eval₂ f y q = eval₂ f z (∑ b ∈ q.support, C (q.coeff b) * X i₀ ^ (N - Finsupp.weight d b) *
    ∏ v ∈ b.support, G v ^ b v)

def GenMvPolynomialCondition : Prop := ∀ (s g ρ : ℕ) (R G : Type) [CommRing R] [Algebra K R] (T : Fin s → R) (gen : G → R)
  (δ : MvPolynomial (Fin s) K) (ω : Fin (ρ + 1) → R), ω 0 = 1 → IsUnit (aeval T δ) → δ.totalDegree ≤ g → 0 < g →
  (∀ x a, ∃ μ : Fin (ρ + 1) → MvPolynomial (Fin s) K, (∀ b, (μ b).totalDegree ≤ g) ∧
    aeval T δ * gen x * ω a = ∑ b, aeval T (μ b) * ω b) →
  ∃ Φ : TotalDegreeTopCondition K R s ((ρ + 1) * g ^ s), ∀ D, Φ.F D = (restrictTotalDegree G K D).map (aeval gen).toLinearMap

def CardConditionCondition_11 : Prop := CardCondition_3 p K → SubmoduleCoeffCondition_3 p K → SubmoduleCoeffCondition_2 p K → SubmoduleCoeffCondition_4 p K →
  GenMvPolynomialCondition K → WittVectorCardCondition p K

def ArithmeticSubmoduleMatrixCondition_14 : Prop := MvPolynomialPolynomialCondition_9 → SubmoduleCoeffCondition_3 p K

def ArithmeticSubmoduleMatrixCondition_9 : Prop := CharPWittVectorCondition_2 p → MvPolynomialPolynomialCondition_9 → SubmoduleCoeffCondition_2 p K

def ArithmeticSubmoduleMatrixCondition_7 : Prop := CharPWittVectorCondition_2 p → MvPolynomialPolynomialCondition_9 → SubmoduleCoeffCondition_4 p K

end Arithmetic.WittVectorMethod.BlowupSubstitution
