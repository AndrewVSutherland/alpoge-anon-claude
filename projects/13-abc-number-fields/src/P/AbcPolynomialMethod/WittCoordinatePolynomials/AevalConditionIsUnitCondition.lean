import P.AbcPolynomialMethod.WittCoordinatePolynomials.Point
import P.AbcPolynomialMethod.WittCoordinatePolynomials.AvoidsCenters

section

noncomputable section
namespace Arithmetic.V
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module AbcStatement
open Arithmetic.WittVectorMethod.Core (ModelInProof)

def derivationInProof_2 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim c x)

def evalDerivation {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S := a.eval₂ (derivationInProof_2 c x) Θ

def AevalCondition_2 {γ S : Type} [CommRing S] (I : Ideal (MvPolynomial γ ℤ)) (c : γ → S) : Prop :=
  ∀ g ∈ I, aeval c g = 0

def MvPolynomialAevalCondition_2 {σ F : Type} [Field F] [NumberField F] (e : ℕ) (r : ℝ) (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ r) ∧ eval t H = 0

def infinitePlaceMult_2 {F φ : Type} [Field F] [NumberField F] (β : φ → F) (a : InfinitePlace F → φ)
    (b : FinitePlace F → φ) :
    ℝ := -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ᶠ w : FinitePlace F,
        Real.log (w (β (b w))))

structure UniformlyEncardCondition (γ ι ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  z : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  β : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  monic : W.Monic

namespace UniformlyEncardCondition
variable {γ σ ν ζ φ : Type} (𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ)

def CharZeroMvPolynomialCondition_2 (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [Field S] (c : γ → S) (x : σ ⊕ ν → S) (Θ : S),
  AevalCondition_2 I c → derivationInProof_2 c x 𝒜.D ≠ 0 → evalDerivation c x Θ 𝒜.W = 0 →
      evalDerivation c x Θ (Polynomial.derivative 𝒜.W) ≠ 0

def SubfieldWittVectorCondition (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p)) (f : φ)
    (Q₀ : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : σ => n) (R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : Pt p (σ ⊕ ν) S)
      (Θ β : WittVector p S)
    (Z : Pt p ζ S), let c' := fun g => WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) S) (c g)
    (derivationInProof_2 c' x 𝒜.D).coeff 0 ≠ 0 → evalDerivation c' x Θ 𝒜.W = 0 →
    (∀ i, derivationInProof_2 c' x 𝒜.D * Z i = evalDerivation c' x Θ (𝒜.z f i)) → derivationInProof_2 c' x 𝒜.D * β =
        evalDerivation c' x Θ (𝒜.β f) →
    ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ =
        β.coeff 0 ^ p ^ (n - 1) * ev (ResidueGeometry.PrimeFieldClosure p) _ Z R

def AlgebraMapRedCondition (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p), AevalCondition_2 I c →
    ∃ (m : ℕ) (Q A : Fin m → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : σ => n)
        (R : Fin m → φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ζ => n)
      (h : MvPolynomial σ (ResidueGeometry.PrimeFieldClosure p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ grpOver p _ _ h = ∑ i,
          A i * Q i ∧
      ∀ i, A i ∈ submoduleDep p _ _ 1 k ∧ ∀ f, R i f ∈ submoduleDep p _ _ 1 k ∧ 𝒜.SubfieldWittVectorCondition p n c f (Q i) (R i f)

end UniformlyEncardCondition

def AevalConditionIsUnitCondition {γ Φ B : Type} {s : ℕ} (𝓜 : ModelInProof γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S), AevalCondition_2 I c →
    IsUnit (derivationInProof_2 c T 𝓜.dl) → evalDerivation c T Θ 𝓜.W = 0 →
        (∀ f, derivationInProof_2 c T 𝓜.dl * v f = evalDerivation c T Θ (𝓜.el f)) →
    IsUnit (evalDerivation c T Θ (Polynomial.derivative 𝓜.W)) ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.primrecGtUnpair_2 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, derivationInProof_2 c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * derivationInProof_2 c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) * derivationInProof_2 c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.primrecGtUnpair_2 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.primrecGtUnpair_2 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def AevalConditionIsUnitCondition_2 {γ Φ B : Type} {s : ℕ} (𝓜 : ModelInProof γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∃ a a' b e : Φ, ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S),
      AevalCondition_2 I c →
    IsUnit (derivationInProof_2 c T 𝓜.dl) → evalDerivation c T Θ 𝓜.W = 0 →
        (∀ f, derivationInProof_2 c T 𝓜.dl * v f = evalDerivation c T Θ (𝓜.el f)) →
    v a - v a' = Θ ∧ v b * derivationInProof_2 c T 𝓜.dl = 1 ∧
        v e * evalDerivation c T Θ (Polynomial.derivative 𝓜.W) = 1

end Arithmetic.V
