module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.Point
public import P.FixedDegreeWittMethod.CharacteristicPElimination.ClsArg

@[expose] public section

noncomputable section
namespace Arithmetic.V
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module AbcStatement
open Arithmetic.WittVectorMethod.Core (ModelInProof)

def derivationInProof_2 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim c x)

def evalDerivation {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S := a.eval₂ (derivationInProof_2 c x) Θ

def AevalCondition_2 {γ S : Type} [CommRing S] (I : Ideal (MvPolynomial γ ℤ)) (c : γ → S) : Prop := ∀ g ∈ I, aeval c g = 0

def MvPolynomialAevalCondition_2 {σ F : Type} [Field F] [NumberField F] (e : ℕ) (r : ℝ) (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ r) ∧ eval t H = 0

def infinitePlaceMult_2 {F φ : Type} [Field F] [NumberField F] (β : φ → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ) :
    ℝ := -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ᶠ w : FinitePlace F, Real.log (w (β (b w))))

structure UniformlyEncardCondition (γ ι ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  z : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  β : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  monic : W.Monic

namespace UniformlyEncardCondition
variable {γ σ ν ζ φ : Type} (𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ)

def CharZeroMvPolynomialCondition_2 (I : Ideal (MvPolynomial γ ℤ)) : Prop := ∀ (S : Type) [Field S] (c : γ → S) (x : σ ⊕ ν → S) (Θ : S),
  AevalCondition_2 I c → derivationInProof_2 c x 𝒜.D ≠ 0 → evalDerivation c x Θ 𝒜.W = 0 → evalDerivation c x Θ (Polynomial.derivative 𝒜.W) ≠ 0

def SubfieldWittVectorCondition (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p)) (f : φ)
    (Q₀ : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : σ => n) (R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : Pt p (σ ⊕ ν) S) (Θ β : WittVector p S)
    (Z : Pt p ζ S), let c' := fun g => WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) S) (c g)
    (derivationInProof_2 c' x 𝒜.D).coeff 0 ≠ 0 → evalDerivation c' x Θ 𝒜.W = 0 →
    (∀ i, derivationInProof_2 c' x 𝒜.D * Z i = evalDerivation c' x Θ (𝒜.z f i)) → derivationInProof_2 c' x 𝒜.D * β = evalDerivation c' x Θ (𝒜.β f) →
    ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * ev (ResidueGeometry.PrimeFieldClosure p) _ Z R

def AlgebraMapRedCondition (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p), AevalCondition_2 I c →
    ∃ (m : ℕ) (Q A : Fin m → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : σ => n) (R : Fin m → φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ζ => n)
      (h : MvPolynomial σ (ResidueGeometry.PrimeFieldClosure p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ grpOver p _ _ h = ∑ i, A i * Q i ∧
      ∀ i, A i ∈ submoduleDep p _ _ 1 k ∧ ∀ f, R i f ∈ submoduleDep p _ _ 1 k ∧ 𝒜.SubfieldWittVectorCondition p n c f (Q i) (R i f)

def NumberFieldInfinitePlaceCondition_17 (I : Ideal (MvPolynomial γ ℤ)) (d e : ℕ) (δ C : ℝ) : Prop := ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 + Real.log |(discr F : ℝ)| ≤ ρ * J → AevalCondition_2 I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → derivationInProof_2 c t 𝒜.D ≠ 0 → evalDerivation c t ϑ 𝒜.W = 0 → (∀ f, evalDerivation c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i, w (evalDerivation c t ϑ (𝒜.z (b w) i) / derivationInProof_2 c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i, v (evalDerivation c t ϑ (𝒜.z (a v) i) / derivationInProof_2 c t 𝒜.D) ≤ 1) →
      δ * J ≤ infinitePlaceMult_2 (fun f => evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) a b →
      MvPolynomialAevalCondition_2 e (r * J) fun l => t (.inl l)
end UniformlyEncardCondition

def IdealMvPolynomialCondition_21 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d : ℕ), q 𝒜.W.natDegree → 0 < n → 𝒜.CharZeroMvPolynomialCondition_2 I → 𝒜.AlgebraMapRedCondition I n k e →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, 𝒜.NumberFieldInfinitePlaceCondition_17 I d e δ C

def AevalConditionIsUnitCondition {γ Φ B : Type} {s : ℕ} (𝓜 : ModelInProof γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S), AevalCondition_2 I c →
    IsUnit (derivationInProof_2 c T 𝓜.dl) → evalDerivation c T Θ 𝓜.W = 0 → (∀ f, derivationInProof_2 c T 𝓜.dl * v f = evalDerivation c T Θ (𝓜.el f)) →
    IsUnit (evalDerivation c T Θ (Polynomial.derivative 𝓜.W)) ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.primrecGtUnpair_2 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, derivationInProof_2 c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * derivationInProof_2 c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) * derivationInProof_2 c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.primrecGtUnpair_2 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.primrecGtUnpair_2 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def AevalConditionIsUnitCondition_2 {γ Φ B : Type} {s : ℕ} (𝓜 : ModelInProof γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∃ a a' b e : Φ, ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S), AevalCondition_2 I c →
    IsUnit (derivationInProof_2 c T 𝓜.dl) → evalDerivation c T Θ 𝓜.W = 0 → (∀ f, derivationInProof_2 c T 𝓜.dl * v f = evalDerivation c T Θ (𝓜.el f)) →
    v a - v a' = Θ ∧ v b * derivationInProof_2 c T 𝓜.dl = 1 ∧ v e * evalDerivation c T Θ (Polynomial.derivative 𝓜.W) = 1

def ModelIdealCondition_9 (𝒟 : Set ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ModelInProof γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    0 < s → AevalConditionIsUnitCondition 𝓜 I → AevalConditionIsUnitCondition_2 𝓜 I →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ, ∀ d ∈ 𝒟, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
          AevalCondition_2 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
          derivationInProof_2 c t 𝓜.dl ≠ 0 → evalDerivation c t ϑ 𝓜.W = 0 → (∀ f, derivationInProof_2 c t 𝓜.dl * v f = evalDerivation c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J ≤ infinitePlaceMult (fun β => (v (𝓜.primrecGtUnpair_2 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
            MvPolynomialAevalCondition_2 e (r * J) t

def LiftCountCondition_2 : Prop := ArithmeticCondition_64 → IdealMvPolynomialCondition_21 (· = 1)
def ArithmeticAbelianHeightsCondition_5 : Prop := IdealMvPolynomialCondition_21 (· = 1) → IdealMvPolynomialCondition_21 fun _ => True
def SideConditionFramesCondition : Prop := (IdealMvPolynomialCondition_21 fun _ => True) → ModelIdealCondition_9 Set.univ
def ArgCondition_4 : Prop := ∀ 𝒟, ModelIdealCondition_9 𝒟 → MatrixDetNumberFieldCondition 𝒟

theorem maxField (mvPolynomialDistinct : LiftCountCondition_2) (cover : ArithmeticAbelianHeightsCondition_5) (model : SideConditionFramesCondition) (field : ArgCondition_4) :
    UnivDualConditionCondition_2 := fun maxInProof_9 => field _ (model (cover (mvPolynomialDistinct maxInProof_9)))

theorem pairCondition_4 (h : PairCondition_4) : PairCondition_2 := fun P m k N f hf d ε hε =>
  let ⟨U, hU⟩ := h P m k N f hf ε hε
  let ⟨C, hC⟩ := hU d
  ⟨U, C, hC⟩

end Arithmetic.V
