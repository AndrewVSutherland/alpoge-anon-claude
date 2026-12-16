module
public import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RelNorm

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module AbcStatement
open Arithmetic.modularFormCard (varLocalHeight logDiscr)

def AevalCondition_11 {ι S : Type} [CommRing S] (I : Ideal (MvPolynomial ι ℤ)) (x : ι → S) : Prop := ∀ g ∈ I, aeval x g = 0

def infinitePlaceMult_2 {F φ : Type} [Field F] [NumberField F] (β : φ → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ) :
    ℝ := -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ᶠ w : FinitePlace F, Real.log (w (β (b w))))

def mvPolynomialIteratedPreimage {ι ζ φ : Type} (p : ℕ) [Fact p.Prime] (z : φ → ζ → ι) (β : φ → ι)
    (R : φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ζ => 2) (x : Pt p ι (ResidueGeometry.PrimeFieldClosure p)) (f : φ) : ResidueGeometry.PrimeFieldClosure p :=
  (x (β f)).coeff 0 ^ p * ev (ResidueGeometry.PrimeFieldClosure p) _ (fun i => x (z f i)) (R f)

def PrimeSubfieldCondition_8 {ι ζ φ : Type} (I : Ideal (MvPolynomial ι ℤ)) (z : φ → ζ → ι) (β : φ → ι) (k : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : Pt p ι (ResidueGeometry.PrimeFieldClosure p), AevalCondition_11 I x₀ → (∀ f, (x₀ (β f)).coeff 0 ≠ 0) →
    ∃ R : φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ζ => 2, (∀ f, R f ∈ submoduleDep p _ _ 1 k) ∧ (∀ f, mvPolynomialIteratedPreimage p z β R x₀ f ≠ 0) ∧
      ∀ x : Pt p ι (ResidueGeometry.PrimeFieldClosure p), AevalCondition_11 I x → (∀ f, (x (β f)).coeff 0 ≠ 0) → ∀ f f', mvPolynomialIteratedPreimage p z β R x f = mvPolynomialIteratedPreimage p z β R x f'

def IdealMvPolynomialCondition_17 : Prop :=
  ∀ (ι ζ φ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] (I : Ideal (MvPolynomial ι ℤ)) (z : φ → ζ → ι) (β : φ → ι)
    (k : ℕ), PrimeSubfieldCondition_8 I z β k → ∀ (d : ℕ), ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ ρ > (0 : ℝ),
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (J : ℝ) (t : ι → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), logDiscr F ≤ ρ * J → AevalCondition_11 I t →
        (∀ l, ht (t l) ≤ C * J) → (∀ f, t (β f) ≠ 0) → (∀ (w : FinitePlace F) i, w (t (z (b w) i)) ≤ 1) →
        (∀ (v : InfinitePlace F) i, v (t (z (a v) i)) ≤ Real.exp (ρ * J)) →
        infinitePlaceMult_2 (fun f => t (β f)) a b < δ * J

def AevalConditionInrCondition {ι ι' : Type} (I : Ideal (MvPolynomial (ι ⊕ ι') ℤ)) : Prop :=
  ∀ (K : Type) [Field K] (x : ι ⊕ ι' → K), AevalCondition_11 I x →
    ∀ l, x (.inr l) ∈ Subfield.closure (Set.range fun i => x (.inl i))

def PrimeSubfieldCondition_30 {ι ι' : Type} (I : Ideal (MvPolynomial (ι ⊕ ι') ℤ)) (u : ι) (k : ℕ) (τ : ι → ℝ) (γ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : Pt p (ι ⊕ ι') (ResidueGeometry.PrimeFieldClosure p), AevalCondition_11 I x₀ →
    ∃ P R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => 2, P ∈ submoduleDep p _ _ τ γ ∧ P ∈ submoduleDep p _ _ 1 k ∧ R ∈ submoduleDep p _ _ 1 k ∧
      ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => x₀ (.inl l)) P ≠ 0 ∧
      ∀ x : Pt p (ι ⊕ ι') (ResidueGeometry.PrimeFieldClosure p), AevalCondition_11 I x →
        ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => x (.inl l)) P =
          (x (.inl u)).coeff 0 ^ p * ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => x (.inl l)) R

def IdealMvPolynomialCondition_91 : Prop :=
  ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (I : Ideal (MvPolynomial (ι ⊕ ι') ℤ)) (u : ι) (k d : ℕ), 0 < k →
    AevalConditionInrCondition I → ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (J γ : ℝ) (x : ι → 𝓞 F) (t : ι' → F) (τ : ι → ℝ), logDiscr F ≤ ρ * J →
        AevalCondition_11 I (Sum.elim (fun l => (x l : F)) t) → (∀ l, varLocalHeight (x l) ≤ τ l * J ∧ τ l ≤ k) → 0 ≤ γ →
        PrimeSubfieldCondition_30 I u k τ γ → intLogHeight (Algebra.norm ℤ (x u)) < (d * γ + 1 / k) * J

end Arithmetic.CurveReduction
