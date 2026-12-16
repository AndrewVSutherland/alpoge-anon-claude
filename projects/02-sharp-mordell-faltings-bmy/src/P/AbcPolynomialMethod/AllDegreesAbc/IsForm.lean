import P.AbcPolynomialMethod.AllDegreesAbc.NumberFieldCardCondition

open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField modularFormCard Arithmetic.AllDegreesForm Module IsDedekindDomain

section ExpSymSubmoduleValuationSubringData
variable (p : ℕ) [Fact p.Prime] (n : ℕ) {ι κ Ψ : Type}
abbrev ExpSymSubmoduleValuationSubringData (ι : Type) : Type := idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n
def symbol (f : MvPolynomial ι ℤ) : WittVector p (ExpSymSubmoduleValuationSubringData p n ι) :=
  eval₂ (Int.castRingHom _) (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) f
def mvPolynomialSubfield (f : MvPolynomial ι ℤ) : ExpSymSubmoduleValuationSubringData p n ι := grpOver p _ _ (map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) f)
def submoduleInProof_57 (k : ℕ) (ρ : κ → MvPolynomial ι ℤ) : Submodule (ResidueGeometry.PrimeFieldClosure p) (ExpSymSubmoduleValuationSubringData p n ι) :=
  submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k (fun i => symbol p n (ρ i)) * submoduleDep p _ _ 1 k
def InfinitePlaceFinitePlaceCondition (k : ℕ) (ρ : κ → MvPolynomial ι ℤ) (w : ι → ℕ) (Λ : MvPolynomial ι ℤ) (μ : Ψ → MvPolynomial ι ℤ) (m : Ψ → ℕ)
    (use : Finset Ψ) (E : ℕ) (P : ExpSymSubmoduleValuationSubringData p n ι) : Prop :=
  mvPolynomialSubfield p n Λ * P ∈ (⨆ ψ ∈ use, Submodule.span (ResidueGeometry.PrimeFieldClosure p) {mvPolynomialSubfield p n (μ ψ)} *
    (submoduleDep p _ _ 1 k ⊓ submoduleDep p _ _ (fun l => (w l : ℝ)) ((E : ℝ) - m ψ))) ⊔ submoduleInProof_57 p n k ρ
end ExpSymSubmoduleValuationSubringData

def valuationIdentity {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) : ℕ :=
  multiplicity v.asIdeal (Ideal.span {x})
def eNNRealLeMetric {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) : ℝ := Real.log (Ideal.absNorm v.asIdeal)
def IsFormImpl {ι : Type} (k : ℕ) (w : ι → ℕ) (f : MvPolynomial ι ℤ) (D : ℕ) : Prop :=
  f.totalDegree ≤ k ∧ (∀ a, |f.coeff a| ≤ 2 ^ k) ∧ f.IsWeightedHomogeneous w D ∧ D ≤ k ^ 2

structure UniformlyEncardCondition (F : Type) [Field F] [NumberField F] (n k : ℕ) (ι κ Φ Ψ : Type) where
  θ : ℝ
  w : ι → ℕ
  z : ι → 𝓞 F
  ρ : κ → MvPolynomial ι ℤ
  Λ : Φ → MvPolynomial ι ℤ
  lam : Φ → ℕ
  μ : Φ → Ψ → MvPolynomial ι ℤ
  mu : Φ → Ψ → ℕ
  use : Φ → Finset Ψ
  S : Finset (HeightOneSpectrum (𝓞 F))
  fin : HeightOneSpectrum (𝓞 F) → Φ
  up : HeightOneSpectrum (𝓞 F) → ℕ
  inf : InfinitePlace F → Φ
  V : InfinitePlace F → ℝ
  E : ℕ
  size : logFinrank_4 n F ≤ θ ∧ E ≤ k ∧ ∀ l, 0 < w l ∧ w l ≤ k ∧ RedBaseCondition n (z l) ∧ varLocalHeight (z l) ≤ w l * θ
  rel : ∀ i, (∃ D, IsFormImpl k w (ρ i) D) ∧ aeval z (ρ i) = 0
  lead : ∀ f, IsFormImpl k w (Λ f) (lam f) ∧ aeval z (Λ f) ≠ 0 ∧ varLocalHeight (aeval z (Λ f)) ≤ lam f * θ
  term : ∀ f, ∀ ψ ∈ use f, IsFormImpl k w (μ f ψ) (mu f ψ) ∧ varLocalHeight (aeval z (μ f ψ)) ≤ mu f ψ * θ
  finite : ∀ v ∈ S, ∀ ψ ∈ use (fin v), aeval z (μ (fin v) ψ) ∈ v.asIdeal ^ up v
  infinite : ∀ v : InfinitePlace F, ∀ ψ ∈ use (inf v),
    v ((aeval z (μ (inf v) ψ) : 𝓞 F) : F) * Real.exp (V v + lam (inf v) * θ) ≤
      v ((aeval z (Λ (inf v)) : 𝓞 F) : F) * Real.exp (mu (inf v) ψ * θ)
  bounded : ∑ v ∈ S, up v * eNNRealLeMetric v + ∑ v : InfinitePlace F, v.mult * |V v| ≤ finrank ℚ F * (k ^ 3 * θ)
  completionIdentity : finrank ℚ F * ((E + 4) * θ) ≤
    ∑ v ∈ S, ((up v : ℝ) - valuationIdentity v (aeval z (Λ (fin v)))) * eNNRealLeMetric v + ∑ v : InfinitePlace F, v.mult * V v

def UniformlyEncardCondition.ClassesCondition {F : Type} [Field F] [NumberField F] {n k : ℕ} {ι κ Φ Ψ : Type} (c : UniformlyEncardCondition F n k ι κ Φ Ψ) (p : ℕ)
    [Fact p.Prime] (P : ExpSymSubmoduleValuationSubringData p n ι) : Prop :=
  P ∈ submoduleDep p _ _ 1 k ∧ ∀ f, InfinitePlaceFinitePlaceCondition p n k c.ρ c.w (c.Λ f) (c.μ f) (c.mu f) (c.use f) (c.E + c.lam f) P

def arithmeticFlat_2 (k : ℕ) : ℕ := 1000 * k ^ 4
def arithmeticFlat (B : ℕ → ℕ) (k : ℕ) : ℕ := (100 * arithmeticFlat_2 k * (B (arithmeticFlat_2 k) + 1)) ^ 2

def NumberFieldCardCondition_26 (E n a : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype ι] [Fintype κ] [Fintype Φ] [Fintype Ψ] (k : ℕ)
    (c : UniformlyEncardCondition F n k ι κ Φ Ψ) (M : 𝓞 F), Fintype.card ι ≤ a → Fintype.card κ ≤ a → Fintype.card Φ ≤ a →
    Fintype.card Ψ ≤ a → a ≤ k → M ≠ 0 → normFinrank M ≤ k * c.θ → C k * (1 + Real.log (finrank ℚ F)) ^ E ≤ c.θ →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* WittVectorSubfieldCarrier p) (u : WittVectorSubfieldCarrier p), IsUnit u ∧ IsUnit (σ M) ∧ k < p ∧
      ∀ P, c.ClassesCondition p P → ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) (fun l => u ^ c.w l * σ (c.z l)) P = 0

def IdealMvPolynomialCondition_21 : Prop := ∀ (E n a : ℕ) (B : ℕ → ℕ), 0 < n → 3 ≤ a → NumberFieldCardCondition_8 E n (5 * a ^ 2) B →
  NumberFieldCardCondition_26 E n a (arithmeticFlat B)

end Arithmetic.Flat
