import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RulesDep
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

def submoduleInProof_280 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ : Type} (d m k : ℕ)
    (r : Pt p (κ × Fin d) (idealMvPowerSeries K fun _ : ι × Fin d => m + 1)) (mvPolynomialIffValuation : ℕ → ι) (τ : ι → ℝ) (γ : ℕ →
        ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule K (idealMvPowerSeries K fun _ : ι × Fin d => m + 1) :=
  null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p K (m + 1) k r (fun x => τ x.1) γ
    (fun j _ => (∏ i, grpOver p _ K (X (mvPolynomialIffValuation j, i))) ^ g j)

def arithmeticRoth_33 (d κ : ℕ) (G : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * κ
  | j + 2 => arithmeticRoth_33 d κ G (j + 1) + κ + (d - 1) * G (j + 2)

def PrimeInfinitePlaceCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (d m k kkImpl infinitePlaceInProof kY : ℕ)
    (r : Pt p (κ × Fin d) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι × Fin d => m + 1)) (mvPolynomialIffValuation : ℕ → ι) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (g G : ℕ → ℕ) (a cc s₀ t₀ : ι) (M₀ : ℤ) (Y : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι × Fin d
        => m + 1)
    (realInProof_134 : ℝ) (h : Fin d → MvPolynomial (Fin 2) (ResidueGeometry.PrimeFieldClosure p)) (δ : Fin d → ℕ),
    1 ≤ d → a ≠ cc → ¬ (p : ℤ) ∣ M₀ → (∀ x, 0 ≤ τ x) →
    (∀ j, 1 ≤ j → j ≤ d → mvPolynomialIffValuation j = cc ∧ g j = G (j + 1) ∧
      realInProof_134 + max (τ a) (τ cc) * arithmeticRoth_33 d infinitePlaceInProof G (j + 1) ≤ γ j) →
    kY + 4 * (arithmeticRoth_33 d infinitePlaceInProof G (d + 1) + G (d + 1) + infinitePlaceInProof + 2) ≤ kkImpl → 2 * kkImpl ≤ k →
    (∀ i, grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (X (s₀, i) * X (a, i) + X (t₀, i) * X (cc, i) - C (M₀ :
        ResidueGeometry.PrimeFieldClosure p)) ∈
      submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (m + 1) k r) →
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ infinitePlaceInProof) →
    Y ∈ submoduleDep p (fun _ : ι × Fin d => m + 1) (ResidueGeometry.PrimeFieldClosure p) 1 kY →
    Y ∈ submoduleDep p (fun _ : ι × Fin d => m + 1) (ResidueGeometry.PrimeFieldClosure p) (fun x => τ x.1) realInProof_134 →
    Y * grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (∏ i, aeval ![X (a, i), X (cc, i)] (h i)) ∈
      (submoduleInProof_280 p (ResidueGeometry.PrimeFieldClosure p) d m k r mvPolynomialIffValuation τ γ g 1 ⊔ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (m + 1) k r) *
        submoduleDep p (fun _ : ι × Fin d => m + 1) (ResidueGeometry.PrimeFieldClosure p) 1 kkImpl →
    ∃ e : Fin d → ℕ, Y * grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (∏ i, X (cc, i) ^ e i) ∈
      submoduleInProof_280 p (ResidueGeometry.PrimeFieldClosure p) d m k r mvPolynomialIffValuation τ γ g (d + 1)

end ExplicitBounds.SubspaceTheorem
