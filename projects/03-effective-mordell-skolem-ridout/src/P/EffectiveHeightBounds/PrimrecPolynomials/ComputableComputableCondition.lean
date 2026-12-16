module
public import P.EffectiveHeightBounds.PrimrecPolynomials.ComputableConditionCondition
public import P.EffectiveHeightBounds.PrimrecPolynomials.ComputableCondition
public import P.AbcPolynomialMethod.BinaryFormValueBounds.ComputableHT

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic

def PrimeMaxCondition (C₀ p₀ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : DependentEqnMvPolynomialDependent ι) (N k T k₁ : ℕ),
    V.CardEqnCondition N → k ≤ N → T ≤ N → k₁ ≤ N → ∀ a : ℕ, 0 < a →
    ∀ (p : ℕ) [Fact p.Prime], max (p₀ N) (k' N a) < p →
      ∀ (τ : ι → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1) → ∀ (u : ι) (γ : ℝ)
        (P R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2))
        (B : V.dependent → Fin 2 → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)),
        P ∈ submoduleDep p _ _ 1 k → R ∈ submoduleDep p _ _ 1 k → P ∈ submoduleDep p _ _ τ γ → (∀ i j, B i j ∈ submoduleDep p _ _ 1 k₁) →
        V.subfieldInProof_11 p ^ T * (P - grpOver p _ _ (X u) * R) = ∑ i, ∑ j, B i j * (V.evalEqZero_4 p i).coeff j →
        ∀ z : ι → ℤ, (∀ i, eval z (V.eqn i) = 0) → ¬ (p : ℤ) ∣ eval z V.Δ →
        ev (ResidueGeometry.PrimeFieldClosure p) _ (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) z) P ≠ 0 →
        ∃ P' ∈ null p (ResidueGeometry.PrimeFieldClosure p) 2 (k' N a) (V.evalEqZero_4 p) τ (fun _ => a * γ + C₀ N)
            (fun _ (_ : Unit) => grpOver p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) (X u) ^ a) 1,
          ev (ResidueGeometry.PrimeFieldClosure p) _ (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) z) P' ≠ 0

def ComputableCondition_107 : Prop :=
  ∃ (C₀ p₀ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ), Computable C₀ ∧ Computable p₀ ∧ Computable₂ k' ∧
    PrimeMaxCondition C₀ p₀ k'

def EvalEqnCondition_2 (J₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : DependentEqnMvPolynomialDependent ι) (N k n : ℕ), V.DependentCondition →
    V.CardEqnCondition N → 0 < k → k ≤ N →
    ∀ (J : ℝ) (z : ι → ℤ) (τ : ι → ℝ) (u : ι) (γ : ℝ) (M : ℤ),
      (J₀ N n : ℝ) ≤ J → (∀ l, intLogHeight (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
      (∀ i, eval z (V.eqn i) = 0) → 0 < z u → 0 ≤ γ → M ≠ 0 → eval z V.Δ ∣ M → intLogHeight M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∃ P R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2),
          P ∈ submoduleDep p _ _ 1 k ∧ R ∈ submoduleDep p _ _ 1 k ∧ P ∈ submoduleDep p _ _ τ γ ∧
          ev (ResidueGeometry.PrimeFieldClosure p) _ (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) z) P ≠ 0 ∧
          ∀ (S : Type) [Field S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : Pt p ι S), V.IsPointInProof x →
            ev (ResidueGeometry.PrimeFieldClosure p) _ x P = ev (ResidueGeometry.PrimeFieldClosure p) _ x (grpOver p _ _ (X u) * R)) →
      intLogHeight (z u) ≤ (γ + 1 / (n + 1 : ℝ)) * J

def ComputableCondition_114 : Prop := ∃ J₀ : ℕ → ℕ → ℕ, Computable₂ J₀ ∧ EvalEqnCondition_2 J₀

def ComputableComputableCondition_16 : Prop :=
  ∀ B : ℕ → ℕ, Computable B → CardCondition_5 B → ComputableCondition_40 → ComputableCondition_107 →
    ComputableCondition_114

end Arithmetic.AbelianHeights
