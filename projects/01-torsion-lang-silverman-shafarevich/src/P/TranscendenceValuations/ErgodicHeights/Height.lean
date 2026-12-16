import Mathlib

set_option autoImplicit false
noncomputable section
namespace DynamicalSetting
open MvPolynomial Filter Topology

section uniformMordellCountSharpEqRoot
variable {k : Type} [Field k] {ι : Type}

def Closed (U Z : Set (ι → k)) : Prop := ∃ T : Set (MvPolynomial ι k), Z = {x ∈ U | ∀ A ∈ T, eval x A = 0}
def Irred (U Z : Set (ι → k)) : Prop :=
  Closed U Z ∧ Z.Nonempty ∧ ∀ A B : MvPolynomial ι k, (∀ x ∈ Z, eval x (A * B) = 0) →
    (∀ x ∈ Z, eval x A = 0) ∨ ∀ x ∈ Z, eval x B = 0
def MvPolynomialEvalCondition_8 (P Z : Set (ι → k)) : Prop :=
  ∀ A : MvPolynomial ι k, (∀ x ∈ P ∩ Z, eval x A = 0) → ∀ x ∈ Z, eval x A = 0
def dim (Z : Set (ι → k)) : ℕ :=
  sSup {n | ∃ c : Fin n → ι, ∀ A : MvPolynomial (Fin n) k, (∀ x ∈ Z, eval (x ∘ c) A = 0) → A = 0}
end uniformMordellCountSharpEqRoot

structure MvPolynomialIsHomogeneousAlgebraic (k : Type) [Field k] (N d : ℕ) where
  F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) k
  homogeneous : ∀ i, (F i).IsHomogeneous d
  hYEqZero : ∀ y : Fin (N + 1) → k, (∀ i, eval y (F i) = 0) → y = 0

section dyn
variable {k : Type} [Field k] {N M d e : ℕ}

def MvPolynomialIsHomogeneousAlgebraic.eNNRealIdentity (f : MvPolynomialIsHomogeneousAlgebraic k N d) (x : Fin (N + 1) → k) : Fin (N + 1) → k := fun i => eval x (f.F i)
def IrredInlCondition (Y : Set (Fin (N + 1) → k)) : Prop := Irred {x | x ≠ 0} Y ∧ ∀ x ∈ Y, ∀ c : k, c ≠ 0 → c • x ∈ Y
def MvPolynomialIsHomogeneousAlgebraic.cardLeFinrank (f : MvPolynomialIsHomogeneousAlgebraic k N d) : Set (Fin (N + 1) → k) :=
  {x | ∃ a b : ℕ, a < b ∧ ∃ c : k, f.eNNRealIdentity^[b] x = c • f.eNNRealIdentity^[a] x}
def mvPolynomialLeCard (k : Type) [Field k] (N M : ℕ) : Set (Fin (N + 1) ⊕ Fin (M + 1) → k) :=
  {p | p ∘ Sum.inl ≠ 0 ∧ p ∘ Sum.inr ≠ 0}
def IrredElimCondition (Γ : Set (Fin (N + 1) ⊕ Fin (M + 1) → k)) : Prop :=
  Irred (mvPolynomialLeCard k N M) Γ ∧ ∀ p ∈ Γ, ∀ a b : k, a ≠ 0 → b ≠ 0 → Sum.elim (a • (p ∘ Sum.inl)) (b • (p ∘ Sum.inr)) ∈ Γ
end dyn

structure HomogeneousImpl {M D : ℕ} (θ : MvPolynomialIsHomogeneousAlgebraic ℂ M D) (B : Set (Fin (M + 1) → ℂ)) where
  g : ℕ
  t : ℕ
  basis : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)
  ϑ : Fin (M + 1) → (Fin g → ℂ) → ℂ
  χ : Fin (M + 1) → Fin t → ℤ
  φ : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)
  Φ : (Fin g → ℂ) × (Fin t → ℂ) → Fin (M + 1) → ℂ
  polynomialEqEval_2 : ∀ i, Differentiable ℂ (ϑ i)
  shape : ∀ z u i, Φ (z, u) i = ϑ i z * Complex.exp (∑ j, (χ i j : ℂ) * u j)
  period : ∀ l, ∃ (a : (Fin g → ℂ) →ᵃ[ℂ] (Fin t → ℂ)) (b : (Fin g → ℂ) →ᵃ[ℂ] ℂ),
    ∀ z u, Φ (z + basis l, u + a z) = Complex.exp (b z) • Φ (z, u)
  hBasisMemSubmodule : ∀ l, φ (basis l) ∈ Submodule.span ℤ (Set.range basis)
  lift : ∀ z u, ∃ c : ℂ, θ.eNNRealIdentity (Φ (z, u)) = c • Φ (φ z, (D : ℂ) • u)
  dimKer : IrredInlCondition B
  mem : ∀ p, Φ p ∈ B
  dense : MvPolynomialEvalCondition_8 {x | ∃ p, ∃ c : ℂ, x = c • Φ p} B
  dim_eq : dim B = g + t + 1

def HomogeneousImpl.TorsionImpl {M D : ℕ} {θ : MvPolynomialIsHomogeneousAlgebraic ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : HomogeneousImpl θ B)
    (S : Set (Fin (M + 1) → ℂ)) : Prop :=
  ∃ (p₀ : (Fin H.g → ℂ) × (Fin H.t → ℂ)) (L : Submodule ℂ ((Fin H.g → ℂ) × (Fin H.t → ℂ))),
    H.Φ p₀ ∈ θ.cardLeFinrank ∧ IrredInlCondition S ∧ (∀ v ∈ L, H.Φ (p₀ + v) ∈ S) ∧
    MvPolynomialEvalCondition_8 {x | ∃ v ∈ L, ∃ c : ℂ, x = c • H.Φ (p₀ + v)} S ∧ dim S = Module.finrank ℂ L + 1

def HomogeneousTorsionCondition {N d : ℕ} (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d) (Y : Set (Fin (N + 1) → ℂ)) : Prop :=
  ∃ (n j M : ℕ) (θ : MvPolynomialIsHomogeneousAlgebraic ℂ M (d ^ j)) (B S : Set (Fin (M + 1) → ℂ)) (H : HomogeneousImpl θ B)
    (Γ Z : Set (Fin (N + 1) ⊕ Fin (M + 1) → ℂ)),
    1 ≤ j ∧ H.TorsionImpl S ∧ IrredElimCondition Γ ∧
    (∀ p ∈ Γ, Sum.elim (f.eNNRealIdentity^[j] (p ∘ Sum.inl)) (θ.eNNRealIdentity (p ∘ Sum.inr)) ∈ Γ) ∧
    (· ∘ Sum.inr) '' Γ = B ∧ dim Γ = dim ((· ∘ Sum.inl) '' Γ) + 1 ∧
    Maximal (fun Z' => IrredElimCondition Z' ∧ Z' ⊆ Γ ∧ ∀ p ∈ Z', p ∘ Sum.inr ∈ S) Z ∧
    (· ∘ Sum.inr) '' Z = S ∧ (· ∘ Sum.inl) '' Z = f.eNNRealIdentity^[n] '' Y ∧ dim Z = dim Y + 1

def DimCondition_11 (C : ℕ → ℕ → Prop) : Prop :=
  ∀ (N d : ℕ) (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d), 2 ≤ d → ∀ Y, IrredInlCondition Y → C N (dim Y) → (MvPolynomialEvalCondition_8 f.cardLeFinrank Y ↔ HomogeneousTorsionCondition f Y)

abbrev AlgebraicClosureCarrier : Type := AlgebraicClosure ℚ

def intermediateFieldInProof_48 {ι : Type} (x : ι → AlgebraicClosureCarrier) : IntermediateField ℚ AlgebraicClosureCarrier := IntermediateField.adjoin ℚ (Set.range x)
instance {ι : Type} [Finite ι] (x : ι → AlgebraicClosureCarrier) : FiniteDimensional ℚ (intermediateFieldInProof_48 x) :=
  IntermediateField.finiteDimensional_adjoin fun y _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic y).isIntegral
instance {ι : Type} [Finite ι] (x : ι → AlgebraicClosureCarrier) : NumberField (intermediateFieldInProof_48 x) := ⟨⟩
def heightImpl {ι : Type} [Finite ι] (x : ι → AlgebraicClosureCarrier) : ℝ :=
  Height.logHeight (fun i => (⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : intermediateFieldInProof_48 x)) /
    (Module.finrank ℚ (intermediateFieldInProof_48 x) : ℝ)
def MvPolynomialIsHomogeneousAlgebraic.small {N d : ℕ} (f : MvPolynomialIsHomogeneousAlgebraic AlgebraicClosureCarrier N d) (ε : ℝ) : Set (Fin (N + 1) → AlgebraicClosureCarrier) :=
  {x | ∃ h < ε, Tendsto (fun n : ℕ => heightImpl (f.eNNRealIdentity^[n] x) / (d : ℝ) ^ n) atTop (𝓝 h)}

def DimSmallCondition (C : ℕ → ℕ → Prop) : Prop :=
  ∀ (N d : ℕ) (f : MvPolynomialIsHomogeneousAlgebraic AlgebraicClosureCarrier N d), 2 ≤ d → ∀ Y, IrredInlCondition Y → C N (dim Y) →
    ((∀ ε > 0, MvPolynomialEvalCondition_8 (f.small ε) Y) ↔ MvPolynomialEvalCondition_8 f.cardLeFinrank Y)

def DimConditionCondition_2 : Prop := DimCondition_11 fun _ _ => True
def DimConditionCondition : Prop := DimSmallCondition fun _ _ => True
def DimConditionCondition_6 : Prop := DimCondition_11 (fun N m => m = N) ∧ DimSmallCondition fun N m => m = N

end DynamicalSetting
