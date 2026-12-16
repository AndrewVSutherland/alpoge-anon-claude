import P.MixedShimuraVarieties.CutOutByForms.CutOutInWeight

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.Q
open Matrix PureShimura MixedShimura MvPolynomial

def TotalDegreeCondition {κ : Type} (R : ℕ) (P : MvPolynomial κ ℤ) : Prop := P.totalDegree ≤ R ∧ ∀ m, |P.coeff m| ≤ R
def AlgImpl (R : ℕ) (η : ℂ) : Prop := ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ TotalDegreeCondition R P ∧ aeval (fun _ => η) P = 0

variable {n : ℕ} (D : Datum n) (μ₀ : Fin n → ℂ) (Λ : Subgroup (GL (Fin n) ℤ)) {κ : Type} [Fintype κ] (θ : (Fin n → ℂ) → κ → ℂ)

def coneImpl (W : Set (Fin n → ℂ)) : Set (κ → ℂ) := {x | ∃ μ ∈ W, ∃ s : ℂ, s ≠ 0 ∧ x = s • θ μ}

structure Model (R : ℕ) : Prop where
  card : Fintype.card κ ≤ R
  form : ∀ μ₁ ∈ MixedShimura.hermitianDomain D μ₀, ∃ k ≤ R, ∃ (χ : κ → Fin n → ℚ) (f : κ → MixedShimura.FrameMatrix D μ₀ → ℂ),
    (∀ i, matrixInProof_38 R (χ i) ∧ MixedShimura.IsForm D μ₀ Λ k (χ i) (f i)) ∧
      ∀ μ B, MixedShimura.IsFrame D μ₀ μ B → ∃ s : ℂ, (μ = μ₁ → s ≠ 0) ∧ ∀ i, f i B = s * θ μ i
  ne : 0 ∉ coneImpl θ (MixedShimura.hermitianDomain D μ₀)
  sep : ∀ μ ∈ MixedShimura.hermitianDomain D μ₀, ∀ μ' ∈ MixedShimura.hermitianDomain D μ₀, coneImpl θ {μ} = coneImpl θ {μ'} → ∃ γ ∈ Λ, μ' = γ.1.map Int.cast *ᵥ μ
  cl : ∀ V, OptimalSubvarieties.Closed (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Λ) V → ∃ 𝒢 : Set (MvPolynomial κ ℂ),
    V = {μ ∈ MixedShimura.hermitianDomain D μ₀ | ∀ P ∈ 𝒢, ∀ x ∈ coneImpl θ {μ}, eval x P = 0}
  eqn : ∃ ζ, AlgImpl R ζ ∧ ∃ 𝓔 𝓧 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, TotalDegreeCondition R P) ∧ coneImpl θ (MixedShimura.hermitianDomain D μ₀) =
    {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

def CutOutOverIntegers (b : ℕ) (S : Set (Fin n → ℂ)) : Prop :=
  ∃ η, AlgImpl b η ∧ ∃ 𝓔 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔, TotalDegreeCondition b P) ∧
    S = {μ ∈ MixedShimura.hermitianDomain D μ₀ | ∀ P ∈ 𝓔, ∀ x ∈ coneImpl θ {μ}, aeval (fun o => o.elim η x) P = 0}

def Eqns (c : ℕ → ℕ) : Prop := ∀ (ω : ℕ) (U : Submodule ℚ (Fin n → ℚ)), (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) →
  U ≤ Submodule.span ℚ {x ∈ U | matrixInProof_38 ω x} →
    CutOutOverIntegers D μ₀ θ (c ω) {μ | ∃ γ ∈ Λ, ∃ μ' ∈ MixedShimura.existsSurjectiveMapRingHom D μ₀ U, μ = γ.1.map Int.cast *ᵥ μ'}

def HeightsAtMost (c : ℕ → ℕ) : Prop := ∀ Γ, Λ ≤ Γ → MixedShimura.DimCondition D μ₀ Γ → ∀ V b, OptimalSubvarieties.Closed (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) V →
  CutOutOverIntegers D μ₀ θ b V → {W | OptimalWithin D μ₀ Γ V W}.Finite ∧ {W | OptimalWithin D μ₀ Γ V W}.ncard ≤ c b ∧ ∀ W, OptimalWithin D μ₀ Γ V W → CutOutOverIntegers D μ₀ θ (c b) W

def ackermannBound (s : ℕ) : ℕ := ack 26 (s + 1)

def Heights : Prop := ∀ (n : ℕ) (D : Datum n) (μ₀ : Fin n → ℂ) (N s : ℕ), μ₀ ∈ MixedShimura.pts D → MatrixDerivationCondition D s → 0 < N → N ≤ s →
  ∃ (Λ : Subgroup (GL (Fin n) ℤ)) (κ : Type) (_ : Fintype κ) (θ : (Fin n → ℂ) → κ → ℂ), Index D μ₀ Λ (ackermannBound s) ∧
    (∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) ∧ Model D μ₀ Λ θ (ackermannBound s) ∧
      Eqns D μ₀ Λ θ (fun ω => ackermannBound (ω + s)) ∧ HeightsAtMost D μ₀ Λ θ fun b => ackermannBound (b + s)

end MixedShimuraBounds.Q
