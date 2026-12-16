import P.PureShimuraBounds.PolydiscPointCounting.RelativeForm

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds
open PureShimura MvPolynomial

variable {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → FrameMatrix L J₀ → ℂ)

def CutOutOverIntegers (b : ℕ) (S : Set (Fin n → ℝ)) : Prop :=
  ∃ η : ℂ, (∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ TotalDegreeCondition b P ∧ aeval (fun _ => η) P = 0) ∧
    ∃ 𝓔 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔, TotalDegreeCondition b P) ∧
      S = {J ∈ hermitianDomain L J₀ | ∀ P ∈ 𝓔, ∀ x ∈ cone L J₀ θ {J}, aeval (fun o => o.elim η x) P = 0}

def SubmoduleSpanCondition_10 (M : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ Γ : Subgroup (GL (Fin n) ℤ), congruenceSubgroup L J₀ M ≤ Γ → Γ ≤ congruenceSubgroup L J₀ 1 → ∀ S, (∀ ω : ℕ, ComplexityAtMost L J₀ Γ ω S → CutOutOverIntegers L J₀ θ (c ω) S) ∧
    ∀ V W, Optimal L J₀ Γ V W → IsLeast {S | Special L J₀ Γ S ∧ W ⊆ S} S → Comp L J₀ Γ W (V ∩ S)

def AckCondition : Prop := ForAllData fun {n} L J₀ M s => ∃ (r : ℕ) (θ : Fin r → FrameMatrix L J₀ → ℂ), ∃ ζ, ModelInProof L J₀ θ M (ackermannBound s) ζ ∧
  NumberFieldFinrankCondition_5 L J₀ θ M ζ (towerBound n (ackermannBound (ackermannBound s))) (ackermannBound (ackermannBound s)) ∧ SubmoduleSpanCondition_10 L J₀ θ M fun ω => ackermannBound (ω + s)

end PureShimuraBounds
