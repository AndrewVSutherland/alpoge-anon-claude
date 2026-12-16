import P.PureShimuraBounds.ModelsAndOptimalHeights.ProjectiveModel

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds
open PureShimura MvPolynomial

variable {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → FrameMatrix L J₀ → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def OptimalHeights (c : ℕ → ℕ) : Prop :=
  ∀ V, Closed L J₀ Γ V → ∀ b, CutOutOverIntegers L J₀ θ b V →
    {W | Optimal L J₀ Γ V W}.Finite ∧ {W | Optimal L J₀ Γ V W}.ncard ≤ c b ∧ ∀ W, Optimal L J₀ Γ V W → CutOutOverIntegers L J₀ θ (c b) W ∧
      (dim L J₀ Γ W = 0 → ∀ x ∈ cone L J₀ θ W, ∀ i j,
        ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ TotalDegreeCondition (c b) P ∧ aeval (fun _ => x i / x j) P = 0)

def ModelHeightsWithEqns : Prop := ForAllData fun {n} L J₀ M s => ∀ Γ, Index L J₀ Γ s → ∃ (r : ℕ) (θ : Fin r → FrameMatrix L J₀ → ℂ), ∃ ζ,
  ProjectiveModel L J₀ θ (Γ ⊓ congruenceSubgroup L J₀ M) (ackermannBound s) ζ ∧ ModelBound L J₀ θ Γ ζ (towerBound n (ackermannBound (ackermannBound s))) (ackermannBound (ackermannBound s)) ∧
    SubMembershipArithmeticAction_4 L J₀ θ M (fun ω => ackermannBound (ω + ackermannBound s)) ∧ OptimalHeights L J₀ θ Γ fun b => ackermannBound^[12] (b + s)

end PureShimuraBounds
