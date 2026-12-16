import P.PureShimuraBounds.ModelsAndOptimalHeights.CutOutOverIntegers

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds
open PureShimura MvPolynomial

variable {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → FrameMatrix L J₀ → ℂ)

def ClosedFormsCondition_2 (M : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ Γ : Subgroup (GL (Fin n) ℤ), congruenceSubgroup L J₀ M ≤ Γ → Γ ≤ congruenceSubgroup L J₀ 1 → ∀ V, Closed L J₀ Γ V → ∀ b, CutOutOverIntegers L J₀ θ b V →
    {W | Optimal L J₀ Γ V W}.Finite ∧ {W | Optimal L J₀ Γ V W}.ncard ≤ c b ∧ ∀ W, Optimal L J₀ Γ V W → CutOutOverIntegers L J₀ θ (c b) W ∧
      (dim L J₀ Γ W = 0 → ∀ x ∈ cone L J₀ θ W, ∀ i j,
        ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ TotalDegreeCondition (c b) P ∧ aeval (fun _ => x i / x j) P = 0)

def HyperbolicUniformPointsCondition : Prop := ForAllData fun {n} L J₀ M s => ∃ (r : ℕ) (θ : Fin r → FrameMatrix L J₀ → ℂ), ∃ ζ, ModelInProof L J₀ θ M (ackermannBound s) ζ ∧
  NumberFieldFinrankCondition_5 L J₀ θ M ζ (towerBound n (ackermannBound (ackermannBound s))) (ackermannBound (ackermannBound s)) ∧ SubmoduleSpanCondition_10 L J₀ θ M (fun ω => ackermannBound (ω + s)) ∧
    ClosedFormsCondition_2 L J₀ θ M fun b => ackermannBound^[12] (b + s)

end PureShimuraBounds
