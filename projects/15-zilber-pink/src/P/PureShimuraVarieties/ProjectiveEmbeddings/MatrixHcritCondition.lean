import P.PureShimuraVarieties.ProjectiveEmbeddings.Uniform

set_option autoImplicit false
noncomputable section
namespace PureShimura

variable {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def CharZeroAdjoinCondition_3 : Prop :=
  ∀ (c : ArithmeticRelativeFormCarrier L J₀ Γ) s d, ∀ P ∈ hermitianDomain L J₀, ∃ F : Set (Fin n → ℝ), F.Finite ∧
    ∀ J ∈ submoduleSpanInProof_9 L L P, c.TotalDegreeTopCondition s d J → ∃ γ ∈ Γ, arithmeticAction γ J ∈ F

def MaximalEncardCondition : Prop :=
  ∀ δ, ∃ C : ℕ, ∀ V, MvPolynomialEvalCondition_9 L J₀ Γ δ V → {Q | Maximal (fun S => Special L J₀ Γ S ∧ S ⊆ V) Q}.encard ≤ C ∧
    ∀ S, Subvariety L J₀ Γ V → dim L J₀ Γ V = 1 → IsLeast {S | Special L J₀ Γ S ∧ V ⊆ S} S →
      ∃ F : Set (Fin n → ℝ), F.encard ≤ C ∧ ∀ T, Special L J₀ Γ T → dim L J₀ Γ T + 2 ≤ dim L J₀ Γ S →
        ∀ J ∈ V ∩ T, ∃ γ ∈ Γ, arithmeticAction γ J ∈ F

def PtsClosedConditionCondition_2 : Prop :=
  ∀ (m : ℕ) (L' : LieLattice m), ∀ P ∈ pts L', ∀ V S, Subvariety L J₀ Γ V → IsLeast {S | IsLeastCondition_2 L J₀ Γ S ∧ V ⊆ S} S →
    ∃ W, Closed L J₀ Γ W ∧ ¬ V ⊆ W ∧ ∀ T, IsLeastCondition_2 L J₀ Γ T → (T ∩ submoduleSpanInProof_9 L L' P).Nonempty →
      dim L J₀ Γ V + dim L J₀ Γ T < dim L J₀ Γ S → V ∩ T ⊆ W

def MatrixHcritCondition : Prop :=
  ∀ (n : ℕ) (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ pts L → DimCondition L J₀ Γ →
    CharZeroAdjoinCondition_3 L J₀ Γ ∧ MaximalEncardCondition L J₀ Γ ∧ PtsClosedConditionCondition_2 L J₀ Γ

end PureShimura
