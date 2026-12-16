import P.PureShimuraBounds.ModelsAndOptimalHeights.CutOutOverIntegers
import P.PureShimuraBounds.AlgebraicPointConditions.ExplicitConstantsFormCondition
import P.PureShimuraBounds.EffectiveWitnesses.StarCondition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.Q
open PureShimura PureShimura.Dt Matrix MvPolynomial

def ElimZeroCondition {B κ : Type} (b : ℕ) (X : Set B) (θ : B → κ → ℂ) (S : Set B) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial κ ℂ), (∀ P ∈ 𝒢, matrixInProof_9 b P) ∧ S = {y ∈ X | ∀ P ∈ 𝒢, ∀ s : ℂ, eval (s • θ y) P = 0}
variable (F : ℕ → ℕ)
def SubSubalgebraCondition : Prop := ∀ (D : Dt) R U, mvPowerSeries_3 D R → ComplexityBounds.SubringCoeffCondition R U → D.Sub U → (existsSurjectiveMapRingHom D.L D.y₀ U).Nonempty → ∃ (H : Dt) (α : _) (z : _),
  mvPowerSeries_3 H (F R) ∧ subalgebraInProof_3 (F R) α ∧ MvPolynomialMatrixCondition ℝ (F R) z ∧ submoduleInProof_31 H D α z ∧ existsSurjectiveMapRingHom D.L D.y₀ U = (matrixInProof_4 α *ᵥ · + z) '' H.X
def CharZeroIsAlgClosedCondition_11 : Prop := FinrankConditionDimCondition fun D C M R => ∀ Γ, D.subMembership M ≤ Γ → Γ ≤ D.subMembership 1 → ∀ S, ComplexityAtMost D.L D.y₀ Γ R S → ElimZeroCondition (F R) D.X (C.θ M) S
def AlgebraicNumbersIsAlgebraicCondition : Prop := FinrankConditionDimCondition fun D C M R => ∃ a ≤ F R, ∃ (r : ℕ) (θ' : Fin r → FrameMatrix D.L D.y₀ → ℂ) (ζ' : ℂ),
  C.ζ M ∈ IntermediateField.adjoin ℚ {ζ'} ∧ ModelInProof D.L D.y₀ θ' M (F R) ζ' ∧ PureShimuraBounds.F.subgroupInProof D (C.θ M) θ' ζ' a ∧
    ∀ b S, ContainsSpecialLinearImpl b → ElimZeroCondition b D.X (C.θ M) S → CutOutOverIntegers D.L D.y₀ θ' (A 9 b) S
def IntermediateFieldGeneralType : Prop := ∀ (D : Dt) M Γ, 0 < M → D.subMembership M ≤ Γ → Γ ≤ D.subMembership 1 → ∀ S V W, Optimal D.L D.y₀ Γ V W →
  IsLeast {S | Special D.L D.y₀ Γ S ∧ W ⊆ S} S → Comp D.L D.y₀ Γ W (V ∩ S)
def SubmoduleCompletionAckCondition : Prop := ∀ F, submoduleCompletion F → ComplexityBounds.SSImpl F → ComplexityBounds.MatrixSubmoduleCondition_4 F → SubSubalgebraCondition (casesZero F)
def AckConditionCondition : Prop := ∀ F, SubmoduleCompletionPairIdentityData F → SubmoduleIsHomogeneousCondition F → SubSubalgebraCondition F → CharZeroIsAlgClosedCondition_11 (casesZero F)
def HImageDisjointAckConditionCondition : Prop := PureShimuraBounds.F.IntermediateFieldAdjoinCondition_6 → PureShimuraBounds.F.SequenceOfBlowupsSubmoduleCondition → IntermediateFieldGeneralType → ∀ F, ContainsSpecialLinearAckMinpolyData F → AlgebraicNumbersIsAlgebraicCondition F → CharZeroIsAlgClosedCondition_11 F → AckCondition

end PureShimuraBounds.Q
