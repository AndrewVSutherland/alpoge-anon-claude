import P.PureShimuraBounds.ModelsAndOptimalHeights.ElimCondition
import P.PureShimuraBounds.AlgebraicPointConditions.HImageDisjointAckConditionCondition3
import P.PureShimuraBounds.ComplexityPropagation.HImageDisjointAckConditionCondition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SubgroupEqDivIffTheory
open PureShimura PureShimura.Dt MvPolynomial NeIffEvalMvPolynomialTheory
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelOptimalBounds (MvPolynomialEvalCondition_5)

section
variable (D : Dt) {r : ℕ} (θ' : Fin r → FrameMatrix D.L D.y₀ → ℂ)
def SubalgebraInsertCondition (K : Set ℂ) (U : Set (MatrixMvPolynomialCondition D.n ℝ)) : Prop := ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∀ y ∈ U, ∃ y' ∈ U,
  (σ ∘ ·) '' cone D.L D.y₀ θ' {y} = cone D.L D.y₀ θ' {y'}
def SubMembershipIntermediateField (M : ℕ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop := ∀ Λ, D.subMembership M ≤ Λ → Λ ≤ D.subMembership 1 → ∀ U (w d e : ℕ) (K : IntermediateField ℚ ℂ),
  0 < e → FinitelyGeneratedOfDegree d K → CutOutInWeight D.L D.y₀ Λ w U → SubalgebraInsertCondition D θ' K U → FewOptimal D.L D.y₀ Λ θ' K (C w e * (d : ℝ) ^ (1 / (e : ℝ))) ((C w 1 * d : ℝ) ^ κ) U
end
def IntermediateFieldIsAlgClosed : Prop := ∀ (B κ : Type) (X : Set B) (θ : B → κ → ℂ) (K : Subfield ℂ) δ V, Countable K → MvPolynomialEvalCondition_5 X θ Set.univ δ V →
  (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∀ y ∈ V, ∃ y' ∈ V, IdealIndRenameBindData (σ ∘ θ y) (θ y')) → MvPolynomialEvalCondition_5 X θ K δ V
def SubringComapIdentityCondition : Prop := BaseCondition fun D M κ _ θ => ∀ r θ' Θ k l a (ξ : ℂ) b C infinitePlaceInProof, MatrixIsOpenConvexIsConnectedData D (r := r) θ θ' Θ k l a → 16 ≤ b → Fintype.card κ ≤ b → r ≤ b →
  k ≤ b → IsAlgebraicSubringCondition b ξ → (∀ m i, (a m).coeff i ∈ IntermediateField.adjoin ℚ {ξ}) →
  (∀ σ : ℂ ≃+* ℂ, σ ξ = ξ → ∀ y ∈ D.X, ∃ y' ∈ D.X, IdealIndRenameBindData (σ ∘ θ y) (θ y')) → NumberFieldFinrankCondition_115 D M θ ξ C infinitePlaceInProof →
    SubMembershipIntermediateField D θ' M (fun w e => iteratedTower 3 b * (C w (b * e) + C w 1 + 1) ^ b) infinitePlaceInProof
def EtaleCoordinatesIsOpenCondition : Prop := ∀ (D : Dt) M s r θ' ζ b₀ b C C' κ, 0 < M → 3 ∣ M → ModelInProof D.L D.y₀ (r := r) θ' M s ζ → SubMembershipSubgroupCondition D 1 b₀ →
  (s * M ^ D.n ^ 2).factorial + 2 ^ s * s + (D.n * b₀ + D.n + 1) ^ (s + 1) ≤ b → 0 < κ → SubMembershipIntermediateField D θ' M C κ →
  (∀ δ e, b ^ 2 * C (b ^ 3 * δ) e ≤ C' δ e) → NumberFieldWeierstrassCurveCondition_17 D.L D.y₀ θ' M s ζ C' κ
def ContainsSpecialLinearCardCondition_40 : Prop := ∀ (D : Dt) (κ : Type) [Fintype κ] r θ θ' Θ k l a b S, MatrixIsOpenConvexIsConnectedData D (κ := κ) (r := r) θ θ' Θ k l a → ContainsSpecialLinearImpl b → Fintype.card κ ≤ b →
  r ≤ b → l ≤ b → (∀ m, matrixInProof_9 b (a m)) → ElimCardValuationSubringCondition b (· ∈ addSubgroupLam D.X θ) → Q.ElimZeroCondition b D.X θ S → CutOutOverIntegers D.L D.y₀ θ' (A 60 b) S
def IntermediateFieldGeneralType : Prop := ∀ (D : Dt) M Γ, 0 < M → DimCondition D.L D.y₀ Γ → ∀ S V W, Optimal D.L D.y₀ Γ V W →
  IsLeast {S | Special D.L D.y₀ Γ S ∧ W ⊆ S} S → Comp D.L D.y₀ Γ W (V ∩ fixedFieldMemIcc (D.subMembership M) S)
def PtsCardCarrierCondition : Prop := ∀ n (L : LieLattice n), ∀ J ∈ pts L, ∀ J' ∈ hermitianDomain L J, ∀ M R r (θ : Fin r → FrameMatrix L J → ℂ) ζ, ModelInProof L J θ M R ζ →
  ∃ θ' : Fin r → FrameMatrix L J' → ℂ, ModelInProof L J' θ' M R ζ ∧ ∀ C k c, NumberFieldWeierstrassCurveCondition_17 L J' θ' M R ζ C k ∧ SubMembershipArithmeticAction_4 L J' θ' M c →
    NumberFieldWeierstrassCurveCondition_17 L J θ M R ζ C k ∧ SubMembershipArithmeticAction_4 L J θ M c
def HImageDisjointAckConditionCondition : Prop := F.IntermediateFieldAdjoinCondition_6 → BaseConditionIsAlgebraicCondition → IdealValuationSubringCondition → PlaceGenusCondition → PtsCardCarrierCondition → SubringComapIdentityCondition → EtaleCoordinatesIsOpenCondition → ContainsSpecialLinearCardCondition_40 → IntermediateFieldGeneralType → ∀ F, ContainsSpecialLinearAckMinpolyData F → SubmoduleIsHomogeneousCondition F → Q.CharZeroIsAlgClosedCondition_11 F → CoeffCondition

end PureShimuraBounds.SubgroupEqDivIffTheory
