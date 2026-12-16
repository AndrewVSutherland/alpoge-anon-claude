import P.InvariantKernelsAndNorms.FixedLocusForms.SubringMatrixCondition
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms
open Matrix Complex
open W hiding MvPolynomialSubringCondition_3 PlaceValuationIdentityCondition PtsFullCondition ForAllDataMatrixCondition EtaleCoordinatesCondition SubmoduleMatrixAlgebraicCondition MatrixLieCondition KInProof AddSubgroupFamCondition CardCondition_4 AddSubgroupLinearIndependent ForAllDataIdealCondition IsAlgClosedAlgCondition SpanConditionCondition SpanCondition CharZeroFiniteDimensionalCondition NormedAddCommGroupInnerProduct_2 IsStarProjectionCondition_2 IsCompactSpanBoundCondition
open AutomorphicForms (Bd adjoinEqA StarCastGtCondition cardEqT kroneckerMapEqTrace)
open InvariantKernel hiding SubsemiringDepCoprimeCondition LocMeasureCondition_3 AddSubgroupFamCondition AddSubgroupLinearIndependent HImageDisjointAckConditionCondition SubsemiringDepMatrixCondition_2
open scoped Classical
def MvPolynomialTopCondition_69 : Prop := CutOutInWeightTopCondition (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 48)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D X _ t => ∀ B k₀, (X + 2) ^ c ≤ k₀ → ∃ u₀, rootsInProof D (D.subMembership 3) k₀ u₀ ∧ (∀ y ∈ D.X, idealEqLog D k₀ u₀ y ≤ 1) ∧
  ∀ Γ Y k f (C : ℝ) i l, MatrixZModCondition D Γ Y → KInProof D B (t i) l → mvPowerSeries_2 D Γ l k f → (∃ C', ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), idealEqLog D (k₀ + k) (u₀ * f) y ≤ C') ∧
    (0 < k → IsLUB (idealEqLog D k f '' subgroupRingAut D (matrixInProof_6 l)) C → ∃ y ∈ subgroupRingAut D (matrixInProof_6 l),
      C ≤ Real.exp ((k₀ + k + Real.log (B + Y + 2) + 2) ^ c) * idealEqLog D (k₀ + k) (u₀ * f) y)
theorem MvPolynomialTopCondition_69.toLexIdentity : MvPolynomialTopCondition_69  → SubMembershipMatrixCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_69.coe : Coe (MvPolynomialTopCondition_69 ) (SubMembershipMatrixCondition ) := ⟨MvPolynomialTopCondition_69.toLexIdentity⟩
def MvPolynomialTopCondition_25 : Prop := CutOutInWeightTopCondition (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 16)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D X y t => ContainsSpecialLinearImpl D ∧ SecNilIsNilpotentSecData D ((X + 2) ^ c) y ∧ (∀ v ∈ D.pp y, (∀ i, aevalIff_2 (t i) v = -v) → v = 0) ∧
  ∀ i, D.subsemiringDep D (t i) ∧ t i * t i = 1 ∧ aevalIff_2 (t i) y = y ∧ (∃ P ∈ Submodule.span ℝ (matrixInProof_6 '' TrdegOverCondition_2 D), P ≠ 0 ∧ P * P = P ∧
    ∀ W : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp y, aevalIff_2 (t i) v = v →
      ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥) ∧ ∀ B l, KInProof D B (t i) l → D.subsemiringDep D l ∧ l * l = 1 ∧ DenMatrixCondition ((X + B + 2) ^ c) l
theorem MvPolynomialTopCondition_25.toLexIdentity : MvPolynomialTopCondition_25  → ContainsSpecialLinearAevalIff  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_25.coe : Coe (MvPolynomialTopCondition_25 ) (ContainsSpecialLinearAevalIff ) := ⟨MvPolynomialTopCondition_25.toLexIdentity⟩
def MvPolynomialTopCondition_92 : Prop := MatrixSubringCondition_3 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 8)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D X => ∀ B α y T, D.subsemiringDep D α → DenMatrixCondition B α → StarCastGtCondition D (matrixInProof_6 α) ∧ D.subsemiringDep D α⁻¹ ∧ DenMatrixCondition ((X + B + 2) ^ c) α⁻¹ ∧
  (SecNilIsNilpotentSecData D T y → SecNilIsNilpotentSecData D ((X + B + T + 2) ^ c) (aevalIff_2 α y)) ∧ (submoduleAddSubmonoid D T y → submoduleAddSubmonoid D ((X + B + T + 2) ^ c) (aevalIff_2 α y)) ∧
    (B = 1 → DenMatrixCondition 1 α⁻¹ → (SecNilIsNilpotentSecData D T y → SecNilIsNilpotentSecData D T (aevalIff_2 α y)) ∧ (submoduleAddSubmonoid D T y → submoduleAddSubmonoid D T (aevalIff_2 α y)))
theorem MvPolynomialTopCondition_92.toLexIdentity : MvPolynomialTopCondition_92  → SubsemiringDepMatrixCondition_3  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_92.coe : Coe (MvPolynomialTopCondition_92 ) (SubsemiringDepMatrixCondition_3 ) := ⟨MvPolynomialTopCondition_92.toLexIdentity⟩
end PureShimura.FixedLocusForms
