import P.InvariantKernelsAndNorms.FundamentalDomains.CanonicalHeightsBaseCondition
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel
open Matrix Complex
open W hiding PlaceValuationIdentityCondition PtsFullCondition ForAllDataMatrixCondition EtaleCoordinatesCondition SubmoduleMatrixAlgebraicCondition MatrixLieCondition KInProof AddSubgroupFamCondition CardCondition_4 AddSubgroupLinearIndependent ForAllDataIdealCondition IsAlgClosedAlgCondition SpanConditionCondition SpanCondition CharZeroFiniteDimensionalCondition NormedAddCommGroupInnerProduct_2 IsStarProjectionCondition_2 IsCompactSpanBoundCondition
open AutomorphicForms (Bd adjoinEqA StarCastGtCondition cardEqT kroneckerMapEqTrace)
open MeasureTheory Filter Topology RealInnerProductSpace
section
variable (D : Dt) {r : ℕ} [Fact r.Prime]
end
def MvPolynomialTopCondition_125 : Prop := MatrixSubringCondition_3 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 32)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D X => ∃ (p : ℕ → MatrixMvPolynomialCondition D.n ℝ) (m : ℕ → ℕ), (∀ y ∈ D.X, ∃ γ ∈ D.subMembership 3, ∃ i, 0 < m i ∧ submoduleResidueField D 1 (arithmeticAction γ y) (p i)) ∧
  (∀ i, p i ∈ D.X ∧ ∀ y, submoduleResidueField D 1 y (p i) → m i ≤ {γ ∈ D.subMembership 3 | submoduleResidueField D c (arithmeticAction γ y) (p i)}.encard) ∧
    ∀ s : Finset ℕ, ∑ i ∈ s, (m i : ℝ)⁻¹ ≤ (X + 2) ^ c
theorem MvPolynomialTopCondition_125.toLexIdentity : MvPolynomialTopCondition_125  → ValuationSubringContainsSpecial  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_125.coe : Coe (MvPolynomialTopCondition_125 ) (ValuationSubringContainsSpecial ) := ⟨MvPolynomialTopCondition_125.toLexIdentity⟩
end PureShimura.InvariantKernel
