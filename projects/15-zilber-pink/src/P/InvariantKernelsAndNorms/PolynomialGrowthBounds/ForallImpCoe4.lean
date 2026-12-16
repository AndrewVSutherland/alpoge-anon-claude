import P.InvariantKernelsAndNorms.RootOfUnityAverages.NhdsCondition
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe2
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpSynthInstance2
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
open MeasureTheory Metric
section
variable (D : Dt)
end
def MatrixSubringCondition_21 (naturalInProof_36 : ℕ) (Sₜ : PureShimuraBounds.SizeBounds.EncArrTopEncData) (P : ℕ → Dt → Prop) : Prop := ∀ n, PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt (Sₜ)) naturalInProof_36 PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => 0 < c ∧ ∀ D : Dt, D.n ≤ n → P c D
def MvPolynomialTopCondition_10 : Prop := MatrixSubringCondition_21 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 8)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D => ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < matrixZMod D x y ∧ matrixZMod D x y * (1 + derivLogDeriv D y x / c) ≤ 1 ∧
  1 ≤ matrixZMod D x y * (1 + derivLogDeriv D y x) ^ c ∧ (∀ v, instValuationSubringMax D x v ≤ (1 + √(derivLogDeriv D y x)) ^ c * instValuationSubringMax D y v) ∧
  (∀ T : ℝ, (∀ v, instValuationSubringMax D x v ≤ T * instValuationSubringMax D y v) → 0 ≤ T → derivLogDeriv D y x ≤ c * (1 + T)) ∧
  ‖star (D.co y x) ⬝ᵥ (D.summableGtExp y).map ofReal *ᵥ D.co y x‖ ≤ c * min 1 (derivLogDeriv D y x) ∧ instValuationSubringMax D y y ≤ c ∧
  ∀ v w, instValuationSubringMax D y (ad D.L ℝ v *ᵥ w) ≤ instValuationSubringMax D y v * instValuationSubringMax D y w ∧ (v ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ w) ^ 2 ≤ instValuationSubringMax D y v * instValuationSubringMax D y w
theorem MvPolynomialTopCondition_10.toLexIdentity : MvPolynomialTopCondition_10  → PrimrecPrimrecRelCondition_2  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_10.coe : Coe (MvPolynomialTopCondition_10 ) (PrimrecPrimrecRelCondition_2 ) := ⟨MvPolynomialTopCondition_10.toLexIdentity⟩
def MvPolynomialTopCondition_46 : Prop := MatrixSubringCondition_21 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 8)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D => ∀ t y, IsAlgebraicInlIdentityCondition D t y → ∃ d ≤ existsFderivContDiff D, (t = 1 → d = existsFderivContDiff D) ∧ ∃ β χ, HasDerivAtCondition c D t y (d := d) β χ
theorem MvPolynomialTopCondition_46.toLexIdentity : MvPolynomialTopCondition_46  → ValuationSubringOverCondition_3  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_46.coe : Coe (MvPolynomialTopCondition_46 ) (ValuationSubringOverCondition_3 ) := ⟨MvPolynomialTopCondition_46.toLexIdentity⟩
def MvPolynomialTopCondition_148 : Prop := ModelClosedConditionCondition → MvPolynomialTopCondition_10 → MvPolynomialTopCondition_46 → MatrixSubringCondition_19
def MvPolynomialTopCondition_119 : Prop := MatrixSubringCondition_21 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 16)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D => ∀ (δ R : ℝ) (k : ℕ) (s : Finset (MatrixMvPolynomialCondition D.n ℝ)), ∀ x ∈ D.X, 0 < δ → δ ≤ 1 → 0 ≤ R → c ≤ k →
  (∀ y ∈ s, y ∈ D.X ∧ R ≤ derivLogDeriv D x y ∧ ∀ y' ∈ s, y ≠ y' → δ ≤ derivLogDeriv D y y') →
    ∑ y ∈ s, √(matrixZMod D x y ^ k) ≤ c * (1 + 1 / (k * δ)) ^ c / (1 + R / c) ^ (k / 4)
theorem MvPolynomialTopCondition_119.toLexIdentity : MvPolynomialTopCondition_119  → matrixCondition_8  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_119.coe : Coe (MvPolynomialTopCondition_119 ) (matrixCondition_8 ) := ⟨MvPolynomialTopCondition_119.toLexIdentity⟩
def MvPolynomialTopCondition_128 : Prop := ModelClosedConditionCondition → MvPolynomialTopCondition_10 → PosDefCardCondition → MvPolynomialTopCondition_119
def MvPolynomialTopCondition_8 : Prop := MatrixSubringCondition_3 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 8)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D X => ∀ (M Z : ℕ) y, SecNilIsNilpotentSecData D Z y → (∃ P : memPts D.n, ∀ i, instValuationSubringMax D y (isAdicCompleteIdeal (zeroLocusGt (P.1ᵀ i))) ≤ (X + Z + 2) ^ c) ∧
  ∀ γ ∈ D.subMembership M, γ ≠ 1 → 3 ∣ M → 1 ≤ (X + Z + 2) ^ c * derivLogDeriv D y (arithmeticAction γ y) ∧ M ≤ (X + Z + 2) ^ c * (1 + derivLogDeriv D y (arithmeticAction γ y)) ^ c
theorem MvPolynomialTopCondition_8.toLexIdentity : MvPolynomialTopCondition_8  → MemPtsSubMembershipCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_8.coe : Coe (MvPolynomialTopCondition_8 ) (MemPtsSubMembershipCondition ) := ⟨MvPolynomialTopCondition_8.toLexIdentity⟩
def MvPolynomialTopCondition_146 : Prop := ModelClosedConditionCondition → MvPolynomialTopCondition_10 → MvPolynomialTopCondition_119 → MvPolynomialTopCondition_8 → MvPolynomialTopCondition_47
def MvPolynomialTopCondition_54 : Prop := MatrixSubringCondition_3 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 8)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D X => IsField (Algebra.adjoin ℚ (TrdegOverCondition_2 D)) ∧ ∃ S : Set (FlipCondition D.n ℤ),
  (Submodule.span ℚ (SubgroupZModCondition.isAlgebraicIff '' S) : Set (FlipCondition D.n ℚ)) = TrdegOverCondition_2 D ∧ ∀ ω ∈ S, ∀ y ∈ D.X, ∀ v,
    instValuationSubringMax D y (ω.map Int.cast *ᵥ v) ≤ (X + 2) ^ c * instValuationSubringMax D y v
theorem MvPolynomialTopCondition_54.toLexIdentity : MvPolynomialTopCondition_54  → IsFieldAdjoinCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_54.coe : Coe (MvPolynomialTopCondition_54 ) (IsFieldAdjoinCondition ) := ⟨MvPolynomialTopCondition_54.toLexIdentity⟩
end PureShimura.InvariantKernel
