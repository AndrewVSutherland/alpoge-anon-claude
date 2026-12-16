import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.EFromBlocks
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.ForallImpCoe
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
open SiegelModularVarieties (Pt matrixSymplecticGroup)
section
variable {D : Dt} {m : ℕ} (ρ : Fin D.n → FlipCondition m ℚ) (ψ a : FlipCondition m ℚ) (z : FlipCondition m ℝ)
end
def MatrixSubringCondition_41 (naturalInProof_36 : ℕ) (Sₜ : PureShimuraBounds.SizeBounds.EncArrTopEncData) (P : ℕ → ∀ (D : Dt) {m : ℕ}, (Fin D.n → FlipCondition m ℚ) → FlipCondition m ℚ → FlipCondition m ℚ → FlipCondition m ℝ → MatrixMvPolynomialCondition D.n ℝ → (Fin 2 → FlipCondition D.n ℚ) →
    (Fin 2 → FlipCondition m ℚ) → ℕ → ℚ → Prop) : Prop := ∀ n m, PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 m).depGt (Sₜ))) naturalInProof_36 PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => ∀ (D : Dt) ρ ψ a z y t e X q, D.n ≤ n →
  subsemiringMvPolynomial (m := m) ρ ψ a z y t e X q → P c D ρ ψ a z y t e X q
def MatrixDepGtCondition_3 : Prop := ∀ D₀ m₀ ρ₀ matrixInProof_953 a₀ z₀ y₀ t₀ e₀, CardSubMembershipCondition (D := D₀) (m := m₀) ρ₀ matrixInProof_953 a₀ y₀ z₀ t₀ e₀ → ElimInrCondition_2 ρ₀ matrixInProof_953 z₀ y₀ → ∀ n, PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.Zd ρ₀ matrixInProof_953 a₀ y₀ z₀ t₀ e₀).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 n)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 24) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.Zd ρ₀ matrixInProof_953 a₀ y₀ z₀ t₀ e₀).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 n)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 24) PureShimuraBounds.SizeBounds.subringInProof_5 fun (q : ℚ) =>
  ∀ D ι X t, IsStarProjectionCondition D → D.n ≤ n → PrimeMatrixCondition D₀ D ι X X → matrixInProof_7 D ι t₀ t → ∃ m ρ ψ a z e, subsemiringMvPolynomial (m := m) ρ ψ a z (aevalIff_2 ι y₀) t e ((X + 2) ^ c) q ∧
    SubmoduleParSubalgebraMatrixBindData ρ ψ a z ι ρ₀ matrixInProof_953 a₀ z₀ e₀ e ((X + 2) ^ c)
theorem MatrixDepGtCondition_3.toLexIdentity : MatrixDepGtCondition_3  → BaseVarArithmeticActionCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixDepGtCondition_3.coe : Coe (MatrixDepGtCondition_3 ) (BaseVarArithmeticActionCondition ) := ⟨MatrixDepGtCondition_3.toLexIdentity⟩
def MvPolynomialTopCondition_145 : Prop := MatrixSubringCondition_41 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 48)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c D m ρ ψ a z _ t e X _ => (∀ h ∈ subgroupInProof_4 D, ∃ A, Lift ρ ψ a h A) ∧ (∀ y ∈ D.X, ElimInrCondition_2 ρ ψ z y) ∧
  (∀ B α i, submonoidInProof_4 D B α → ∃ e', subringInProof_7 ρ ψ a (matrixInProof_6 α) (e i) e' ∧ DenMatrixCondition ((X + B + 2) ^ c) e' ∧ ∀ γ ∈ D.subMembership 3,
    isAlgebraicIff γ * α * t i * α⁻¹ = α * t i * α⁻¹ * isAlgebraicIff γ → subringInProof_7 ρ ψ a (matrixInProof_6 (isAlgebraicIff γ * α)) (e i) e') ∧
  ∀ γ ∈ D.subMembership 3, ∃ A : FlipCondition m ℤ, A.det ≠ 0 ∧ (ψ⁻¹ * (SubgroupZModCondition.isAlgebraicIff A)ᵀ * ψ * SubgroupZModCondition.isAlgebraicIff A).trace ≤ (X + 2) ^ c ∧ SubgroupZModCondition.isAlgebraicIff A * a = a * SubgroupZModCondition.isAlgebraicIff A ∧
    ∀ x, matrixInProof_6 (SubgroupZModCondition.isAlgebraicIff A) * elimCard_3 ρ x = elimCard_3 ρ (arithmeticAction γ x) * matrixInProof_6 (SubgroupZModCondition.isAlgebraicIff A)
theorem MvPolynomialTopCondition_145.toLexIdentity : MvPolynomialTopCondition_145  → CardAlgOfSizeCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_145.coe : Coe (MvPolynomialTopCondition_145 ) (CardAlgOfSizeCondition ) := ⟨MvPolynomialTopCondition_145.toLexIdentity⟩
def MatrixMvPolynomialCondition_29 : Prop := IsHomogeneousAevalCondition → MvPolynomialTopCondition_10 → MvPolynomialTopCondition_8 → MatrixSubringCondition → MvPolynomialTopCondition_13 → SubsemiringDepCoprimeCondition → MvPolynomialTopCondition_145
def MatrixMvPolynomialCondition_17 : Prop := ∀ D₀ m₀ ρ₀ matrixInProof_953 a₀ z₀ y₀ t₀ e₀, CardSubMembershipCondition (D := D₀) (m := m₀) ρ₀ matrixInProof_953 a₀ y₀ z₀ t₀ e₀ → PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.Zd ρ₀ matrixInProof_953 a₀ y₀ z₀ t₀ e₀) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 8) PureShimuraBounds.SizeBounds.idealMvPolynomial_2 fun η => η > 0 ∧ ∀ D ι X t m ρ ψ a z e q,
  PrimeMatrixCondition D₀ D ι X X → matrixInProof_7 D ι t₀ t → subsemiringMvPolynomial (m := m) ρ ψ a z (aevalIff_2 ι y₀) t e X q → SubmoduleParSubalgebraMatrixBindData ρ ψ a z ι ρ₀ matrixInProof_953 a₀ z₀ e₀ e X →
  ∀ B T (α l : Fin 2 → _) (e' : Fin 2 → _) x, (∀ i, submonoidInProof_4 D B (α i) ∧ l i * α i = α i * t i ∧ subringInProof_7 ρ ψ a (matrixInProof_6 (α i)) (e i) (e' i)) →
    AevalIffSubgroupCondition D (aevalIff_2 ι y₀) t η T l x → (e' 0).rank ≤ (e' 1 * e' 0).rank + (minpoly ℚ a).natDegree
theorem MatrixMvPolynomialCondition_17.toLexIdentity : MatrixMvPolynomialCondition_17  → MatrixAevalIffCondition_2  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixMvPolynomialCondition_17.coe : Coe (MatrixMvPolynomialCondition_17 ) (MatrixAevalIffCondition_2 ) := ⟨MatrixMvPolynomialCondition_17.toLexIdentity⟩
def MatrixSubringCondition_23 : Prop := ∀ m, PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 m) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 16) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => ∀ (ψ a : FlipCondition m ℚ) (X : ℕ) (u : Fin 2 → FlipCondition m ℝ), ψᵀ = -ψ → ψ.det ≠ 0 → aᵀ * ψ + ψ * a = 0 →
  Irreducible (minpoly ℚ a) → DenMatrixCondition X ψ → DenMatrixCondition X ψ⁻¹ → DenMatrixCondition 1 a → -(a * a).trace ≤ X →
  (∀ i, u i ∈ Algebra.adjoin ℝ {matrixInProof_6 a} ∧ u i ^ 2 = -1) → (∃ Q : FlipCondition m ℝ, Q.PosDef ∧ (matrixInProof_6 a)ᵀ * Q = -(Q * matrixInProof_6 a)) →
  ∃ g ≤ m, ∃ (τ : Fin 2 → Pt g) (Z : Fin 2 → Set (matrixSymplecticGroup g ℤ)), (∀ i, τ i ∈ SiegelModularVarieties.pNeEval g ∧
    SiegelModularVarieties.ofRealIdentity (τ i) ∈ Submodule.span ℝ (SiegelModularVarieties.matrixInProof_33 '' Z i) ∧ ∀ A ∈ Z i, traceLeMul A ≤ (X + 2) ^ c ∧ SiegelModularVarieties.SubringIsHomogeneousOneData A ∧ ∀ A' ∈ Z i, A * A' = A' * A) ∧
    ∀ (Q j : FlipCondition m ℝ) (e : Fin 2 → FlipCondition m ℚ) (B : ℕ), Q.PosDef → j * matrixInProof_6 a = matrixInProof_6 a * j → jᵀ * matrixInProof_6 ψ + matrixInProof_6 ψ * j = 0 →
      (∀ i, e i * e i = e i ∧ (e i)ᵀ * ψ = ψ * e i ∧ a * e i = e i * a ∧ DenMatrixCondition B (e i) ∧ j * matrixInProof_6 (e i) = matrixInProof_6 (e i) * j ∧
        j ^ 2 * matrixInProof_6 (e i) = -matrixInProof_6 (e i) ∧ Q * matrixInProof_6 (e i) = matrixInProof_6 ψ * j * matrixInProof_6 (e i)) → (e 0).rank = (e 1).rank →
      (e 0).rank ≤ (e 1 * e 0).rank + (minpoly ℚ a).natDegree → PrimrecPrimrecRelCondition a u j e →
      ∃ φ φ' : Matrix (Fin m ⊕ SiegelModularVarieties.idealMvPowerSeries_2 g) (Fin m ⊕ SiegelModularVarieties.idealMvPowerSeries_2 g) ℚ, TrdegOverCondition ((X + B + 2) ^ c) φ ∧ φ' * φ = fromBlocks (e 0) 0 0 1 ∧
        φ = fromBlocks (e 1) 0 0 1 * φ * fromBlocks (e 0) 0 0 1 ∧ φ.map Rat.cast * fromBlocks j 0 0 (SiegelModularVarieties.ofRealIdentity (τ 0)) =
          fromBlocks j 0 0 (SiegelModularVarieties.ofRealIdentity (τ 1)) * φ.map Rat.cast ∧ ((fromBlocks ψ 0 0 (-J (Fin g) ℚ))⁻¹ * φᵀ *
            fromBlocks ψ 0 0 (-J (Fin g) ℚ) * φ).trace ≤ (X + B + 2) ^ c
theorem MatrixSubringCondition_23.toLexIdentity : MatrixSubringCondition_23  → UniformUniformBoundsCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixSubringCondition_23.coe : Coe (MatrixSubringCondition_23 ) (UniformUniformBoundsCondition ) := ⟨MatrixSubringCondition_23.toLexIdentity⟩
end PureShimura.FixedLocusForms
