import P.PureShimuraVarieties.GeneralPosition.YU

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdelicGaloisAction
open Matrix Complex MvPolynomial PureShimura.Dt
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F (isHomogeneousIdentity)

structure SubgroupMemPtsMvPolynomialDerivData (D : Dt) (M : ℕ) (Λ : Subgroup (memPts D.n)) (k : ℕ) {κ : Type} [Fintype κ] (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) : Prop where
  isHomogeneousIdentity : 0 < k ∧ 0 < M ∧ 3 ∣ M ∧ mvPolynomialInProof_2.AddSubgroupEncardCondition D M Λ ∧ ∀ i, (fun y => θ y i) ∈ D.castGtDet ∧ mvPolynomialInProof_2.matrixInProof_18 D Λ k fun y => θ y i
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, IdealIndRenameBindData (θ y) (θ y') → y' ∈ fixedFieldMemIcc (D.subMembership M) {y}
  imm : ∀ y, D.MetricBallCondition y → ∀ s : ℂ, (∀ i, deriv (fun t => θ (y t) i) 0 = s * θ (y 0) i) →
    ∀ i, deriv (fun t => D.co D.y₀ (y t) i) 0 = 0
  mvPolynomialIffAeval : ∀ x ∈ D.X, ∃ (j : ℕ) (h : MvPolynomial κ ℂ), 0 < j ∧ h.IsHomogeneous j ∧ eval (θ x) h ≠ 0 ∧ ∀ ε : ℝ, 0 < ε →
    ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, ε * ‖θ y‖ ^ j ≤ ‖eval (θ y) h‖ → θ y ≠ 0 → y ∈ fixedFieldMemIcc Λ K
def SubgroupSubmoduleCondition_2 : Prop := ∀ (D : Dt) M Λ k (κ : Type) [Fintype κ] (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ), SubgroupMemPtsMvPolynomialDerivData D M Λ k θ →
  ∀ W, submoduleResidueField D M W → SiegelModularVarieties.F.ClosedImpl D.X (isHomogeneousIdentity θ) W
def SubgroupZModCondition_3 : Prop := UniformBoundsCondition fun D D' E e => ∀ M Λ Λ' k k' (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ)
  (θ' : MatrixMvPolynomialCondition D'.n ℝ → κ' → ℂ), SubgroupMemPtsMvPolynomialDerivData D M Λ k θ → SubgroupMemPtsMvPolynomialDerivData D' M Λ' k' θ' → ∃ addSubgroupMatrix_4, SubgroupMemPtsMvPolynomialDerivData E M addSubgroupMatrix_4 (k * k')
    (intermediateFieldIdentity e (fun x (I : Fin k' → κ) => ∏ j, θ x (I j)) fun x (I : Fin k → κ') => ∏ j, θ' x (I j))
def SubgroupMemPtsCondition_2 : Prop := DerivationSubringCondition fun _ D ρ π => ∀ T, ExpSymArithmeticActionCondition ρ π T → ∀ M, 0 < M → 3 ∣ M → ∃ (Λ : Subgroup (memPts D.n)) (k : ℕ) (κ : Type)
  (_ : Fintype κ) (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ), SubgroupMemPtsMvPolynomialDerivData D M Λ k θ ∧ ∀ σ y y' u, T.SrcTgtCoreConditionToRData σ y y' u → ∃ A : Matrix κ κ ℂ,
    ∀ x' ∈ D.X, ∃ x, T.CoreConditionGeneralPosition σ u M x x' ∧ IdealIndRenameBindData (fun i => σ (θ x i)) (A *ᵥ θ x')
end PureShimura.AdelicGaloisAction
