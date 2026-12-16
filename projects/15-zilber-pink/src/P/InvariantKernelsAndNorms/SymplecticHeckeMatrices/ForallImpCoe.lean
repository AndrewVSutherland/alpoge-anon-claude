import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.ToRToBlocks
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.ForallImpCoe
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
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 pNeEval ofRealIdentity spanBound matrixInProof_36 toR derivationInProof SubringIsHomogeneousOneData PrimesPminLogPminData)
open MvPolynomial
section
variable {g : ℕ}
variable (D : Dt) (l : FlipCondition D.n ℚ) (r : Fin D.n → matrixSymplecticGroup g ℚ) (τ : MatrixMvPolynomialCondition D.n ℝ → Pt g)
end
def MatrixSubringCondition_15 (naturalInProof_36 : ℕ) (Sₜ : PureShimuraBounds.SizeBounds.EncArrTopEncData) (P : ℕ → ℚ → ∀ (D : Dt) {g : ℕ}, FlipCondition D.n ℚ → (Fin D.n → matrixSymplecticGroup g ℚ) → (MatrixMvPolynomialCondition D.n ℝ → Pt g) → ℕ → Prop) : Prop :=
  ∀ n g q, PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 g).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 q).depGt (Sₜ)))) naturalInProof_36 PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => ∀ (D : Dt) l r τ B, D.n ≤ n → IsStarProjectionCondition D → |(isKillingDistinct D.L ℤ).det| ≤ (B : ℕ) → submonoidEnd_2 (g := g) D l r τ B q → P c q D l r τ B
def MvPolynomialSubringCondition_5 : Prop := ∀ g, PureShimuraBounds.SizeBounds.PrimesPminLogPminData (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 8) (PureShimuraBounds.SizeBounds.subringInProof_5 g) fun M => (PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 g).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 M)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 8) PureShimuraBounds.SizeBounds.subringInProof_5 fun b => b > 0 ∧ ArithmeticActionDenCondition g M b) ∧ ∀ δ : SiegelModularVarieties.submoduleAddSubmonoid g, SiegelModularVarieties.CoreCondition (2 * M ^ 2) δ.1 1 → δ ∈ SiegelModularVarieties.adjoinLeSubmodule g M
theorem MvPolynomialSubringCondition_5.toLexIdentity : MvPolynomialSubringCondition_5  → SubringSubalgebraCondition_2  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialSubringCondition_5.coe : Coe (MvPolynomialSubringCondition_5 ) (SubringSubalgebraCondition_2 ) := ⟨MvPolynomialSubringCondition_5.toLexIdentity⟩
def MatrixSubringCondition_14 : Prop := ∀ m, PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 m) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 8) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => ∀ (ψ e : FlipCondition m ℚ) g B, ψᵀ = -ψ → ψ.det ≠ 0 → DenMatrixCondition B ψ → DenMatrixCondition B ψ⁻¹ → DenMatrixCondition B e → e * e = e →
  eᵀ * ψ = ψ * e → e.rank = 2 * g → ∃ (σ : Matrix (idealMvPowerSeries_2 g) (Fin m) ℚ) (σ' : Matrix (Fin m) (idealMvPowerSeries_2 g) ℚ), σ * σ' = 1 ∧ σ' * σ = e ∧
    σ'ᵀ * ψ * σ' = J (Fin g) ℚ ∧ TrdegOverCondition ((B + 2) ^ c) σ ∧ TrdegOverCondition ((B + 2) ^ c) σ'
theorem MatrixSubringCondition_14.toLexIdentity : MatrixSubringCondition_14  → SubmoduleMvPolynomialCondition_2  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixSubringCondition_14.coe : Coe (MatrixSubringCondition_14 ) (SubmoduleMvPolynomialCondition_2 ) := ⟨MatrixSubringCondition_14.toLexIdentity⟩
def MatrixSubringCondition_5 : Prop := ∀ m, PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 m) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 8) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => ∀ (Q A : FlipCondition m ℝ) (U : Set (FlipCondition m ℤ)) (B : ℕ), Q.PosDef → A ^ 3 = -A →
  A ∈ Submodule.span ℝ (SiegelModularVarieties.matrixInProof_33 '' U) → (∀ u ∈ U, (∀ i j, |u i j| ≤ B) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧
    (SiegelModularVarieties.matrixInProof_33 u)ᵀ * Q = -(Q * SiegelModularVarieties.matrixInProof_33 u)) → ∃ d : ℕ, 0 < d ∧ d ≤ (B + 2) ^ c ∧ ∀ i j, PowLePowRightOneLeTwoCondition (c * Real.log (B + 2)) (d * (I * A i j)) ∧
      ∀ σ : ℂ ≃+* ℂ, (σ (I * A i j)).re = 0
theorem MatrixSubringCondition_5.toLexIdentity : MatrixSubringCondition_5  → PosDefSubmoduleCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixSubringCondition_5.coe : Coe (MatrixSubringCondition_5 ) (PosDefSubmoduleCondition ) := ⟨MatrixSubringCondition_5.toLexIdentity⟩
def MvPolynomialTopCondition_166 : Prop := MatrixSubringCondition_15 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 24)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c _ D g l r τ B => (∀ i j, ∃ f, D.OpensDifferentiableAtToMulData f ∧ ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), τ y i j = f y) ∧
  Set.InjOn τ (subgroupRingAut D (matrixInProof_6 l)) ∧ ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), (∀ x ∈ subgroupRingAut D (matrixInProof_6 l), ∃ Λ : Pt g, Λ.det ≠ 0 ∧
    matrixInProof_36 (τ x) * (1 + ∑ k, D.co y x k • matrixInProof_8 (r k)) = Λ * matrixInProof_36 (τ y)) ∧ ∀ Z, SecNilIsNilpotentSecData D Z y → (∃ δ : SiegelModularVarieties.submoduleAddSubmonoid g, ∀ i j,
      |ofRealIdentity (SiegelModularVarieties.arithmeticActionImpl δ.1 (τ y)) i j| ≤ (B + Z + 2) ^ c) ∧ (submoduleAddSubmonoid D Z y → ∃ U : Set (matrixSymplecticGroup g ℤ), ofRealIdentity (τ y) ∈ Submodule.span ℝ (SiegelModularVarieties.matrixInProof_33 '' U) ∧
        ∀ A ∈ U, SubringIsHomogeneousOneData A ∧ traceLeMul A ≤ (B + Z + 2) ^ c ∧ ∀ A' ∈ U, A * A' = A' * A)
theorem MvPolynomialTopCondition_166.toLexIdentity : MvPolynomialTopCondition_166  → MatrixInjOnCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_166.coe : Coe (MvPolynomialTopCondition_166 ) (MatrixInjOnCondition ) := ⟨MvPolynomialTopCondition_166.toLexIdentity⟩
def MatrixSubringCondition_37 : Prop := PureShimuraBounds.SizeBounds.SubmoduleIsHomogeneousCondition → MvPolynomialTopCondition_10 → MvPolynomialTopCondition_8 → MatrixSubringCondition → MvPolynomialTopCondition_166
def MatrixSubringCondition_18 : Prop := ∀ n g q, PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 g).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 q))) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 8) PureShimuraBounds.SizeBounds.subringInProof_5 fun (p : ℕ) => PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 g).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 q))) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 8) PureShimuraBounds.SizeBounds.subringInProof_5 fun (b : ℕ) => 0 < p ∧ 0 < b ∧ ∀ (D : Dt) l r τ B, D.n ≤ n → IsStarProjectionCondition D → submonoidEnd_2 (g := g) D l r τ B q →
  ∃ 𝒥, D.OpensDifferentiableAtToMulData 𝒥 ∧ ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), ‖𝒥 y‖ ^ 2 * cardEqT D y ^ p = ((τ y).map im).det ^ b
theorem MatrixSubringCondition_18.toLexIdentity : MatrixSubringCondition_18  → AnalyticOnNhdSymCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixSubringCondition_18.coe : Coe (MatrixSubringCondition_18 ) (AnalyticOnNhdSymCondition ) := ⟨MatrixSubringCondition_18.toLexIdentity⟩
def MvPolynomialTopCondition_31 : Prop := MatrixSubringCondition_15 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 40)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c _ D g l _ τ B => l = 1 → ∀ N : ℕ, 0 < N → ∃ Γ, MatrixZModCondition D Γ ((B + N + 2) ^ c) ∧ ∀ γ ∈ Γ, ∃ δ : SiegelModularVarieties.submoduleAddSubmonoid g,
  SiegelModularVarieties.CoreCondition N δ.1 1 ∧ ∀ y ∈ D.X, τ (arithmeticAction γ y) = SiegelModularVarieties.arithmeticActionImpl δ.1 (τ y)
theorem MvPolynomialTopCondition_31.toLexIdentity : MvPolynomialTopCondition_31  → CoreConditionArithmeticAction  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_31.coe : Coe (MvPolynomialTopCondition_31 ) (CoreConditionArithmeticAction ) := ⟨MvPolynomialTopCondition_31.toLexIdentity⟩
def MvPolynomialSubringCondition_7 : Prop := ∀ g, PureShimuraBounds.SizeBounds.PrimesPminLogPminData (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 48) (PureShimuraBounds.SizeBounds.subringInProof_5 g) fun M => ∀ (D : Dt) r τ B q p b 𝒥, IsStarProjectionCondition D → submonoidEnd_2 (g := g) D 1 r τ B q → intermediateFieldInProof D 1 τ p b 𝒥 →
  (∀ N : ℕ, 0 < N → ∀ P : MvPolynomial _ ℂ, P.IsHomogeneous (2 * b) → (fun y => 𝒥 y * eval (spanBound (M * N) (τ y)) P) ∈ D.castGtDet) ∧
    ∀ Γ Y k f, MatrixZModCondition D Γ Y → mvPowerSeries_2 D Γ 1 (p * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖fderivEqAdd D τ M b 𝒥 y‖ ^ k
theorem MvPolynomialSubringCondition_7.toLexIdentity : MvPolynomialSubringCondition_7  → IsAlgClosedMvPolynomialCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialSubringCondition_7.coe : Coe (MvPolynomialSubringCondition_7 ) (IsAlgClosedMvPolynomialCondition ) := ⟨MvPolynomialSubringCondition_7.toLexIdentity⟩
section
variable {g : ℕ} (D : Dt) (τ : MatrixMvPolynomialCondition D.n ℝ → Pt g) (M p b : ℕ) (𝒥 : MatrixMvPolynomialCondition D.n ℝ → ℂ) (Γ : Subgroup (memPts D.n)) (B c : ℕ)
end
end PureShimura.InvariantKernel
