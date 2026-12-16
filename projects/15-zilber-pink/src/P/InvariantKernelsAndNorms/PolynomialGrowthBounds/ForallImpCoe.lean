import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.SpanIsWeightedHomogeneous
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.ForallImpCoe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.AevalIdentityDenseConditionCondition
open Matrix Complex MvPolynomial
open W hiding MvPolynomialSubringCondition_3 PlaceValuationIdentityCondition PtsFullCondition ForAllDataMatrixCondition EtaleCoordinatesCondition SubmoduleMatrixAlgebraicCondition MatrixLieCondition KInProof AddSubgroupFamCondition CardCondition_4 AddSubgroupLinearIndependent ForAllDataIdealCondition IsAlgClosedAlgCondition SpanConditionCondition SpanCondition CharZeroFiniteDimensionalCondition NormedAddCommGroupInnerProduct_2 IsStarProjectionCondition_2 IsCompactSpanBoundCondition
open AutomorphicForms (Bd adjoinEqA StarCastGtCondition cardEqT kroneckerMapEqTrace)
open InvariantKernel hiding SubsemiringDepCoprimeCondition LocMeasureCondition_3 AddSubgroupFamCondition AddSubgroupLinearIndependent HImageDisjointAckConditionCondition SubsemiringDepMatrixCondition_2
open FixedLocusForms (AddSubgroupDiffDifferentiableData rootsInProof)
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 pNeEval ofRealIdentity spanBound matrixInProof_36 toR derivationInProof SubringIsHomogeneousOneData PrimesPminLogPminData)
def MvPolynomialSubringCondition_21 : Prop := ∀ g, PureShimuraBounds.SizeBounds.PrimesPminLogPminData (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 8) (PureShimuraBounds.SizeBounds.subringInProof_5 g) fun M => ∀ τ ∈ pNeEval g, ∀ N : ℕ, 0 < N → ∃ T : Finset ℂ, T.card ≤ 8 * (M * N) ^ (4 * g + 2) ∧
  ∀ σ : ℂ ≃+* ℂ, (∀ z, z ^ (2 * (M * N) ^ 2) = 1 → σ z = z) → SiegelModularVarieties.IdealIndRenameBindData (spanBound M τ) (σ ∘ spanBound M τ) → ∀ i j,
    σ (spanBound (M * N) τ i / spanBound (M * N) τ j) ∈ T
theorem MvPolynomialSubringCondition_21.toLexIdentity : MvPolynomialSubringCondition_21  → logBound_19  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialSubringCondition_21.coe : Coe (MvPolynomialSubringCondition_21 ) (logBound_19 ) := ⟨MvPolynomialSubringCondition_21.toLexIdentity⟩
section
variable {A κ : Type} (X : Set A)
end
def MatrixSubringCondition_32 : Prop := ∀ e, PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 e) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 8) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => ∀ (A κ : Type) [Fintype κ] (X : Set A) (a : A → ℂ) (b : A → κ → ℂ) (k Δ : ℕ) (B : ℝ),
  0 < k → 0 ≤ B → subringInProof_5 X (fun o : Option κ => o.elim k fun _ => 1) (fun y o => o.elim (a y) (b y)) e Δ ((Δ + k + 2) ^ c) B →
  (∃ I : Fin (e + 1) → κ, AlgebraicIndependentIntermediate X fun y => b y ∘ I) → Int X Set.univ k a b → ∃ d, d ≠ 0 ∧
    PowLePowRightOneLeTwoCondition ((Δ + k + Fintype.card κ + B + 2) ^ c) d ∧ SubmoduleMvPolynomialCondition X ((Δ + k + Fintype.card κ + B + 2) ^ c) k (fun y => d * a y) b
theorem MatrixSubringCondition_32.toLexIdentity : MatrixSubringCondition_32  → MvPolynomialCardCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixSubringCondition_32.coe : Coe (MatrixSubringCondition_32 ) (MvPolynomialCardCondition ) := ⟨MatrixSubringCondition_32.toLexIdentity⟩
def MvPolynomialSubringCondition_9 : Prop := ∀ g, PureShimuraBounds.SizeBounds.PrimesPminLogPminData (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 12) (PureShimuraBounds.SizeBounds.subringInProof_5 g) fun M => PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 g).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 M)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 12) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => ∀ τ ∈ SiegelModularVarieties.pNeEval g, ∀ (B : ℝ) (N : ℕ), 0 ≤ B → 0 < N → CardCondition B (SiegelModularVarieties.spanBound M τ) →
  CardCondition ((B + N + 2) ^ c) (SiegelModularVarieties.spanBound (M * N) τ) ∧ ∀ α ∈ symplecticGroup (Fin g) ℚ, (∀ i j, (α i j).den ∣ N) →
    CardCondition ((B + N + 2) ^ c) (Sum.elim (fun i => SiegelModularVarieties.spanBound M (SiegelModularVarieties.castToBlocks α τ) i ^ 2)
      fun i => ((matrixInProof_8 α).toBlocks₂₁ * τ + (matrixInProof_8 α).toBlocks₂₂).det * SiegelModularVarieties.spanBound M τ i ^ 2)
theorem MvPolynomialSubringCondition_9.toLexIdentity : MvPolynomialSubringCondition_9  → CardConditionSpanBoundCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialSubringCondition_9.coe : Coe (MvPolynomialSubringCondition_9 ) (CardConditionSpanBoundCondition ) := ⟨MvPolynomialSubringCondition_9.toLexIdentity⟩
def MvPolynomialSubringCondition_18 : Prop := ∀ g, PureShimuraBounds.SizeBounds.PrimesPminLogPminData (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 16) (PureShimuraBounds.SizeBounds.subringInProof_5 g) fun M => PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 g).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 M)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 16) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => ∀ τ ∈ SiegelModularVarieties.pNeEval g, ∀ (N : ℕ) (U : Set (SiegelModularVarieties.matrixSymplecticGroup g ℤ)),
  (∀ A ∈ U, (∀ A' ∈ U, A * A' = A' * A) ∧ SiegelModularVarieties.ofRealIdentity τ * A.map Int.cast = A.map Int.cast * SiegelModularVarieties.ofRealIdentity τ ∧
    -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ N) →
  SiegelModularVarieties.ofRealIdentity τ ∈ Submodule.span ℝ ((fun A => A.map Int.cast) '' U) → CardCondition ((N + 2) ^ c) (SiegelModularVarieties.spanBound M τ)
theorem MvPolynomialSubringCondition_18.toLexIdentity : MvPolynomialSubringCondition_18  → CastTraceCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialSubringCondition_18.coe : Coe (MvPolynomialSubringCondition_18 ) (CastTraceCondition ) := ⟨MvPolynomialSubringCondition_18.toLexIdentity⟩
def MvPolynomialSubringCondition_15 : Prop := ∀ g, PureShimuraBounds.SizeBounds.PrimesPminLogPminData (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 20) (PureShimuraBounds.SizeBounds.subringInProof_5 g) fun M => PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 g).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 M)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 20) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => ∀ τ ∈ pNeEval g, ∀ τ' ∈ pNeEval g, ∀ φ (N : ℕ) (B : ℝ) (Λ : Pt g), 0 ≤ B → DetToRCondition N τ τ' φ →
  matrixInProof_36 τ' * matrixInProof_8 φ = Λ * matrixInProof_36 τ → CardCondition B (spanBound M τ) →
    CardCondition ((B + N + 2) ^ c) (Sum.elim (fun i => spanBound M τ i ^ 2) fun i => Λ.det * spanBound M τ' i ^ 2)
theorem MvPolynomialSubringCondition_15.toLexIdentity : MvPolynomialSubringCondition_15  → ContainsSpecialLinearCardCondition_2  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialSubringCondition_15.coe : Coe (MvPolynomialSubringCondition_15 ) (ContainsSpecialLinearCardCondition_2 ) := ⟨MvPolynomialSubringCondition_15.toLexIdentity⟩
def MatrixSubringCondition_5 : Prop := ∀ m, PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 m) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 12) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => ∀ (Q A : FlipCondition m ℝ) (U : Set (FlipCondition m ℤ)) (B : ℕ), Q.PosDef → A ^ 3 = -A →
  A ∈ Submodule.span ℝ (SiegelModularVarieties.matrixInProof_33 '' U) → (∀ u ∈ U, (∀ i j, |u i j| ≤ B) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧
    (SiegelModularVarieties.matrixInProof_33 u)ᵀ * Q = -(Q * SiegelModularVarieties.matrixInProof_33 u)) → ∃ d : ℕ, 0 < d ∧ d ≤ (B + 2) ^ c ∧ ∀ i j, PowLePowRightOneLeTwoCondition (c * Real.log (B + 2)) (d * (I * A i j)) ∧
      ∀ σ : ℂ ≃+* ℂ, (σ (I * A i j)).re = 0
theorem MatrixSubringCondition_5.toLexIdentity : MatrixSubringCondition_5  → PosDefSubmoduleCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixSubringCondition_5.coe : Coe (MatrixSubringCondition_5 ) (PosDefSubmoduleCondition ) := ⟨MatrixSubringCondition_5.toLexIdentity⟩
section
variable {g : ℕ} (D : Dt) (τ : MatrixMvPolynomialCondition D.n ℝ → Pt g)
variable (M p b : ℕ) (𝒥 : MatrixMvPolynomialCondition D.n ℝ → ℂ) (Γ : Subgroup (memPts D.n)) (B c : ℕ)
end
def MvPolynomialSubringCondition_13 : Prop := ∀ p b, MatrixSubringCondition_15 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 48)) (Sₜ := (PureShimuraBounds.SizeBounds.subringInProof_5 p).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 b)) fun c _ D _ l _ τ B => ∀ 𝒥 B₀, IsFrame D.L D.y₀ D.y₀ B₀ → intermediateFieldInProof D l τ p b 𝒥 → ∃ s : ℂ, s ≠ 0 ∧
  ∀ T y, aevalIff_2 l y = y → submoduleAddSubmonoid D T y → ∀ T' ≥ (B + T + 2) ^ c, BtImpl D τ B₀ p b (fun x => s * 𝒥 x) y T' ((T' + 2) ^ c)
theorem MvPolynomialSubringCondition_13.toLexIdentity : MvPolynomialSubringCondition_13  → IntermediateFieldAevalIffCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialSubringCondition_13.coe : Coe (MvPolynomialSubringCondition_13 ) (IntermediateFieldAevalIffCondition ) := ⟨MvPolynomialSubringCondition_13.toLexIdentity⟩
def MatrixSubringCondition_39 : Prop := ∀ e, PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 e) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 16) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => ∀ (A κ : Type) [Fintype κ] (X : Set A) (z : A → κ → ℂ) (Δ : ℕ) (B : ℝ), 0 ≤ B →
  subringInProof_5 X (fun _ => 1) z e Δ ((Δ + 2) ^ c) B → AnalyticAtInjectiveCondition_2 X z e → ∃ (δ m : ℕ) (𝒟 : Fin m → MvPolynomial κ ℂ), δ + m ≤ (Δ + 2) ^ c ∧
    (∀ y ∈ X, ∃ j, eval (z y) (𝒟 j) ≠ 0) ∧ ∀ j, (𝒟 j).IsHomogeneous δ ∧ (∀ μ, PowLePowRightOneLeTwoCondition ((Δ + Fintype.card κ + B + 2) ^ c) ((𝒟 j).coeff μ)) ∧
      ∀ k f i (P Q : MvPolynomial κ ℂ), Int X Set.univ k f z → P.IsHomogeneous (i + k) → Q.IsHomogeneous i → (∃ y ∈ X, eval (z y) Q ≠ 0) →
        (∀ y ∈ X, f y * eval (z y) Q = eval (z y) P) → ∃ R : MvPolynomial κ ℂ, R.IsHomogeneous (δ + k) ∧
          ∀ y ∈ X, eval (z y) Q ≠ 0 → f y * eval (z y) (𝒟 j) = eval (z y) R
theorem MatrixSubringCondition_39.toLexIdentity : MatrixSubringCondition_39  → IsHomogeneousAdjoinCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MatrixSubringCondition_39.coe : Coe (MatrixSubringCondition_39 ) (IsHomogeneousAdjoinCondition ) := ⟨MatrixSubringCondition_39.toLexIdentity⟩
def MvPolynomialSubringCondition_19 : Prop := ∀ g, PureShimuraBounds.SizeBounds.PrimesPminLogPminData (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 88) (PureShimuraBounds.SizeBounds.subringInProof_5 g) fun M => ∀ q p b c₁, 0 < b → ArithmeticActionDenCondition g M b → CutOutInWeightTopCondition (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 88)) (Sₜ := (PureShimuraBounds.SizeBounds.subringInProof_5 g).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 M).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 q).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 p).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 b).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 c₁)))))) fun c D B _ t => ∀ r τ 𝒥 Γ k,
  submonoidEnd_2 (g := g) D 1 r τ B q → intermediateFieldInProof D 1 τ p b 𝒥 → MatrixZModCondition D Γ B → ModelEmbZetaZetaData D τ M p b 𝒥 Γ B c₁ →
  (∀ i B' l, KInProof D B' (t i) l → MvPolynomialMemEvalIsPrimeData D τ M p b 𝒥 Γ (B + B') c₁ l k) → MvPolynomialMemEvalIsPrimeData D τ M p b 𝒥 Γ B c 1 k
theorem MvPolynomialSubringCondition_19.toLexIdentity : MvPolynomialSubringCondition_19  → SubmonoidEndIntermediateField  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialSubringCondition_19.coe : Coe (MvPolynomialSubringCondition_19 ) (SubmonoidEndIntermediateField ) := ⟨MvPolynomialSubringCondition_19.toLexIdentity⟩
def MvPolynomialSubringCondition_20 : Prop := ∀ g, PureShimuraBounds.SizeBounds.PrimesPminLogPminData (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 64) (PureShimuraBounds.SizeBounds.subringInProof_5 g) fun M => ∀ D₀ n q p b c₁, IsStarProjectionCondition D₀ → ContainsSpecialLinearImpl D₀ → 0 < b → 0 < p → ArithmeticActionDenCondition g M b → PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 g).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 M).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 q).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 p).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 b).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 c₁)))))))) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 64) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) =>
  ∀ D ι r τ B 𝒥 Γ d k, IsStarProjectionCondition D → D.n ≤ n → PrimeMatrixCondition D₀ D ι B B → submonoidEnd_2 (g := g) D 1 r τ B q → intermediateFieldInProof D 1 τ p b 𝒥 → MatrixZModCondition D Γ B → d ≤ B →
    SubmoduleLiftCondition D 1 τ (fun _ => Γ) D.X d → ModelEmbZetaZetaData D τ M p b 𝒥 Γ B c₁ → MvPolynomialMemEvalIsPrimeData D τ M p b 𝒥 Γ B c 1 k
theorem MvPolynomialSubringCondition_20.toLexIdentity : MvPolynomialSubringCondition_20  → ContainsSpecialLinearSubmonoidEnd  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialSubringCondition_20.coe : Coe (MvPolynomialSubringCondition_20 ) (ContainsSpecialLinearSubmonoidEnd ) := ⟨MvPolynomialSubringCondition_20.toLexIdentity⟩
section
variable (D : Dt) (y₀ : MatrixMvPolynomialCondition D.n ℝ) (t : Fin 2 → FlipCondition D.n ℚ) (η : ℝ) (Γ : Subgroup (memPts D.n)) (B T k : ℕ)
end
def MvPolynomialFamCondition : Prop := ∀ η > 0, CutOutInWeightTopCondition (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 80)) (Sₜ := PureShimuraBounds.SizeBounds.idealMvPolynomial_2 η) fun c D X y₀ t => ∀ Γ Y B k β F, MatrixZModCondition D Γ Y → (X + Y + k + 2) ^ c ≤ B → 0 ≤ β →
  FamImpl D y₀ t η Γ B (B ^ c) k β F → ∃ (r : ℕ) (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) (w : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧
    Span D D.X (mvPowerSeries_2 D Γ 1 k) z ∧ w ≤ (X + Y + k + 2) ^ c ∧ rootsInProof D Γ w v ∧ ∀ l y, KInProof D B (t 0) l → aevalIff_2 l y = y → submoduleAddSubmonoid D B y → v y ≠ 0 →
      CardCondition ((B + β + 2) ^ c) fun o : Option (Fin r) => o.elim (F 0 l y) (z y)
theorem MvPolynomialFamCondition.toLexIdentity : MvPolynomialFamCondition  → NumberFieldGeneralPositionCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialFamCondition.coe : Coe (MvPolynomialFamCondition ) (NumberFieldGeneralPositionCondition ) := ⟨MvPolynomialFamCondition.toLexIdentity⟩
def MvPolynomialSubringCondition_11 : Prop := ∀ g, PureShimuraBounds.SizeBounds.PrimesPminLogPminData (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 32) (PureShimuraBounds.SizeBounds.subringInProof_5 g) fun M => ∀ n q p b c₁, PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 g).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 M).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 q).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 p).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 b).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 c₁))))))) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 32) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => ∀ (D : Dt) l l' r r' τ τ' B B₀ 𝒥 zetaInProof_4 γ φ y, D.n ≤ n → IsStarProjectionCondition D →
  |(isKillingDistinct D.L ℤ).det| ≤ (B : ℕ) → IsFrame D.L D.y₀ D.y₀ B₀ → submonoidEnd_2 (g := g) D l r τ B q → submonoidEnd_2 D l' r' τ' B q → γ ∈ D.subMembership 3 → aevalIff_2 l y = y →
  aevalIff_2 l' (arithmeticAction γ y) = arithmeticAction γ y → submoduleAddSubmonoid D B y → DetToRCondition B (τ y) (τ' (arithmeticAction γ y)) φ → 𝒥 y ≠ 0 → zetaInProof_4 (arithmeticAction γ y) ≠ 0 → (∀ T ≥ (B + 2) ^ c₁,
    BtImpl D τ B₀ p b 𝒥 y T ((T + 2) ^ c₁) ∧ BtImpl D τ' B₀ p b zetaInProof_4 (arithmeticAction γ y) T ((T + 2) ^ c₁)) →
  CardCondition ((B + 2) ^ c) (Sum.elim (fderivEqAdd D τ' M b zetaInProof_4 (arithmeticAction γ y)) (D.castGt (adjoinEqA D γ) y ^ p • fderivEqAdd D τ M b 𝒥 y))
theorem MvPolynomialSubringCondition_11.toLexIdentity : MvPolynomialSubringCondition_11  → DetSubmonoidEndCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialSubringCondition_11.coe : Coe (MvPolynomialSubringCondition_11 ) (DetSubmonoidEndCondition ) := ⟨MvPolynomialSubringCondition_11.toLexIdentity⟩
def MvPolynomialTopCondition_133 : Prop := MatrixDepGtCondition_4 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 96)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) addSubgroupInProof_2 PureShimuraBounds.SizeBounds.AevalMatrixCondition (fun τ => (PureShimuraBounds.SizeBounds.subringInProof_5 τ.1).depGt (PureShimuraBounds.SizeBounds.idealMvPolynomial_2 τ.2)) (fun τ : ℕ × ℝ => 0 < τ.1 ∧ 0 < τ.2) fun c τ D X y₀ t => ∀ M k B T, 0 < M → 3 ∣ M →
  ∃ F, FamImpl D y₀ t τ.2 (D.subMembership M) B T (τ.1 * k) ((X + M + k + B + T + 2) ^ c) F
theorem MvPolynomialTopCondition_133.toLexIdentity : MvPolynomialTopCondition_133  → AddSubgroupFamCondition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_133.coe : Coe (MvPolynomialTopCondition_133 ) (AddSubgroupFamCondition ) := ⟨MvPolynomialTopCondition_133.toLexIdentity⟩
def MvPolynomialTopCondition_38 : Prop := MatrixDepGtCondition_4 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 104)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) addSubgroupInProof_2 PureShimuraBounds.SizeBounds.AevalMatrixCondition PureShimuraBounds.SizeBounds.subringInProof_5 (fun w₀ : ℕ => 0 < w₀) fun c w₀ D X _ t => ∀ M w B, 0 < M → 3 ∣ M → w₀ ∣ w →
  ∃ (r : ℕ) (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) (w' : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.subringInProof_4 M w) z ∧
    w' ≤ (X + M + w + 2) ^ c ∧ rootsInProof D (D.subMembership M) w' v ∧ ∀ l y, KInProof D B (t 0) l → aevalIff_2 l y = y → submoduleAddSubmonoid D B y → v y ≠ 0 → z y ≠ 0 →
      CardCondition ((X + M + w + B + 2) ^ c) (z y)
theorem MvPolynomialTopCondition_38.toLexIdentity : MvPolynomialTopCondition_38  → AddSubgroupLinearIndependent  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.SizeBounds.matrixInProof_7.sumMemMulCommMem fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance MvPolynomialTopCondition_38.coe : Coe (MvPolynomialTopCondition_38 ) (AddSubgroupLinearIndependent ) := ⟨MvPolynomialTopCondition_38.toLexIdentity⟩
end PureShimura.AevalIdentityDenseConditionCondition
