import P.PureShimuraBounds.ZariskiClosureBounds.ExplicitInequalities
import P.PureShimuraBounds.ZariskiClosureBounds.Vright
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.SubgroupFiniteIndexCondition
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.HImageDisjointAckConditionCondition
import P.PureShimuraVarieties.GaloisActionOnPoints.RTendstoUniformlyOn

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CanonicalModels
open PureShimura PureShimura.Dt Matrix MvPolynomial Filter Topology
open SiegelModularVarieties (IdealIndRenameBindData)
open W (IsStarProjectionCondition PrimeMatrixCondition existsFderivContDiff aevalIff_2 matrixInProof_6)
open InvariantKernel (mvPowerSeries_2 MatrixZModCondition Span)
open GaloisActionOnPoints (numberFieldHeight HasDerivAtCondition BsImpl SubsemiringDepSubringCondition SubmoduleSpanCondition_4 inrIdentitySubmodule idealMatrix)

def expAevalIdentity {κ : Type} (b : ℕ) (x : κ → ℂ) : Prop := x ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i, IsAlgebraicSubringCondition b (s * x i)
section
variable (F : ℕ → ℕ) (D : Dt) {κ : Type} {r : ℕ}
def subgroupEquiv_3 (B : ℕ) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := D.FiniteDimensionalStarCondition y ∧ MvPolynomialMatrixCondition ℝ B y
def Val (R : ℕ) (u : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) : Prop := ∀ B ≥ R, ∀ y, subgroupEquiv_3 D B y → expAevalIdentity (F B) (u y)
def StarIdentityConstantCoeffCondition (f : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) : Prop := LinearIndependent ℂ fun i (y : D.X) => f y i
def TrdegOverCondition [Fintype κ] (k : ℕ) (u : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) : Prop := 0 < k ∧ ∀ j f, D.subringInProof_4 3 (k * j) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖u y‖ ^ j
structure SubgroupSubgroupOfCarrier (R : ℕ) : Prop where
  sd : mvPowerSeries_3 D R
  dim : ∀ B ≥ R, ∀ Γ k n (f : _ → Fin n → ℂ), MatrixZModCondition D Γ B → (∀ i, mvPowerSeries_2 D Γ 1 k (f · i)) → StarIdentityConstantCoeffCondition D f → n ≤ F B * (k + 1) ^ existsFderivContDiff D
  subringEqOne : ∀ B ≥ R, ∀ Γ, ∀ k ≤ B, ∀ f, MatrixZModCondition D Γ B → mvPowerSeries_2 D Γ 1 k f → (∀ y, subgroupEquiv_3 D (F B) y → f y = 0) → ∀ y ∈ D.X, f y = 0
  gen : ∀ B ≥ R, ∀ M, subringInProof M B → SubMembershipSubgroupCondition D M (F B)
structure PullAddSubmonoidCondition (B : ℕ) (Γ : Subgroup (memPts D.n)) (k : ℕ) (u : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) : Prop where
  sz : MatrixZModCondition D Γ (F B) ∧ k + r ≤ F B ∧ Val F D B u
  isHomogeneousIdentity : (∀ i, mvPowerSeries_2 D Γ 1 k (u · i)) ∧ TrdegOverCondition D k u
  sep : ∀ x ∈ D.X, ∀ x' ∈ D.X, IdealIndRenameBindData (u x) (u x') → ∃ γ ∈ Γ, x' = arithmeticAction γ x
def SubringSubMembershipCondition_2 (R : ℕ) : Prop := ∀ B ≥ R, ∀ M, subringInProof M B → ∃ Γ ≤ D.subMembership M, ∃ k r u, PullAddSubmonoidCondition (r := r) F D B Γ k u
def BaseBaseInjAckData (M w : ℕ) {r : ℕ} (η : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) : Prop := StarIdentityConstantCoeffCondition D η ∧ PureShimura.mvPolynomialInProof_2.submoduleInProof_3 D M η w
def SrcCompatAevalIffTgtData (P : ∀ (_ _ : ℕ) {r : ℕ}, (MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) → Prop) (R : ℕ) : Prop := ∀ B ≥ R, ∀ M m, subringInProof M B → 0 < m → m ≤ B →
  ∃ (w r : ℕ) (η : _ → Fin r → ℂ), m ∣ w ∧ w + r ≤ F B ∧ P M w η ∧ Val F D B η
def subringInProof_13 (c : MatrixMvPolynomialCondition D.n ℝ) (α : FlipCondition D.n ℚ) : Prop := SubsemiringDepSubringCondition D α ∧ matrixInProof_6 α ∈ W.subgroupInProof_4 D ∧ aevalIff_2 α c = c ∧ ∃ (O : ValuationSubring ℂ) (π : ℂ), π ≠ 0 ∧
  O.valuation π < 1 ∧ LinearMap.range (D.pm c).mulVecLin ≤ ⨆ l, ⨆ _ : O.valuation l = O.valuation π,
    Module.End.eigenspace (GaloisActionOnPoints.idealEqFinrank D α).mulVecLin l
def addSubgroupInProof_12 (R : ℕ) : Prop := ∃ t, ∀ B ≥ R, (∀ Γ, ∀ k ≤ B, ∀ f, MatrixZModCondition D Γ B → mvPowerSeries_2 D Γ 1 k f → (∀ l y, InvariantKernel.KInProof D (F B) t l → aevalIff_2 l y = y →
    W.submoduleAddSubmonoid D (F B) y → f y = 0) → ∀ y ∈ D.X, f y = 0) ∧ ∀ M, subringInProof M B → ∃ w, (∀ r (z : _ → Fin r → ℂ), StarIdentityConstantCoeffCondition D z → Span D D.X (D.subringInProof_4 M w) z →
  W.RankMatrixCondition D M w z (F B)) ∧ ∀ B' ≥ B, ∃ (r : ℕ) (z : _ → Fin r → ℂ) (w' : ℕ) (v : _), StarIdentityConstantCoeffCondition D z ∧ Span D D.X (D.subringInProof_4 M w) z ∧ w' ≤ F B ∧
    FixedLocusForms.rootsInProof D (D.subMembership M) w' v ∧ ∀ l y, InvariantKernel.KInProof D B' t l → aevalIff_2 l y = y → W.submoduleAddSubmonoid D B' y → v y ≠ 0 → expAevalIdentity (F B') (z y)
def SubringValCondition_4 (R : ℕ) : Prop := ∀ B ≥ R, ∀ M, subringInProof M B → ∃ (w r : ℕ) (z : _ → Fin r → ℂ), W.RankMatrixCondition D M w z (F B) ∧ Val F D B z
def TotalDegreeMatrixCondition (K : ℂ → Prop) (j : ℕ) (η : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) (f : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) : Prop := ∃ (t : ℂ) (P : κ → MvPolynomial (Fin r) ℂ),
  t ≠ 0 ∧ ∀ i, (P i).IsHomogeneous j ∧ (∀ m, K ((P i).coeff m)) ∧ ∀ y ∈ D.X, f y i = t * eval (η y) (P i)
def aevalIdentity_18 (a : ℕ) (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) (I : Fin a → κ) : ℂ := ∏ l, θ y (I l)
end
variable (F : ℕ → ℕ)

def SubalgebraAddSubgroupCondition_2 : Prop := ∀ D R, mvPowerSeries_3 D R → IsStarProjectionCondition D → (∃ g m, Nonempty (SymplecticEmbeddingZilberPink.UniformlyEncardCondition D.L D.y₀ g m)) ∨
  ∃ D' ι, mvPowerSeries_3 D' (F R) ∧ IsStarProjectionCondition D' ∧ subalgebraInProof_3 (F R) ι ∧ PrimeMatrixCondition D D' ι (F R) (F R) ∧ addSubgroupInProof_12 F D' (F R)
def SubMembershipSubgroupEquivCondition_2 : Prop := ∀ D R, mvPowerSeries_3 D R → IsStarProjectionCondition D → (∃ g m, Nonempty (SymplecticEmbeddingZilberPink.UniformlyEncardCondition D.L D.y₀ g m)) → SubringSubMembershipCondition_2 F D R
def SubMembershipSubgroupEquivCondition : Prop := ∀ D R, mvPowerSeries_3 D R → IsStarProjectionCondition D → SubgroupSubgroupOfCarrier F D R
def FiniteDimensionalSubringCondition : Prop := ∀ D R y, mvPowerSeries_3 D R → W.submoduleAddSubmonoid D R y → (∃ γ ∈ D.subMembership 3, subgroupEquiv_3 D (F R) (arithmeticAction γ y)) ∧
  ∀ α, D.subsemiringDep D α → subalgebraInProof_3 R α → subalgebraInProof_3 R α⁻¹ → W.submoduleAddSubmonoid D (F R) (aevalIff_2 α y)
def MatrixSubalgebraCondition_2 : Prop := ∀ D R, mvPowerSeries_3 D R → ∃ (m : ℕ) (E : Fin m → Dt) (π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ)
  (ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ), (∀ j, mvPowerSeries_3 (E j) (F R) ∧ IsStarProjectionCondition (E j) ∧ subalgebraInProof_3 (F R) (π j) ∧ subalgebraInProof_3 (F R) (ι j) ∧ D.Hom (E j) (π j) ∧
    π j * ι j = 1 ∧ ∀ i, i ≠ j → π i * ι j = 0) ∧ ∀ y ∈ D.X, ∑ j, aevalIff_2 (ι j * π j) y = y

def EvalMvPolynomialCondition_2 : Prop := ∀ (e Δ : ℕ) (Y κ : Type) [Fintype κ] (X : Set Y) (z : Y → κ → ℂ), let V := fun P => ∀ y ∈ X, eval (z y) P = 0
  (∀ j j' (P P' : MvPolynomial κ ℂ), P.IsHomogeneous j → P'.IsHomogeneous j' → V (P * P') → V P ∨ V P') →
  (∀ j n (P : Fin n → MvPolynomial κ ℂ), (∀ i, (P i).IsHomogeneous j) → LinearIndependent ℂ (fun i (y : X) => eval (z y) (P i)) →
    n ≤ Δ * (j + 1) ^ e) → (∃ L : Matrix (Fin (e + 1)) κ ℂ, W.AlgebraicIndependentIntermediate X fun y => L *ᵥ z y) → ∀ x,
  (∀ j ≤ Δ * (e + 1) ^ e, ∀ P, P.IsHomogeneous j → V P → eval x P = 0) → ∀ j P, P.IsHomogeneous j → V P → eval x P = 0
def ContainsSpecialLinearCardCondition_2 : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop) x, ContainsSpecialLinearImpl R → Fintype.card σ ≤ R → ElimCardValuationSubringCondition R S → S x →
  (∀ᶠ x' in 𝓝[≠] x, ¬ S x') → MvPolynomialMatrixCondition ℂ (A 15 R) x
def CardCondition_2 : Prop := ∀ (n : ℕ) (l : Fin n → ℂ) (f : (Fin n → ℂ) → ℂ) (O : ValuationSubring ℂ) (π a : ℂ), π ≠ 0 → O.valuation π < 1 →
  (∀ i, O.valuation (l i) = O.valuation π) → AnalyticAt ℂ f 0 → (∀ᶠ v in 𝓝 0, f (l * v) = a * f v) →
  (a = 1 → ∀ᶠ v in 𝓝 0, f v = f 0) ∧ (O.valuation a = O.valuation π → ∀ᶠ v in 𝓝 0, f v = fderiv ℂ f 0 v)
def ValCondition_29 : Prop := ∀ (D : Dt) Γ Y k r (a b : _ → Fin r → ℂ), MatrixZModCondition D Γ Y → (∀ i, mvPowerSeries_2 D Γ 1 k (a · i) ∧ mvPowerSeries_2 D Γ 1 k (b · i)) → TrdegOverCondition D k b →
  (∀ y ∈ D.X, ∀ i j, a y i * b y j = a y j * b y i) → ∃ t : ℂ, ∀ y ∈ D.X, a y = t • b y
def SpanAdjoinCondition : Prop := ∀ G (D : Dt) B Γ k r (u : _ → Fin r → ℂ) j f, PullAddSubmonoidCondition G D B Γ k u → mvPowerSeries_2 D Γ 1 (k * j) f → W.Int D.X Set.univ j f u ∧
  ∃ (i : ℕ) (P Q : MvPolynomial _ ℂ), P.IsHomogeneous (i + j) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (u y) Q ≠ 0) ∧
    ∀ y ∈ D.X, f y * eval (u y) Q = eval (u y) P
def SubgroupEquivSubalgebraCondition : Prop := ∀ D R c, mvPowerSeries_3 D R → subgroupEquiv_3 D R c → ∃ α, subalgebraInProof_3 (F R) α ∧ subalgebraInProof_3 (F R) α⁻¹ ∧ subringInProof_13 D c α

def CharPPerfectFieldCondition (P : ∀ D : Dt, ℕ → Prop) : Prop := ∀ D R, SubgroupSubgroupOfCarrier F D R → P D R
def ColIdentityCardCondition : Prop := CharPPerfectFieldCondition F fun D R => addSubgroupInProof_12 F D R → SubringValCondition_4 (casesZero F) D R
def IsAlgClosedCondition_2 : Prop := ∀ D D' ι R, mvPowerSeries_3 D R → mvPowerSeries_3 D' R → IsStarProjectionCondition D → IsStarProjectionCondition D' → subalgebraInProof_3 R ι → PrimeMatrixCondition D D' ι R R → SubringValCondition_4 F D' R → SubringSubMembershipCondition_2 (casesZero F) D R
def UpdateFielCondition : Prop := MatrixSubalgebraCondition_2 F → SubmoduleIsHomogeneousCondition F → (∀ D R, mvPowerSeries_3 D R → IsStarProjectionCondition D → SubgroupSubgroupOfCarrier F D R ∧ SubringSubMembershipCondition_2 F D R) → ∀ D R, mvPowerSeries_3 D R → SubgroupSubgroupOfCarrier (casesZero F) D R ∧ SubringSubMembershipCondition_2 (casesZero F) D R
def MatrixPullCondition : Prop := CharPPerfectFieldCondition F fun D R => SubringSubMembershipCondition_2 F D R → SrcCompatAevalIffTgtData (casesZero F) D (BaseBaseInjAckData D) R
def SubringValCondition_3 : Prop := CharPPerfectFieldCondition F fun D R => ∀ B ≥ R, ∀ M w r (η : _ → Fin r → ℂ) j s (f : _ → Fin s → ℂ), subringInProof M B → w + r + j + s ≤ B → BaseBaseInjAckData D M w η →
  Val F D B η → (∀ i, D.subringInProof_4 M (w * j) (f · i)) → TrdegOverCondition D (w * j) f → Val F D B f → TotalDegreeMatrixCondition D (IsAlgebraicSubringCondition (casesZero F B)) j η f
def SubringMatrixCondition : Prop := CharPPerfectFieldCondition F fun D R => SrcCompatAevalIffTgtData F D (BaseBaseInjAckData D) R → ∀ B ≥ R, ∀ M w r (η : _ → Fin r → ℂ) β, subringInProof M B → w + r ≤ B → BaseBaseInjAckData D M w η →
  Val F D B η → W.BsImpl D β → TotalDegreeMatrixCondition D (IsAlgebraicSubringCondition (casesZero F B)) (w * (existsFderivContDiff D + 1) + 1) η fun y I => W.pderivDivisibility D β (fun x => η x ∘ I) y ^ w
def SubringBaseCondition_3 : Prop := ∀ (D : Dt) M w r (η : _ → Fin r → ℂ) (T : Finset (Fin r)), 0 < M → 3 ∣ M → BaseBaseInjAckData D M w η →
  (∀ i ∈ T, AutomorphicForms.Bd D w (η · i)) → (∀ y ∈ D.X, ∃ i ∈ T, η y i ≠ 0) → D.Base M η (T.image ({·}))
def CasesZeroCondition_5 : Prop := CharPPerfectFieldCondition F fun D R => SrcCompatAevalIffTgtData F D (BaseBaseInjAckData D) R → SrcCompatAevalIffTgtData (casesZero (casesZero F)) D BsImpl R

def IsTranscendenceBasisSubringCondition (P : ∀ (D D' : Dt) (_ : Matrix (Fin D'.n) (Fin D.n) ℚ) (_ : MatrixMvPolynomialCondition D'.n ℝ), ℕ → ℕ → Prop) : Prop :=
  ∀ D D' α z M' R, mvPowerSeries_3 D R → mvPowerSeries_3 D' R → subringInProof M' R → subalgebraInProof_3 R α → MvPolynomialMatrixCondition ℝ R z → submoduleInProof_31 D D' α z → P D D' α z M' R
def CardAlgOfSizeCondition : Prop := IsTranscendenceBasisSubringCondition fun D D' α z M' R => ∃ Γ, MatrixZModCondition D Γ (F R) ∧ ∀ γ ∈ Γ, ∃ γ' ∈ D'.subMembership M', arithmeticAction γ' z = z ∧
  ∀ y ∈ D.X, ∀ x, aevalIff_2 (algebraMapIffMul γ' * α - α * algebraMapIffMul γ) (ad D.L ℝ y *ᵥ x) = 0
def SubringMatrixCondition_13 : Prop := IsTranscendenceBasisSubringCondition fun D D' α z M' R => ∃ Γ q k G, MatrixZModCondition D Γ (F R) ∧ 0 < q ∧ q + k ≤ F R ∧ (∃ y ∈ D.X, G y ≠ 0) ∧ D.OpensDifferentiableAtToMulData G ∧
  ∀ w f, D'.subringInProof_4 M' (q * w) f → mvPowerSeries_2 D Γ 1 (k * w) fun y => G y ^ w * f (matrixInProof_4 α *ᵥ y + z)
def AddSubgroupMatrixCondition_2 : Prop := SubringMatrixCondition_13 F → IsTranscendenceBasisSubringCondition fun D D' α z M' R => ∀ M w w' r r' (θ : _ → Fin r → ℂ) (θ' : _ → Fin r' → ℂ), SubgroupSubgroupOfCarrier F D R → subringInProof M R →
  w + r + w' + r' ≤ R → BsImpl M w θ → BsImpl M' w' θ' → Val F D R θ → Val F D' R θ' → ElimCardValuationSubringCondition (casesZero F R) (MatrixCardCondition D.X θ fun y => θ' (matrixInProof_4 α *ᵥ y + z))

def IsCompactSpanBoundCondition : Prop := ∀ (D : Dt) M k r (θ : _ → Fin r → ℂ), 0 < M → 3 ∣ M → BsImpl M k θ → ∀ y ∈ D.X, ∀ O ∈ 𝓝[D.X] y, ∀ᶠ p in 𝓝 (θ y),
  (∀ j (P : MvPolynomial _ ℂ), P.IsHomogeneous j → (∀ x ∈ D.X, eval (θ x) P = 0) → eval p P = 0) → ∃ x ∈ O, IdealIndRenameBindData (θ x) p
def ProConditionSubmoduleCondition_2 {D : Dt} {κ : Type} (σ : ℂ ≃+* ℂ) (η : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) : Prop :=
  ∀ y ∈ D.X, (∃ x ∈ D.X, IdealIndRenameBindData (σ ∘ η y) (η x)) ∧ ∃ x ∈ D.X, IdealIndRenameBindData (σ ∘ η x) (η y)
def ProConditionSubmoduleCondition_3 : Prop := GaloisActionOnPoints.ProCondition fun {D} K k {_} θ => ∀ (c : numberFieldHeight D) θ' S, GaloisActionOnPoints.submoduleInProof_28 D S → IsPreconnected S → c.y' ∈ S → K.idealInProof_4 c k θ θ' → ProConditionSubmoduleCondition_2 c.σ θ →
  (∀ x ∈ S, (∀ i, GaloisActionOnPoints.AnalyticAtCondition_2 D (θ' · i) x) ∧ (∃ y ∈ D.X, IdealIndRenameBindData (θ' x) (θ y)) ∧ ∃ I : _ → _, AdelicGaloisAction.pderivDivisibility K.toMatrixIsOpenConvexIsConnectedData (fun i y => θ' y (I i)) x ≠ 0) →
  ∀ x ∈ S, ∀ y ∈ D.X, IdealIndRenameBindData (θ' x) (c.σ ∘ θ y) → ∃ d : numberFieldHeight D, d.y = y ∧ GaloisActionOnPoints.RelativeInequalityAt K k θ θ' c.σ x d
def SubringPullCondition_2 : Prop := GaloisActionOnPoints.ProCondition fun {D} K k {_} θ => ∀ (σ : ℂ ≃+* ℂ) e α N a r (η : _ → Fin r → ℂ), D.FiniteDimensionalStarCondition D.y₀ → subringInProof_13 D D.y₀ α → SubmoduleSpanCondition_4 D e → 0 < N →
  3 ∣ N → BsImpl N (k * a) η → σ Complex.I = Complex.I → (∀ i, σ (D.y₀ i) = D.y₀ i ∧ ∀ j, σ (e i j) = e i j) → IdealIndRenameBindData (σ ∘ η D.y₀) (η D.y₀) →
  ProConditionSubmoduleCondition_2 σ η → TotalDegreeMatrixCondition D (fun z => σ z = z) 1 η (aevalIdentity_18 D a θ) →
  TotalDegreeMatrixCondition D (fun z => σ z = z) 1 η (aevalIdentity_18 D a (idealMatrix D α k θ)) → inrIdentitySubmodule σ fun c => K.idealInProof_4 c k θ θ ∧ ∃ t : ℂ, t ≠ 0 ∧ K.idealInProof_4 c (k * a) η (t • η)
structure IsSymmSubCondition (D : Dt) where
  w : ℕ → ℕ
  r : ℕ → ℕ
  η : ∀ M, MatrixMvPolynomialCondition D.n ℝ → Fin (r M) → ℂ
  bs : ∀ M, 0 < M → 3 ∣ M → w 3 ∣ w M ∧ BsImpl M (w M) (η M)
def TwoFamGenSymData {D : Dt} (K : HasDerivAtCondition D) (Y : IsSymmSubCondition D) (N : ℕ) (c : numberFieldHeight D) : Prop := K.idealInProof_4 c (Y.w 3) (Y.η 3) (Y.η 3) ∧ ∀ M, 3 ∣ M → M ∣ N → ∃ t : ℂ, t ≠ 0 ∧
  ∀ γ ∈ D.subMembership 3, ∀ i, K.J c (Y.w M) (AutomorphicForms.idealInProof D γ (Y.w M) (Y.η M · i)) (t • AutomorphicForms.idealInProof D γ (Y.w M) (Y.η M · i))
def subringInProof_5 {D : Dt} (Y : IsSymmSubCondition D) (R : ℕ) : Prop := ∀ B ≥ R, ∀ M, subringInProof M B → Y.w M + Y.r M ≤ F B ∧ Val F D B (Y.η M)
def subgroupRingAut (b : ℕ) (σ : ℂ ≃+* ℂ) : Prop := ∀ z, IsAlgebraicSubringCondition b z → σ z = z
def SubringCondition_30 : Prop := CharPPerfectFieldCondition F fun D R => D.FiniteDimensionalStarCondition D.y₀ → SrcCompatAevalIffTgtData F D BsImpl R → ∀ K Y, subringInProof_5 F Y R → ∀ B ≥ R, ∀ N, subringInProof N B → ∀ σ, subgroupRingAut (casesZero (casesZero F) B) σ → inrIdentitySubmodule σ (TwoFamGenSymData (D := D) K Y N)
def HeightCanonCondition : Prop := CharPPerfectFieldCondition F fun D R => ∀ K Y, (∀ B ≥ R, ∀ N, subringInProof N B → ∀ σ, subgroupRingAut (F B) σ → inrIdentitySubmodule σ (TwoFamGenSymData (D := D) K Y N)) → ∃ C : D.BaseBaseIsAlgebraicYData,
  C.r = Y.r ∧ C.θ ≍ Y.η ∧ ∀ B ≥ R, ∀ M, subringInProof M B → IsAlgebraicSubringCondition (casesZero F B) (C.ζ M) ∧ ∀ T ∈ C.𝒯 M, T.card = 1
def PtsCastCondition : Prop := ∀ (D : Dt) c (h : c ∈ pts D.L) (C : BaseBaseIsAlgebraicYData ⟨D.n, D.L, c, h⟩), c ∈ D.X → ∃ (C' : D.BaseBaseIsAlgebraicYData) (e : C'.r = C.r), C'.ζ = C.ζ ∧ C'.𝒯 ≍ C.𝒯 ∧
  ∀ M, 0 < M → 3 ∣ M → ‖C'.θ M D.y₀‖ = 1 ∧ (∀ y ∈ D.X, IdealIndRenameBindData (C'.θ M y) (C.θ M y ∘ Fin.cast (congrFun e M))) ∧
    ∀ k, BsImpl M k (C.θ M) → BsImpl M k (C'.θ M)
def HImageDisjointAckConditionCondition : Prop := submoduleCompletion F → SubalgebraAddSubgroupCondition_2 F → SubMembershipSubgroupEquivCondition_2 F → SubMembershipSubgroupEquivCondition F → MatrixSubalgebraCondition_2 F → SubmoduleIsHomogeneousCondition F → SubringMatrixCondition_13 F → (∀ G, submoduleCompletion G → F ≤ G → ColIdentityCardCondition G ∧ IsAlgClosedCondition_2 G ∧ UpdateFielCondition G ∧ MatrixPullCondition G ∧ CasesZeroCondition_5 G ∧ AddSubgroupMatrixCondition_2 G ∧
  SubringCondition_30 G ∧ HeightCanonCondition G) → PtsCastCondition → GeneralTypeCardCondition (casesZero^[20] F)
def AlgebraicNumbersIsAlgebraicCondition : Prop := ∀ (D : Dt) R M w r (θ : _ → Fin r → ℂ) β isOfFinOrderInProof_8, mvPowerSeries_3 D R → subringInProof M R → w + r ≤ R → BsImpl M w θ → W.BsImpl D β → IsAlgebraicSubringCondition R isOfFinOrderInProof_8 → ElimCardValuationSubringCondition R (MatrixCardCondition D.X θ θ) →
  TotalDegreeMatrixCondition D (IsAlgebraicSubringCondition R) (w * (existsFderivContDiff D + 1) + 1) θ (fun y I => W.pderivDivisibility D β (fun x => θ x ∘ I) y ^ w) → ∃ (s : ℕ) (ϑ : Fin s → _) (ζ : ℂ) (P : Fin s → MvPolynomial (Fin r) ℂ),
    ModelInProof D.L D.y₀ ϑ M (A 20 R) ζ ∧ isOfFinOrderInProof_8 ∈ IntermediateField.adjoin ℚ {ζ} ∧ (∀ i, matrixInProof_9 (A 1 R) (P i)) ∧
      ∀ y B, IsFrame D.L D.y₀ y B → IdealIndRenameBindData (fun i => eval (θ y) (P i)) (ϑ · B)

end PureShimuraBounds.CanonicalModels
