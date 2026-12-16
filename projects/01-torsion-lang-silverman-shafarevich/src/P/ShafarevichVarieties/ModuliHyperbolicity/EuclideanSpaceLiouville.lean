import P.ShafarevichVarieties.ModuliHyperbolicity.Frames

noncomputable section

open MvPolynomial Filter Topology Matrix
open scoped InnerProductSpace

namespace SmoothHypersurfaces.Hodge

def inlIdentity {r : ℕ} : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r) where
  toFun T := WithLp.toLp 2 fun q => T q.1 q.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def BijectiveInlIdentityCondition : Prop := ∀ r : ℕ, Function.Bijective (inlIdentity (r := r)) ∧ ∀ Y Z : Matrix (Fin r) (Fin r) ℂ,
  ⟪inlIdentity Y, inlIdentity Z⟫_ℂ = trace (Yᴴ * Z) ∧ ‖inlIdentity (Y * Z)‖ ≤ ‖inlIdentity Y‖ * ‖inlIdentity Z‖ ∧ ‖inlIdentity Yᴴ‖ = ‖inlIdentity Y‖ ∧
    ‖inlIdentity (Y * Z)‖ ^ 2 = ∑ j, detIdentity (Y *ᵥ fun i => Z i j) ∧ (∀ β, detIdentity (Y *ᵥ β) ≤ ‖inlIdentity Y‖ ^ 2 * detIdentity β) ∧
      ∀ a : ℝ, (∀ i j, ‖Y i j‖ ≤ a) → ‖inlIdentity Y‖ ≤ r * a

def NormedAddCommGroupInnerProduct_7 : Prop := ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (p : ℕ) (x : Fin p → V),
  (0 < matrixGram x ↔ LinearIndependent ℂ x) ∧ 0 ≤ matrixGram x ∧ matrixGram x ≤ ∏ a, ‖x a‖ ^ 2 ∧
  (∀ g : Matrix (Fin p) (Fin p) ℂ, matrixGram (fun a => ∑ b, g a b • x b) = ‖g.det‖ ^ 2 * matrixGram x) ∧
  (∀ y : Fin p → V, ‖(Matrix.of fun a b => ⟪y a, x b⟫_ℂ).det‖ ^ 2 ≤ matrixGram x * ∏ a, ‖y a‖ ^ 2) ∧
  (0 < matrixGram x → ∃ y : Fin p → V, Orthonormal ℂ y ∧ Submodule.span ℂ (Set.range y) = Submodule.span ℂ (Set.range x) ∧
    ‖(Matrix.of fun a b => ⟪y a, x b⟫_ℂ).det‖ ^ 2 = matrixGram x)

def MatrixCommuteCondition_2 : Prop := ∀ (r : ℕ) (T N U V : Matrix (Fin r) (Fin r) ℂ) (ε : ℝ), DetIdentityCondition T U V ε → Commute T N → 0 ≤ ε →
  ε ≤ 1 → ‖inlIdentity T‖ ≤ 1 →
    ‖inlIdentity (V * N * Uᴴ)‖ ^ 2 ≤ (1 + 6 * ε + 2 * ‖inlIdentity T‖ ^ 4) * ‖inlIdentity N‖ ^ 2 - ‖inlIdentity (Tᴴ * N - N * Tᴴ)‖ ^ 2

def MatrixIsNilpotentCondition_2 : Prop := ∀ r : ℕ, ∃ c > (0 : ℝ), ∀ (T : Matrix (Fin r) (Fin r) ℂ) (p : ℕ)
  (N : Fin p → Matrix (Fin r) (Fin r) ℂ), IsNilpotent T → Orthonormal ℂ (fun a => inlIdentity (N a)) →
  inlIdentity T ∈ Submodule.span ℂ (Set.range fun a => inlIdentity (N a)) → c * ‖inlIdentity T‖ ^ 2 ≤ ∑ a, ‖inlIdentity (Tᴴ * N a - N a * Tᴴ)‖ ^ 2

def MatrixCommuteCondition : Prop := ∀ (r p : ℕ) (T U V : Matrix (Fin r) (Fin r) ℂ) (N x : Fin p → Matrix (Fin r) (Fin r) ℂ) (ε : ℝ),
  DetIdentityCondition T U V ε → (∀ a, Commute T (N a) ∧ ‖inlIdentity (N a)‖ = 1) → 0 ≤ ε → ε ≤ 1 → ‖inlIdentity T‖ ≤ 1 →
    ‖(Matrix.of fun a b => ⟪inlIdentity (N a), inlIdentity (Vᴴ * x b * U)⟫_ℂ).det‖ ^ 2 *
      Real.exp (∑ a, ‖inlIdentity (Tᴴ * N a - N a * Tᴴ)‖ ^ 2 - p * (6 * ε + 2 * ‖inlIdentity T‖ ^ 4)) ≤ matrixGram fun b => inlIdentity (x b)

def MatrixAnalyticAtCondition : Prop := ∀ (p : ℕ) (m : ℂ → Matrix (Fin p) (Fin p) ℂ) (Ψ : ℂ → ℝ) (t₀ : ℂ) (κ C : ℝ),
  (∀ a b, AnalyticAt ℂ (fun t => m t a b) t₀) → 0 < Ψ t₀ → ‖(m t₀).det‖ ^ 2 = Ψ t₀ →
  (∀ᶠ t in 𝓝 t₀, ∃ m' : Matrix (Fin p) (Fin p) ℂ, (∀ a b, ‖m' a b - m t a b‖ ≤ C * ‖t - t₀‖ ^ 3) ∧
    ‖m'.det‖ ^ 2 * Real.exp (κ * ‖t - t₀‖ ^ 2 - C * ‖t - t₀‖ ^ 3) ≤ Ψ t) → AnalyticAtExpCondition Ψ t₀ κ

def AddSubmonoidMatrixCondition_2 : Prop := ∀ (n d r : ℕ) (θ : addSubmonoidInProof n → addSubmonoidInProof n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ), AddSubmonoidMatrixCommCommuteData d r θ →
  ∀ (p : ℕ) (Φ : ℂ → addSubmonoidInProof n) (ξ : Fin p → ℂ → addSubmonoidInProof n) (η : addSubmonoidInProof n) (t₀ : ℂ) (N : Fin p → Matrix (Fin r) (Fin r) ℂ) (κ : ℝ),
    ValuationSubringAbsoluteValueData d Φ t₀ → IsSmoothForm (Φ t₀) → (∀ a, ValuationSubringAbsoluteValueData d (ξ a) t₀) → HasDerivAtCoeffCondition Φ η t₀ →
    0 < matrixGram (fun a => inlIdentity (θ (Φ t₀) (ξ a t₀))) → (∀ a, ‖inlIdentity (N a)‖ = 1 ∧ N a ∈ LinearMap.range (θ (Φ t₀))) →
    ‖(Matrix.of fun a b => ⟪inlIdentity (N a), inlIdentity (θ (Φ t₀) (ξ b t₀))⟫_ℂ).det‖ ^ 2 = matrixGram (fun a => inlIdentity (θ (Φ t₀) (ξ a t₀))) →
    κ ≤ ∑ a, ‖inlIdentity ((θ (Φ t₀) η)ᴴ * N a - N a * (θ (Φ t₀) η)ᴴ)‖ ^ 2 →
      AnalyticAtExpCondition (fun t => matrixGram fun a => inlIdentity (θ (Φ t) (ξ a t))) t₀ κ

def AddSubmonoidMatrixCondition : Prop := ∀ (n d r : ℕ) (θ : addSubmonoidInProof n → addSubmonoidInProof n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ), AddSubmonoidMatrixCommCommuteData d r θ →
  ∀ (T : Type) (l : Filter T) (Φ ξ finiteIndexInProof : T → addSubmonoidInProof n) (F η η' : addSubmonoidInProof n), IsSmoothForm F → IsHomogeneousTendstoCondition d l Φ F →
    IsHomogeneousTendstoCondition d l ξ η → IsHomogeneousTendstoCondition d l finiteIndexInProof η' →
      Tendsto (fun t => ⟪inlIdentity (θ (Φ t) (ξ t)), inlIdentity (θ (Φ t) (finiteIndexInProof t))⟫_ℂ) l (𝓝 ⟪inlIdentity (θ F η), inlIdentity (θ F η')⟫_ℂ)

def AddSubmonoidMatrixCondition_4 : Prop := ∀ (n d r : ℕ) (θ : addSubmonoidInProof n → addSubmonoidInProof n →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ), AddSubmonoidMatrixCommCommuteData d r θ →
  ∃ c, PosContContinuousOnAnalyticOnNhdData d r c fun F => inlIdentity ∘ₗ θ F

def IsLocalMaxCondition : Prop := (∀ (Ψ W : ℂ → ℝ) (t : ℂ) (κ κ' : ℝ), AnalyticAtExpCondition Ψ t κ → AnalyticAtExpCondition W t κ' →
    AnalyticAtExpCondition (fun s => Ψ s * W s) t (κ + κ')) ∧
  (∀ (Ψ : ℂ → ℝ) (t : ℂ) (κ : ℝ), AnalyticAtExpCondition Ψ t κ → IsLocalMax Ψ t → κ ≤ 0) ∧
  ∀ (t₀ t : ℂ) (R : ℝ), ‖t - t₀‖ < R →
    AnalyticAtExpCondition (fun s => (R ^ 2 - ‖s - t₀‖ ^ 2) ^ 2) t (-(2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2))

def ContinuousOnMetricCondition : Prop := ∀ (Ψ : ℂ → ℝ) (t₀ : ℂ) (R c : ℝ), 0 < c → ContinuousOn Ψ (Metric.ball t₀ R) →
  (∀ t ∈ Metric.ball t₀ R, 0 < Ψ t → AnalyticAtExpCondition Ψ t (c * Ψ t)) →
    ∀ t ∈ Metric.ball t₀ R, c * Ψ t ≤ 2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2

def Liouville : Prop := ∀ (Ψ : ℂ → ℝ) (B : ℝ), Continuous Ψ → (∀ t, 0 ≤ Ψ t ∧ Ψ t ≤ B) →
  (∀ t, 0 < Ψ t → AnalyticAtExpCondition Ψ t 0) → ∀ s t, Ψ s = Ψ t

variable {n : ℕ}

def AddSubmonoidDifferentiableOn (d r : ℕ) (c : ℝ) (θ : addSubmonoidInProof n → addSubmonoidInProof n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)) : Prop :=
  ∀ (Φ : ℂ → addSubmonoidInProof n) (η : addSubmonoidInProof n) (t₀ t : ℂ) (R : ℝ),
    (∀ α, DifferentiableOn ℂ (fun s => (Φ s).coeff α) (Metric.ball t₀ R)) → (∀ s ∈ Metric.ball t₀ R, IsFormImpl d (Φ s)) →
    t ∈ Metric.ball t₀ R → HasDerivAtCoeffCondition Φ η t → c * ‖θ (Φ t) η‖ ^ 2 ≤ 2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2

def AddSubmonoidEuclideanSpaceCondition_2 : Prop := ∀ (n d r : ℕ) (c : ℝ) (θ : addSubmonoidInProof n → addSubmonoidInProof n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)),
  PosContContinuousOnAnalyticOnNhdData d r c θ → AddSubmonoidDifferentiableOn d r c θ

def AddSubmonoidEuclideanSpaceCondition_3 : Prop := ∀ (n d r : ℕ) (c : ℝ) (θ : addSubmonoidInProof n → addSubmonoidInProof n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)), 1 ≤ d →
  PosContContinuousOnAnalyticOnNhdData d r c θ → AddSubmonoidDifferentiableOn d r c θ → ∀ (g : ℂ → Matrix (Fin n) (Fin n) ℂ) (F ξ : addSubmonoidInProof n),
    (∀ i j, Differentiable ℂ fun t => g t i j) → (∀ t, IsUnit (g t)) → IsFormImpl d F → ξ.IsHomogeneous d →
      ‖θ (subst (g 1) F) (subst (g 1) ξ)‖ = ‖θ (subst (g 0) F) (subst (g 0) ξ)‖

def AddSubmonoidEuclideanSpaceCondition : Prop := ∀ (n d r : ℕ) (c : ℝ) (θ : addSubmonoidInProof n → addSubmonoidInProof n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)), 1 ≤ d →
  PosContContinuousOnAnalyticOnNhdData d r c θ → AddSubmonoidDifferentiableOn d r c θ → ∀ (F ξ finiteIndexInProof : addSubmonoidInProof n) (g : GL (Fin n) ℂ), IsFormImpl d F → ξ.IsHomogeneous d →
    finiteIndexInProof.IsHomogeneous d → ⟪θ (subst g.val F) (subst g.val ξ), θ (subst g.val F) (subst g.val finiteIndexInProof)⟫_ℂ = ⟪θ F ξ, θ F finiteIndexInProof⟫_ℂ

def IsCompactDomainCondition : Prop := ∀ (n d : ℕ) (Φ : ℕ → addSubmonoidInProof n) (g : ℕ → GL (Fin n) ℂ) (F G : addSubmonoidInProof n), 3 ≤ d → IsSmoothForm F →
  IsSmoothForm G → IsHomogeneousTendstoCondition d atTop Φ F → IsHomogeneousTendstoCondition d atTop (fun k => subst (g k).val (Φ k)) G →
    ∃ g₀ : GL (Fin n) ℂ, G = subst g₀.val F

def Lift : Prop := ∀ (n d r : ℕ) (c : ℝ) (θ : addSubmonoidInProof n → addSubmonoidInProof n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)) (F : addSubmonoidInProof n), 1 ≤ d →
  PosContContinuousOnAnalyticOnNhdData d r c θ → IsFormImpl d F → ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ G ξ : addSubmonoidInProof n, G.IsHomogeneous d → size (G - F) < δ →
    ξ.IsHomogeneous d → ∃ Y : Matrix (Fin n) (Fin n) ℂ, size (ξ + ∑ i, ∑ j, Y i j • (X j * pderiv i G)) ≤ C * ‖θ G ξ‖

def AddSubmonoidIsFormCondition_6 : Prop := ∀ (n d : ℕ) (F : addSubmonoidInProof n), 3 ≤ d → IsFormImpl d F → ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
  ∀ (Φ : ℂ → addSubmonoidInProof n) (a : ℂ) (ρ : ℝ) (g : GL (Fin n) ℂ), DifferentiableOnBallCondition d Φ → ‖a‖ < 1 → size (subst g.val (Φ 0) - F) ≤ ρ →
    ρ + C * Real.log ((1 + ‖a‖) / (1 - ‖a‖)) < δ →
      ∃ g' : GL (Fin n) ℂ, size (subst g'.val (Φ a) - F) ≤ ρ + C * Real.log ((1 + ‖a‖) / (1 - ‖a‖))

structure TruncCarrier : Prop where
  subfieldInProof_4 : CommuteMvPolynomialCondition
  hcoordEach : NormedAddCommGroupInnerProduct_21
  NumberFieldLamCondition : NormedAddCommGroupInnerProduct_25
  hscalarImpl : NormedAddCommGroupInnerProduct_16
  FrameCondition_2 : NormedAddCommGroupInnerProduct_23
  CardMvPolynomialCondition_2 : NormedAddCommGroupInnerProduct_19
  ClosedConditionSubmoduleCondition : NormedAddCommGroupInnerProduct
  euclideanSpace : NormedAddCommGroupInnerProduct_22
  hMap_11 : CommuteMvPolynomialCondition → NormedAddCommGroupInnerProduct_21 → NormedAddCommGroupInnerProduct_25 → NormedAddCommGroupInnerProduct_16 → NormedAddCommGroupInnerProduct_23 → NormedAddCommGroupInnerProduct_19 → NormedAddCommGroupInnerProduct → NormedAddCommGroupInnerProduct_22 → NormedAddCommGroupInnerProduct_3
  submonoidInProof : NormedAddCommGroupInnerProduct_20
  G2 : NormedAddCommGroupInnerProduct_9
  colIdentityMemValuationSubring : NormedAddCommGroupInnerProduct_4
  BinaryPolynomialImpl : NormedAddCommGroupInnerProduct_4 → NormedAddCommGroupInnerProduct_15
  subIff : NormedAddCommGroupInnerProduct_4 → NormedAddCommGroupInnerProduct_13
  ModelSpecCondition : NormedAddCommGroupInnerProduct_4 → NormedAddCommGroupInnerProduct_18
  A0Impl : AddSubmonoidCoeffCondition
  A1 : AddSubmonoidCoeffCondition → AddSubmonoidIsHomogeneousCondition_3
  A2 : ProjectiveVarietiesCondition_6
  BallEncardCondition : AddSubmonoidCoeffCondition → ProjectiveVarietiesCondition_6 → AddSubmonoidIsFormCondition_3
  BallSigCondition : AddSubmonoidCoeffCondition → ProjectiveVarietiesCondition_6 → AddSubmonoidIsFormCondition_5
  BallDifferentiableOnCondition : MatrixMvPolynomialCondition_7
  CardBallCondition : AddSubmonoidCoeffCondition → MatrixMvPolynomialCondition_7 → MatrixAddSubmonoidCondition
  LieVanishingIdealCondition : AddSubmonoidIsFormCondition_3 → AddSubmonoidIsFormCondition_2
  K1 : ModelCondition
  K2 : ModelCondition → AddSubmonoidPderivCondition_2
  subgroupInProof_7 : ModelCondition → AddSubmonoidPderivCondition_2 → AddSubmonoidCondition
  IntermediateFieldSubgroupEquiv : ModelCondition → AddSubmonoidPderivCondition
  E1Impl : valuationInProof
  E2 : ModelCondition → MonomialFactorialCondition
  E3 : ModelCondition → AddSubmonoidTendstoCondition
  SubPairwiseCondition : ModelCondition → valuationInProof → MonomialFactorialCondition → AddSubmonoidTendstoCondition → AddSubmonoidEvalCondition
  FullCondition : ModelCondition → AddSubmonoidPderivCondition_2 → AddSubmonoidCondition → AddSubmonoidIsFormCondition_2 → AddSubmonoidEvalCondition → AddSubmonoidIsFormCondition_4
  E6 : ModelCondition → AddSubmonoidCoeffCondition → UniformImpl
  E7 : ModelCondition → AddSubmonoidCondition → NormedAddCommGroupInnerProduct_20 → NormedAddCommGroupInnerProduct_9 → AddSubmonoidIsHomogeneousCondition_5
  submoduleMatrix : ModelCondition → CommuteMvPolynomialCondition → AddSubmonoidCoeffCondition → AddSubmonoidEndCondition
  N2 : ModelCondition → CommuteMvPolynomialCondition → AddSubmonoidEndCondition → ClosedImpl
  T1 : AddSubmonoidPderivCondition → ProjectiveVarietiesCondition_6 → ClosedImpl → AddSubmonoidIsFormCondition
  T2Impl : NormedAddCommGroupInnerProduct_15 → NormedAddCommGroupInnerProduct_13 → NormedAddCommGroupInnerProduct_18 → FramesImpl
  SpanBoundArithmeticActionCondition : NormedAddCommGroupInnerProduct_3 → AddSubmonoidCondition → AddSubmonoidPderivCondition → AddSubmonoidIsFormCondition_4 → UniformImpl → AddSubmonoidIsHomogeneousCondition_5 → AddSubmonoidIsFormCondition → FramesImpl → AddSubmonoidCoeffCondition →
    AddSubmonoidIsFormCondition_3 → AddSubmonoidIsFormCondition_5 → AddSubmonoidMatrixCondition_3
  M0 : BijectiveInlIdentityCondition
  M1Impl : NormedAddCommGroupInnerProduct_7
  M2 : BijectiveInlIdentityCondition → MatrixCommuteCondition_2
  M3Impl : BijectiveInlIdentityCondition → MatrixIsNilpotentCondition_2
  NumberFieldValuationCondition : BijectiveInlIdentityCondition → NormedAddCommGroupInnerProduct_7 → MatrixCommuteCondition_2 → MatrixCommuteCondition
  NumberFieldValuationCondition_2 : MatrixAnalyticAtCondition
  NumberFieldLogHeightCondition_2 : BijectiveInlIdentityCondition → AddSubmonoidCoeffCondition → AddSubmonoidIsHomogeneousCondition_3 → MatrixCommuteCondition → MatrixAnalyticAtCondition → AddSubmonoidMatrixCondition_2
  MatrixSpanBoundCondition : BijectiveInlIdentityCondition → AddSubmonoidCoeffCondition → AddSubmonoidIsHomogeneousCondition_3 → AddSubmonoidMatrixCondition
  MvPolynomialCondition_2 : BijectiveInlIdentityCondition → AddSubmonoidCoeffCondition → NormedAddCommGroupInnerProduct_7 → MatrixIsNilpotentCondition_2 → AddSubmonoidMatrixCondition_2 → AddSubmonoidMatrixCondition → AddSubmonoidMatrixCondition_4
  S0 : IsLocalMaxCondition
  S1 : IsLocalMaxCondition → ContinuousOnMetricCondition
  S2Impl : IsLocalMaxCondition → Liouville
  NumberFieldIndepConditionCondition : AddSubmonoidCoeffCondition → ContinuousOnMetricCondition → AddSubmonoidEuclideanSpaceCondition_2
  mvPolynomialInProof_18 : AddSubmonoidCoeffCondition → AddSubmonoidIsFormCondition_3 → MatrixMvPolynomialCondition_7 → MatrixAddSubmonoidCondition → Liouville → AddSubmonoidEuclideanSpaceCondition_3
  NumberFieldFinrankCondition_7 : MatrixMvPolynomialCondition_7 → AddSubmonoidEuclideanSpaceCondition_3 → AddSubmonoidEuclideanSpaceCondition
  CharZeroSubmoduleCondition : AddSubmonoidCoeffCondition → AddSubmonoidIsFormCondition_3 → MatrixMvPolynomialCondition_7 → MatrixAddSubmonoidCondition → IsCompactDomainCondition
  SubmoduleCondition_9 : AddSubmonoidCoeffCondition → AddSubmonoidIsFormCondition_3 → Lift
  LieToRCondition : AddSubmonoidCoeffCondition → AddSubmonoidIsFormCondition_3 → MatrixMvPolynomialCondition_7 → MatrixAddSubmonoidCondition → IsCompactDomainCondition → Lift → ProjectiveVarietiesCondition_4 → AddSubmonoidIsFormCondition_6
  hyperbolicInProof_2 : AddSubmonoidCoeffCondition → MatrixMvPolynomialCondition_7 → IsCompactDomainCondition → AddSubmonoidIsFormCondition_6 → HyperbolicImpl

theorem TruncCarrier.mvPolynomialIsHomogeneous_2 (R : TruncCarrier) : ProjectiveVarietiesCondition_4 := by
  intro n d hd
  have hO := R.BallEncardCondition R.A0Impl R.A2
  have hB := R.K2 R.K1
  have hK := R.subgroupInProof_7 R.K1 hB
  have hS := R.IntermediateFieldSubgroupEquiv R.K1
  have hL := R.A1 R.A0Impl
  obtain ⟨r, θ, hθ⟩ := R.SpanBoundArithmeticActionCondition (R.hMap_11 R.subfieldInProof_4 R.hcoordEach R.NumberFieldLamCondition R.hscalarImpl R.FrameCondition_2 R.CardMvPolynomialCondition_2 R.ClosedConditionSubmoduleCondition R.euclideanSpace) hK hS
    (R.FullCondition R.K1 hB hK (R.LieVanishingIdealCondition hO) (R.SubPairwiseCondition R.K1 R.E1Impl (R.E2 R.K1) (R.E3 R.K1))) (R.E6 R.K1 R.A0Impl) (R.E7 R.K1 hK R.submonoidInProof R.G2)
    (R.T1 hS R.A2 (R.N2 R.K1 R.subfieldInProof_4 (R.submoduleMatrix R.K1 R.subfieldInProof_4 R.A0Impl))) (R.T2Impl (R.BinaryPolynomialImpl R.colIdentityMemValuationSubring) (R.subIff R.colIdentityMemValuationSubring) (R.ModelSpecCondition R.colIdentityMemValuationSubring)) R.A0Impl hO
    (R.BallSigCondition R.A0Impl R.A2) n d hd
  obtain ⟨c, hc⟩ := R.MvPolynomialCondition_2 R.M0 R.A0Impl R.M1Impl (R.M3Impl R.M0) (R.NumberFieldLogHeightCondition_2 R.M0 R.A0Impl hL (R.NumberFieldValuationCondition R.M0 R.M1Impl (R.M2 R.M0)) R.NumberFieldValuationCondition_2)
    (R.MatrixSpanBoundCondition R.M0 R.A0Impl hL) n d r θ hθ
  have h4 := R.NumberFieldIndepConditionCondition R.A0Impl (R.S1 R.S0) n d r c _ hc
  exact ⟨r, c, _, hc, h4, R.NumberFieldFinrankCondition_7 R.BallDifferentiableOnCondition (R.mvPolynomialInProof_18 R.A0Impl hO R.BallDifferentiableOnCondition (R.CardBallCondition R.A0Impl R.BallDifferentiableOnCondition) (R.S2Impl R.S0)) n d r c _ (by omega) hc h4⟩

theorem TruncCarrier.smoothHypersurfacesHyperbolic (R : TruncCarrier) : HyperbolicImpl :=
  have hO := R.BallEncardCondition R.A0Impl R.A2
  have hF := R.CardBallCondition R.A0Impl R.BallDifferentiableOnCondition
  have hP := R.CharZeroSubmoduleCondition R.A0Impl hO R.BallDifferentiableOnCondition hF
  R.hyperbolicInProof_2 R.A0Impl R.BallDifferentiableOnCondition hP (R.LieToRCondition R.A0Impl hO R.BallDifferentiableOnCondition hF hP (R.SubmoduleCondition_9 R.A0Impl hO) R.mvPolynomialIsHomogeneous_2)

end SmoothHypersurfaces.Hodge
