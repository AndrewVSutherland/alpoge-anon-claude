import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.HypersurfaceFiniteness.FramesData

noncomputable section

open MvPolynomial Metric Filter Topology Arithmetic Arithmetic.V.SchemeSetting Arithmetic.Hyperbolic

namespace ProjectiveVarieties

def SpaceContDiffAtCondition_3 : Prop := ∀ (p : ℕ) (w ψ : Space p → ℝ) (y v : Space p) (κ : ℝ), ContDiffAt ℝ 2 ψ y → IsLocalMax (w - ψ) y →
  SmoothHypersurfaces.AnalyticAtExpCondition (fun t => Real.exp (w (y + t • v))) 0 κ → κ ≤ fderivInProof ψ y v

def valuationEqOne_2 {n : ℕ} (l : ℝ) (y : Space n) (q : Space n × ℂ) : ℝ := l * Real.log (1 + detIdentity (q.1 - y))

open Classical in
def SpaceClosedBallCondition_3 : Prop := ∀ (n : ℕ) (Z : UniformlyEncardCondition n), ∃ a : ℕ, ∀ (U : Set (Space n)) (t : Space n → ℂ) (y : Space n) (r : ℝ),
  Z.IsOpenDifferentiableOnCondition U t → closedBall y r ⊆ U → ∃ C : NNReal, ∀ (w : Space n × ℂ → ℝ) (l : ℝ) (g : Space n → ℂ),
    Z.ExpConditionCondition w → 1 ≤ l → ContDiffHasCompactSupportCondition (ball y r) g → ∃ h, Z.DifferentiableOnCondition h ∧ ∀ U' t', Z.IsOpenDifferentiableOnCondition U' t' →
      eNNRealLeMetric U' (fun ξ => Z.completionIdentity a ξ * ‖(if t' ξ = t ξ then g ξ else 0) - h (ξ, t' ξ)‖ ^ 2)
          (fun ξ => w (ξ, t' ξ) + valuationEqOne_2 l y (ξ, t' ξ)) ≤
        C * eNNRealLeMetric (ball y r) (fun ξ => detIdentity fun j => fderivInProof_2 g ξ (tendstoGtAtTop_3 j)) fun ξ => w (ξ, t ξ) + valuationEqOne_2 l y (ξ, t ξ)

def IntegralIdentityLogCondition {n : ℕ} (Z : UniformlyEncardCondition n) (W : Space n × ℂ → ℝ) : Prop := (∀ q ∈ Z.pts, 0 ≤ W q) ∧ (∃ q ∈ Z.pts, 0 < W q) ∧
  (∀ U t, Z.IsOpenDifferentiableOnCondition U t → ContinuousOn (fun ξ => W (ξ, t ξ)) U) ∧ ∀ ε > 0, Z.ExpConditionCondition fun q => Real.log (max (W q) ε)

def SpaceNNRealCondition_3 : Prop := ∀ (n : ℕ) (Z : UniformlyEncardCondition n) (h : ℕ → Space n × ℂ → ℂ), (∀ i, Z.DifferentiableOnCondition (h i)) →
  (∀ U t, Z.IsOpenDifferentiableOnCondition U t → ∀ y ∈ U, ∃ r > 0, ∃ B : NNReal, ∀ i, eNNRealLeMetric (ball y r) (fun ξ => ‖h i (ξ, t ξ)‖ ^ 2) 0 ≤ B) →
    ∃ (f : Space n × ℂ → ℂ) (σ : ℕ → ℕ), StrictMono σ ∧ Z.DifferentiableOnCondition f ∧
      ∀ q ∈ Z.pts, Tendsto (fun i => h (σ i) q) atTop (𝓝 (f q))

def SpaceNNRealCondition_2 : Prop := ∀ (n m : ℕ) (Z : UniformlyEncardCondition n) (W : Space n × ℂ → ℝ), IntegralIdentityLogCondition Z W → ∃ (a l : ℕ) (h : Space n × ℂ → ℂ)
  (B : NNReal), Z.DifferentiableOnCondition h ∧ (∃ q ∈ Z.pts, h q ≠ 0) ∧ ∀ ε > 0, ∀ U t, Z.IsOpenDifferentiableOnCondition U t →
    eNNRealLeMetric U (fun ξ => Z.completionIdentity a ξ * ‖h (ξ, t ξ)‖ ^ 2)
      (fun ξ => m * Real.log (max (W (ξ, t ξ)) ε) + l * Real.log (1 + detIdentity ξ)) ≤ B

def SpacePtsCondition_5 : Prop := ∀ (n c : ℕ) (Z : UniformlyEncardCondition n) (W : Space n × ℂ → ℝ) (π : Space n × ℂ → ℂ) (B : ℝ), IntegralIdentityLogCondition Z W →
  (∀ U t, Z.IsOpenDifferentiableOnCondition U t → ∀ y ∈ U, W (y, t y) = 0 → ∃ C : ℝ, ∀ᶠ ξ in 𝓝 y, W (ξ, t ξ) ≤ C * ‖ξ - y‖) →
  (∀ q ∈ Z.pts, (1 + ‖π q‖ ^ 2) * W q * ‖eval q.1 Z.metricStrictBound‖ ^ c ≤ B * (1 + detIdentity q.1) ^ c) →
    ∃ S, (∃ q ∈ Z.pts, derivationInProof_2 S q ≠ 0) ∧ (∀ q ∈ Z.pts, W q = 0 → derivationInProof_2 S q = 0) ∧
      (Z.DifferentiableOnCondition π → (∀ q ∈ Z.pts, 0 < W q) → ∃ S', ∀ q ∈ Z.pts, derivationInProof_2 S' q = derivationInProof_2 S q * π q)

def SpacePtsCondition_3 : Prop := SubalgebraDerivationCondition_3 fun _ _ _ p _ A τ _ _ y => ∀ g₀ : A, g₀ ≠ 0 → ∃ (Z : UniformlyEncardCondition p)
  (ev : Space p × ℂ → A →ₐ[ℂ] ℂ) (g₁ : A) (B : ℝ) (c : ℕ), g₁ ≠ 0 ∧
    (∀ q ∈ Z.pts, ev q g₀ ≠ 0 ∧ ∀ i, ‖ev q (y i)‖ * ‖eval q.1 Z.metricStrictBound‖ ≤ B * (1 + detIdentity q.1) ^ c) ∧
    (∀ U t, Z.IsOpenDifferentiableOnCondition U t → IsOpenDifferentiableOnCondition τ U fun w => ev (w, t w)) ∧ (∀ φ : A →ₐ[ℂ] ℂ, φ g₁ ≠ 0 → ∃ q ∈ Z.pts, ev q = φ) ∧
    ∀ S, ∃ f g : A, g ≠ 0 ∧ (∀ q ∈ Z.pts, ev q f = ev q g * derivationInProof_2 S q) ∧ (f = 0 → ∀ q ∈ Z.pts, derivationInProof_2 S q = 0)

structure ExplicitBoundsAndL2Inputs : Prop extends SmoothHypersurfaces.ExplicitBoundsImpl where
  birationalInProof_8 : SpaceIsOpenCondition_4
  birationalInProof_20 : EuclideanSpaceUpperSemicontinuous
  birationalInProof_14 : SpaceDifferentiableOnCondition_2
  existsElimMulComm : SpaceRootCondition
  pointwise : AddSubmonoidIsFormCondition_2
  birationalInProof_6 : PtsDetIdentityCondition
  submonoidCondition_2 : SmoothHypersurfaces.SubalgebraIsFractionRingCondition_3

structure ResolveQualitativeNaturalAbcData : Prop where
  resolve : ExplicitBoundsAndL2Inputs → CharZeroIntermediateFieldCondition_19
  projectiveVarieties_6 : ExplicitBoundsAndL2Inputs → SmoothHypersurfaces.CharZeroIsAlgebraicCondition → CharZeroIntermediateFieldCondition_4
  qualitativeNaturalAbc_5 : ExplicitBoundsAndL2Inputs → SpaceContDiffAtCondition_3
  qualitativeNaturalAbc_7 : ExplicitBoundsAndL2Inputs → CompletionCondition → SpaceContDiffAtCondition_3 → MvPolynomialEvalCondition_21
  qualitativeNaturalAbc_3 : ExplicitBoundsAndL2Inputs → SpaceClosedBallCondition_3
  qualitativeNaturalAbc_6 : ExplicitBoundsAndL2Inputs → SpaceNNRealCondition_3
  arithmeticInProof_45 : ExplicitBoundsAndL2Inputs → SpaceClosedBallCondition_3 → SpaceNNRealCondition_3 → SpaceNNRealCondition_2
  qualitativeNaturalAbc_2 : ExplicitBoundsAndL2Inputs → SpaceNNRealCondition_2 → SpacePtsCondition_5
  qualitativeNaturalAbc_4 : ExplicitBoundsAndL2Inputs → SpacePtsCondition_3
  hMap_152 : FieldRangeSubfieldCondition → ProjectiveVarietiesCondition_12 → SpaceContDiffAtCondition_3 → SpacePtsCondition_5 → SpacePtsCondition_3 → ContinuousAtCondition

theorem ringsPatchesResolve (o : CramerGeneratesSolutionsGlobalData) (u : UniformBoundsValuationIffUniformData) (q : RingsPatchesGlobalData) (hvImpl : ArithmeticUnivCondition) (z : ExplicitBoundsAndL2Inputs) (y : ResolveQualitativeNaturalAbcData) : CharZeroValuationSubringCondition_4 ∧ CharZeroIdealCondition_5 :=
  ringsPatches o u q hvImpl (y.resolve z) (y.qualitativeNaturalAbc_7 z (q.null o) (y.qualitativeNaturalAbc_5 z)) (y.hMap_152 (q.hMap_50 o) (q.hMap_92 o)
    (y.qualitativeNaturalAbc_5 z) (y.qualitativeNaturalAbc_2 z (y.arithmeticInProof_45 z (y.qualitativeNaturalAbc_3 z) (y.qualitativeNaturalAbc_6 z))) (y.qualitativeNaturalAbc_4 z))
    (y.projectiveVarieties_6 z o.smoothHypersurfaces)

end ProjectiveVarieties
