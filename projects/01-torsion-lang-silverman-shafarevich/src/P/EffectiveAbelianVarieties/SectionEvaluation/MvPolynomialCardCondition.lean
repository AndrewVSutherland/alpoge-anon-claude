import P.EffectiveAbelianVarieties.AlgebraicTorsionValues.AckCondition
import P.EffectiveAbelianVarieties.AbelianVarietyFoundations.Over
import P.EffectiveAbelianVarieties.LangSilvermanBound.AvoidsCenters
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights
open AlgebraicNumberSetting ThetaCharacteristics.K ChartsAndUniformization Module NumberField ExplicitAbelianVarieties ExplicitAbelianVarieties.RelativeFormImpl
open Arithmetic.AbelianHeights (AbelianVariety TopFormModel)
open Arithmetic.AbelianHeights.RelativeForm (UniformlyEncardCondition ArithmeticAbelianHeightsCondition_2 ArithmeticAbelianHeightsCondition_4 PointsCondition algebraMapIdentity IsIntegralCondition_3 HeightBelowInProof)
def mvPolynomialInProof_3 (G : ℕ) : ℕ := 4 * (denseInProof G 4).factorial
def GroundNumberFieldCondition_34 : Prop := ∀ [Algebra Q ℂ] (K L : Ground) [NumberField K] [NumberField L] (A : AbelianVariety K) (W ι : Type) [AddCommGroup W]
  [Fintype ι] (G δ n : ℕ), UniformlyEncardCondition A L W ι G δ n → A.dim ≠ 0 → ∀ (m : TopFormModel K A.functionField A.dim) (H : ℝ), m.Regular →
    Arithmetic.AbelianHeights.Neron.EventuallyDegreeBelowCondition m H → HeightBelowInProof K A m (H + A.dim * (finrank ℚ L * (Real.log |(discr L : ℝ)| / finrank ℚ L -
      Real.log |(discr K : ℝ)| / finrank ℚ K) + (Fintype.card ι * δ + 6 : ℕ) * Real.log n))
def ElimInrDimCondition : Prop := elimInr fun {K _ A _} c => ∃ (s : EmbeddingDimAddSubgroupToOverData c) (z : MatrixRootIntermediateFieldData (8 * A.dim) (mvPolynomialInProof_3 (8 * A.dim)) s.k), z.Ω = s.W ∧
  z.i = s.e.comp (algebraMap s.k Q) ∧ ∀ (γ : DualCondition K) (p : ℕ), p.Prime → ¬ p ∣ mvPolynomialInProof_3 (8 * A.dim) →
    (∀ (n : ℕ) (P : MatrixMvPolynomialMatrixZeroLocus A), ¬ p ∣ n → n • P = 0 → γ • P = P) → (∀ (n : ℕ) (ζ : Q), ¬ p ∣ n → ζ ^ n = 1 → γ.1 ζ = ζ) → ∀ y ∈ s.k, γ.1 y = y
def GroundNumberFieldCondition_17 : Prop := ∀ (K L : Ground) [NumberField K] [NumberField L] (N : ℕ), K ≤ L → 0 < N →
  (∀ (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (γ : Q ≃ₐ[ℚ] Q), (N : 𝓞 K) ∉ w.asIdeal → (∀ x : K, γ x = x) →
    AbelianVariety.IsInertiaAt w γ → ∀ y ∈ L, γ y = y) →
  finrank ℚ L * (Real.log |(discr L : ℝ)| / finrank ℚ L - Real.log |(discr K : ℝ)| / finrank ℚ K) ≤ 2 * finrank ℚ L ^ 2 * Real.log N
def LogFinrankCondition : Prop := AlgebraicNumbersNumberFieldCondition_4 fun G _ L _ z => ∀ f, LinearIndependentCondition z.Ω f → ∃ n : ℕ, n ≠ 0 ∧
  Real.log n ≤ mapDomainEqDegree 1 G * finrank ℚ L ^ 12 * (1 + Height.logHeight z.y) ∧ IsIntegralCondition_3 (valuationIdentity_24 z.Ω) n ∧
    ∃ u₀ l Φ, Arithmetic.AbelianHeights.RelativeForm.EvalMvPolynomialCondition (valuationIdentity_24 z.Ω) f L (denseInProof G 4) n u₀ l Φ
def InlIdentityUnivCondition : Prop := DerivationSubringCondition fun {K _ A _ _} s => letI := s.e.toAlgebra
  ∃ (χ : V (Fin (8 * A.dim)) →ₗ[ℝ] V (Fin A.dim)) (up : A.points (algebraMapIdentity K) → V (Fin (8 * A.dim))), (∀ a, s.j (χ (up a)) = a) ∧
    Function.Surjective χ ∧ ∀ σ, ArithmeticAbelianHeightsCondition_2 σ s.k → (∀ b, ∃ b', ArithmeticAbelianHeightsCondition_4 (valuationIdentity_24 s.W) σ b b') ∧
      (∀ b b' c c', ArithmeticAbelianHeightsCondition_4 (valuationIdentity_24 s.W) σ b b' → ArithmeticAbelianHeightsCondition_4 (valuationIdentity_24 s.W) σ c c' → ArithmeticAbelianHeightsCondition_4 (valuationIdentity_24 s.W) σ (b - c) (b' - c')) ∧
      (∀ b b', ArithmeticAbelianHeightsCondition_4 (valuationIdentity_24 s.W) σ b b' → PointsCondition (A := A) σ (s.j (χ b)) (s.j (χ b'))) ∧
      ∀ a a', PointsCondition σ a a' → ArithmeticAbelianHeightsCondition_4 (valuationIdentity_24 s.W) σ (up a) (up a')
def SubringCharZeroCondition : Prop := DerivationSubringCondition fun {_ _ A _ _} s => letI := s.e.toAlgebra
  ∀ f n, n ≠ 0 → LinearIndependentCondition s.W f → Arithmetic.AbelianHeights.RelativeForm.InrInlCarrier (valuationIdentity_24 s.W) (8 * A.dim) → IsIntegralCondition_3 (valuationIdentity_24 s.W) n →
    (∃ u₀ l Φ, Arithmetic.AbelianHeights.RelativeForm.EvalMvPolynomialCondition (valuationIdentity_24 s.W) f s.k (denseInProof (8 * A.dim) 4) n u₀ l Φ) →
      Nonempty (UniformlyEncardCondition A s.k (V (Fin (8 * A.dim))) (toLexInProof (Fin (8 * A.dim)) 4) (8 * A.dim) (denseInProof (8 * A.dim) 4) n)
def MvPolynomialCardCondition : Prop := GroundNumberFieldCondition_34 → Poly.HeightGap → Poly.OverGround

end CanonicalHeights
