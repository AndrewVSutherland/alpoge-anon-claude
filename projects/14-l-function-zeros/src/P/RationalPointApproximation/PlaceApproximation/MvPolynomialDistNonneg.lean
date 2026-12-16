module

public import P.RationalPointApproximation.PlaceApproximation.DerivationIntermediateFieldConditionDrop

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation.DistTriangleDistCommTheory

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry ArtinLSeries.PlaceApproximation
open scoped NNReal

variable {𝔏 : Type*} [CompleteRankLattice 𝔏] {X : Type*} [MetricSpace X]

theorem matrixBoundConst {p q : L2Filtration 𝔏} (hp : CardFilterCondition p) (hq : CardFilterCondition q) : CardFilterCondition (p ⊞₂ q) := by
  have h1 := RadialMetricAction.matrixBound (L2Filtration.const (1 : ℝ) : L2Filtration 𝔏) p q
  have h2 := RadialMetricAction.matrixBound (L2Filtration.const (-1 : ℝ) : L2Filtration 𝔏) p q
  simp only [L2Filtration.matrixEqMul] at h1 h2
  unfold CardFilterCondition at hp hq ⊢
  exact le_antisymm (by linarith) (by linarith)

theorem spanLeCard (x y : L2Filtration 𝔏) : radius (x ⊞₂ y) ≤ radius x + radius y := by
  have h1 : dist (x ⊞₂ y) x = radius y := by
    rw [dist_comm]
    exact RadialMetricAction.distIdentity_4 x y
  have h2 := dist_triangle (x ⊞₂ y) x 0
  change dist (x ⊞₂ y) 0 ≤ dist x 0 + radius y
  linarith

theorem mvPolynomialLeDist (S : MetricSpaceStepConditionConcaveOn 𝔏 X) {Λ : X} (hΛ : Λ ∈ S.BsImpl) {y y' x : L2Filtration 𝔏} (hy : CardFilterCondition y)
    (hy' : CardFilterCondition y') (hx : CardFilterCondition x) :
    |S.mvPolynomialInProof_4 Λ y (S.R Λ x) - S.mvPolynomialInProof_4 Λ y' (S.R Λ x)| ≤ dist y y' * radius x := by
  have hm := S.hZMembership Λ hΛ x hx
  have h := S.subLeDist_3 _ hm _ (S.hZInclusion hΛ) y y' hy hy'
  rw [S.hDistIdentity_4 Λ hΛ x hx] at h
  have e : S.mvPolynomialInProof_4 Λ y (S.R Λ x) - S.mvPolynomialInProof_4 Λ y' (S.R Λ x) =
      (S.b y (S.R Λ x) - S.b y' (S.R Λ x)) - (S.b y Λ - S.b y' Λ) := by
    unfold MetricSpaceStepConditionConcaveOn.mvPolynomialInProof_4
    ring
  rw [e]
  exact h

theorem mvPolynomialDist_2 (S : MetricSpaceStepConditionConcaveOn 𝔏 X) {Λ : X} (hΛ : Λ ∈ S.BsImpl) {y x x' : L2Filtration 𝔏} (hy : CardFilterCondition y)
    (hx : CardFilterCondition x) (hx' : CardFilterCondition x') :
    |S.mvPolynomialInProof_4 Λ y (S.R Λ x) - S.mvPolynomialInProof_4 Λ y (S.R Λ x')| ≤ radius y * dist x x' := by
  have hm := S.hZMembership Λ hΛ x hx
  have hm' := S.hZMembership Λ hΛ x' hx'
  have h := S.subLeDist_3 _ hm _ hm' y 0 hy L2Filtration.valueEqZero_6
  rw [S.boundedDegreeMvPolynomial_7 _ hm, S.boundedDegreeMvPolynomial_7 _ hm', sub_zero, sub_zero] at h
  have hd := S.hDistBound_6 Λ hΛ x x' hx hx'
  have e : S.mvPolynomialInProof_4 Λ y (S.R Λ x) - S.mvPolynomialInProof_4 Λ y (S.R Λ x') = S.b y (S.R Λ x) - S.b y (S.R Λ x') := by
    unfold MetricSpaceStepConditionConcaveOn.mvPolynomialInProof_4
    ring
  rw [e]
  calc _ ≤ dist y 0 * dist (S.R Λ x) (S.R Λ x') := h
    _ ≤ dist y 0 * dist x x' := mul_le_mul_of_nonneg_left hd dist_nonneg

theorem mvPolynomialDistNonneg (S : MetricSpaceStepConditionConcaveOn 𝔏 X) {IntegralIdentityLogCondition : Set (L2Filtration 𝔏)} {Y : Finset (L2Filtration 𝔏)}
    {P : Finset (L2Filtration 𝔏 × L2Filtration 𝔏)} {e ε κ r r' : ℝ} {Λ : X} (hΛ : Λ ∈ S.BsImpl)
    (hst : S.DerivationIntermediateFieldCondition IntegralIdentityLogCondition Y P e ε Λ) (hL : ComputableMultisetCondition Y P r) (gam_3 : MatrixCondition_29 Y r' κ IntegralIdentityLogCondition) {A : ℝ≥0}
    {ρ θ : ℝ} {u₀ u₁ z₁ w₁ z₂ w₂ : L2Filtration 𝔏} (hYMembership : A • u₀ ∈ Y) (minimalPeriodInProof : CardFilterCondition u₀) (hu₁ : CardFilterCondition u₁)
    (hz₁ : CardFilterCondition z₁) (hw₁ : CardFilterCondition w₁) (hz₂ : z₂ ∈ IntegralIdentityLogCondition) (hw₂ : CardFilterCondition w₂) (hMem_60 : A • w₂ ∈ IntegralIdentityLogCondition)
    (hdu : dist u₁ u₀ ≤ θ) (hDistStrictBound : dist z₁ z₂ ≤ θ) (hDistBound_9 : dist w₁ w₂ ≤ θ) (hnuImpl : radius u₀ ≤ ρ)
    (hnz : radius z₁ ≤ ρ) (hLe_49 : radius w₁ ≤ ρ) (he : e + 2 * κ ≤ 1) (hκ : 0 ≤ κ) :
    |S.mvPolynomialInProof_4 Λ z₁ (S.R Λ (A • (u₁ ⊞₂ w₁))) - S.mvPolynomialInProof_4 Λ z₁ (S.R Λ (A • w₁))| ≤
      2 * (r' + 1) * √(e + 2 * κ) + κ + r' * √(2 * (e + κ)) + A * θ * (6 * ρ + 4 * θ) := by
  have hθ : 0 ≤ θ := dist_nonneg.trans hdu
  have hρ : 0 ≤ ρ := (RadialMetricAction.valueNonneg _).trans hnuImpl
  have hA : (0 : ℝ) ≤ A := A.2
  have hGamIdentity_11 : CardFilterCondition z₂ := (gam_3 z₂ hz₂).1
  have ha₁ : CardFilterCondition (A • (u₁ ⊞₂ w₁)) := MetricSpaceStepConditionConcaveOn.unfoldMulIdentity (matrixBoundConst hu₁ hw₁) A
  have hb₁ : CardFilterCondition (A • (u₀ ⊞₂ w₂)) := MetricSpaceStepConditionConcaveOn.unfoldMulIdentity (matrixBoundConst minimalPeriodInProof hw₂) A
  have hc₁ : CardFilterCondition (A • w₁) := MetricSpaceStepConditionConcaveOn.unfoldMulIdentity hw₁ A
  have hc₂ : CardFilterCondition (A • w₂) := MetricSpaceStepConditionConcaveOn.unfoldMulIdentity hw₂ A
  have hAddEqBy_179 : radius u₁ ≤ ρ + θ := by
    have := dist_triangle u₁ u₀ 0
    change dist u₀ 0 ≤ ρ at hnuImpl
    change dist u₁ 0 ≤ ρ + θ
    linarith
  have hAddEqBy_91 : radius z₂ ≤ ρ + θ := by
    have := dist_triangle z₂ z₁ 0
    rw [dist_comm] at hDistStrictBound
    change dist z₁ 0 ≤ ρ at hnz
    change dist z₂ 0 ≤ ρ + θ
    linarith
  have hAddEqBy_151 : radius (A • (u₁ ⊞₂ w₁)) ≤ A * (2 * ρ + θ) := by
    rw [RadialMetricAction.valuationIdentity_3]
    exact mul_le_mul_of_nonneg_left (by linarith [spanLeCard u₁ w₁]) hA
  have hDistEqBy_15 : dist (A • (u₁ ⊞₂ w₁)) (A • (u₀ ⊞₂ w₂)) ≤ A * (2 * θ) := by
    rw [RadialMetricAction.distIdentity]
    exact mul_le_mul_of_nonneg_left ((RadialMetricAction.distBound _ _ _ _).trans (by linarith)) hA
  have hnc : radius (A • w₁) ≤ A * ρ := by
    rw [RadialMetricAction.valuationIdentity_3]
    exact mul_le_mul_of_nonneg_left hLe_49 hA
  have hdc : dist (A • w₁) (A • w₂) ≤ A * θ := by
    rw [RadialMetricAction.distIdentity]
    exact mul_le_mul_of_nonneg_left hDistBound_9 hA
  have hcoordEach : dist z₁ z₂ * radius (A • (u₁ ⊞₂ w₁)) ≤ θ * (A * (2 * ρ + θ)) :=
    mul_le_mul hDistStrictBound hAddEqBy_151 (RadialMetricAction.valueNonneg _) hθ
  have NumberFieldLamCondition : radius z₂ * dist (A • (u₁ ⊞₂ w₁)) (A • (u₀ ⊞₂ w₂)) ≤ (ρ + θ) * (A * (2 * θ)) :=
    mul_le_mul hAddEqBy_91 hDistEqBy_15 dist_nonneg (by linarith)
  have hscalarImpl : dist z₁ z₂ * radius (A • w₁) ≤ θ * (A * ρ) := mul_le_mul hDistStrictBound hnc (RadialMetricAction.valueNonneg _) hθ
  have FrameCondition_2 : radius z₂ * dist (A • w₁) (A • w₂) ≤ (ρ + θ) * (A * θ) :=
    mul_le_mul hAddEqBy_91 hdc dist_nonneg (by linarith)
  have hsum : θ * (A * (2 * ρ + θ)) + (ρ + θ) * (A * (2 * θ)) + θ * (A * ρ) + (ρ + θ) * (A * θ) =
      A * θ * (6 * ρ + 4 * θ) := by ring
  have E1Impl := mvPolynomialLeDist S hΛ hz₁ hGamIdentity_11 ha₁
  have E2 := mvPolynomialDist_2 S hΛ hGamIdentity_11 ha₁ hb₁
  have E3 := mvPolynomialLeDist S hΛ hz₁ hGamIdentity_11 hc₁
  have SubPairwiseCondition := mvPolynomialDist_2 S hΛ hGamIdentity_11 hc₁ hc₂
  have hdrop := MetricSpaceStepConditionConcaveOn.DerivationIntermediateFieldCondition.drop S hΛ hst hL gam_3 hYMembership minimalPeriodInProof hz₂ hw₂ hMem_60 he hκ
  rw [abs_le] at E1Impl E2 E3 SubPairwiseCondition hdrop ⊢
  constructor <;> linarith [E1Impl.1, E1Impl.2, E2.1, E2.2, E3.1, E3.2, SubPairwiseCondition.1, SubPairwiseCondition.2, hdrop.1, hdrop.2]

end ArtinLSeries.PlaceApproximation.DistTriangleDistCommTheory
