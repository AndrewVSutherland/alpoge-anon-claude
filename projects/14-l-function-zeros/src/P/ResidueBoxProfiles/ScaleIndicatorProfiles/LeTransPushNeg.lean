module
public import P.ResidueConePoints.ProfileLinks.ConeRevLeRange
public import P.ResidueConePoints.PrimewiseSpans.OnePointEqSpan

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.IndicatorProfiles

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.GaloisConjugateShifts

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W}

inductive BoxAPosCases (G : Set W.M.F) : W.M.F → Prop
  | pt {x : W.M.F} : x ∈ G → BoxAPosCases G x
  | box {x y : W.M.F} : BoxAPosCases G x → BoxAPosCases G y → BoxAPosCases G (x ⊞₂ y)

def ArtinLSeriesCondition_9 {r : ℕ} (I : Set ℝ) (t : FinSignTypeAttributeData r) : Prop := ∀ i j μ, μ ∉ I → t i j μ = 0

def coneRev_4 {r : ℕ} (S : PrimePowerFiltrationSystem D) (n : ℕ) (Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)) (I : Set ℝ) : Set W.M.F :=
  {x | ∃ (t : FinSignTypeAttributeData r) (u : SpecAlgebraicClosureCarrier), MeasurableConditionCondition n t ∧ ArtinLSeriesCondition_9 I t ∧ x = coneRev S n t Z u}

structure PolynomialAPosMeasurableCondition (p n : ℕ) where
  a : ℝ≥0
  lo : ℝ
  polynomialInProof_4 : ℕ
  b : ℕ → ℝ → ℝ≥0
  c : ℕ → ℝ → ℝ≥0
  a_pos : 0 < a
  hLoBound_2 : 2 ≤ lo
  hMulBound_21 : 3 * (a : ℝ) ≤ p * lo
  hPolynomialLeN : polynomialInProof_4 ≤ n
  measurableConditionPolynomial_2 : ZeroFreeHalfPlane.MeasurableCondition polynomialInProof_4 b
  measurableConditionPolynomial : ZeroFreeHalfPlane.MeasurableCondition polynomialInProof_4 c
  hOneBound_5 : ∀ j μ, b j μ ≤ 1
  hLoStrictBound : ∀ j μ, b j μ ≠ 0 → lo < μ ∧ μ ∈ windowRange p
  hLoStrictBound_2 : ∀ j μ, c j μ ≠ 0 → lo < μ ∧ μ ∈ windowRange p
  hAddBound_12 : ∀ j μ, b j μ + c (j + 1) μ ≤ c j μ

def artinLSeries_5 (a : ℝ) : Set ℝ := {μ | 0.76 * a ≤ μ}

def toFunInvFun_3 (a : ℝ) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : ℝ :=
  max 0 (6 * min (a * b j μ) μ - 3 * a * b j μ - 2 * μ)

def indicatorMatrixZMod (r : ℕ) (a : ℝ) (b c : ℕ → ℝ → ℝ≥0) : FinSignTypeAttributeData r := fun i j =>
  (artinLSeries_5 a).indicator fun μ => (3 * a * ((c j μ : ℝ) + r * (b j μ : ℝ) / 2) + toFunInvFun_3 a b j μ * matrixZMod r i).toNNReal

def depInProof_20 (a : ℝ) (B : Set ℝ) (e : ℕ) : Set ℝ := (B \ artinLSeries_5 a) ∩ {μ | |a - e * μ| < μ / 3}

def continuousLinearMapProj_3 (a : ℝ) (e : ℕ) (μ : ℝ) : ℝ := max 0 (μ - 3 * |a - e * μ|)

def depIndicator (r : ℕ) (a : ℝ) (c : ℕ → ℝ → ℝ≥0) (polynomialInProof_4 : ℕ) (B : Set ℝ) (e : ℕ) : FinSignTypeAttributeData r := fun i j =>
  (depInProof_20 a B e).indicator fun μ =>
    if j < polynomialInProof_4 then (3 * a * ((c j μ : ℝ) + r / 2) + continuousLinearMapProj_3 a e μ * matrixZMod r i).toNNReal else 0

def rangeFilter_14 (a lo : ℝ) : Finset ℕ := (Finset.range (⌊3 * a / lo⌋₊ + 1)).filter Odd

def rangeFilterDep (a lo : ℝ) (B : Set ℝ) : Set ℝ := (artinLSeries_5 a ∪ ⋃ e ∈ rangeFilter_14 a lo, depInProof_20 a B e)ᶜ

def indicatorToNNReal_2 (r : ℕ) (a lo : ℝ) (b c : ℕ → ℝ → ℝ≥0) (B : Set ℝ) : FinSignTypeAttributeData r := fun _ j =>
  (rangeFilterDep a lo B).indicator fun μ => (3 * a * ((c j μ : ℝ) + r * (b j μ : ℝ) / 2)).toNNReal

open Classical in
def MeasurableSetPolynomialCondition {n : ℕ} (L : PolynomialAPosMeasurableCondition p n) (B : Set ℝ) : Prop :=
  MeasurableSet B ∧ ∀ j μ, μ ∉ artinLSeries_5 L.a → L.b j μ = if j < L.polynomialInProof_4 ∧ μ ∈ B then 1 else 0

def coneRevIdealInclusion (S : PrimePowerFiltrationSystem D) {n : ℕ} (L : PolynomialAPosMeasurableCondition p n) (r : ℕ) (N : Finset (OnePoint (ZMod p)))
    (ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier) (y : OnePoint (ZMod p) → W.M.F) (Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n))
    (s : SpecAlgebraicClosureCarrier) : W.M.F :=
  fibZMod p N (fun v => coneRev S n (L.a • artinLSeries_2 r L.b L.c) Z (ℓ v) ⊞₂ y v) (s.idealInclusion p)

def leTransPushNeg (p r n : ℕ) : ℝ := (r + 1) * r ^ 2 * n * Real.log p

end ArtinLSeries.IndicatorProfiles
