module

public import P.WittLinearExtension.TeichmullerWords.EvalEqZero
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.IsSaturatedImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W}

structure OfSupportFiniteCoeCondition (p n : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) : Prop where
  measurable : Measurable f
  le : ∀ μ, f μ ≤ n
  hValueEqZero_3 : ∀ μ, μ ∉ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) → f μ = 0
  hIccInclusion : Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) ⊆ windowRange p

def adjoinEqTop (f : ℝ → ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ => if j < f μ then 1 else 0

def artinLSeriesIsSaturated {m : ℕ} (c : Fin (m + 1) → ℕ) (f : ℝ → ℕ) : FinSignTypeAttributeData m := fun i => c i • adjoinEqTop f

def onePointZMod_3 (p : ℕ) : Finset (OnePoint (ZMod p)) := by
  classical
  exact {SpecAlgebraicClosureCarrier.idealInclusion p (some (-1)), SpecAlgebraicClosureCarrier.idealInclusion p (some (-2)), SpecAlgebraicClosureCarrier.idealInclusion p none}

def onePointZMod_8 (S : PrimePowerFiltrationSystem D) (n : ℕ) {q : ℕ} (t₁ t₂ t₃ : FinSignTypeAttributeData q) (Z : MixedSampleSpace → Fin (q + 1) → ZMod (p ^ n)) :
    OnePoint (ZMod p) → W.M.F := by
  classical
  exact fun v => if v = SpecAlgebraicClosureCarrier.idealInclusion p none then coneRev S n t₃ Z none
    else if v = SpecAlgebraicClosureCarrier.idealInclusion p (some (-2)) then coneRev S n t₂ Z (some (-2)) else coneRev S n t₁ Z (some (-1))

def existsDetNatAbs (S : PrimePowerFiltrationSystem D) (n : ℕ) (ϖ : ℝ≥0) (m k : ℕ) (f : ℝ → ℕ) (Z : MixedSampleSpace → Fin (m + 1) → ZMod (p ^ n)) : W.M.F :=
  ϖ⁻¹ • fibZMod p (onePointZMod_3 p)
    (onePointZMod_8 S n (ϖ • artinLSeriesIsSaturated (fun i => 3 * (m - i)) f) (ϖ • artinLSeriesIsSaturated (fun i => 3 * (m - i)) f)
      (ϖ • artinLSeriesIsSaturated (fun i => 4 * (m - i + k)) f) Z) (SpecAlgebraicClosureCarrier.idealInclusion p (some 0))

def polynomialInProof_3 (r m k : ℕ) (f : ℝ → ℕ) : FinSignTypeAttributeData m :=
  fun i j μ => if (i : ℕ) + j < f μ then ((5 * r - k + (m - i - j) : ℕ) : ℝ≥0) else 0

def matrixInProof_55 (r : ℕ) (f : ℝ → ℕ) : FinSignTypeAttributeData r :=
  fun i j μ => if j < f μ then ((5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - f μ) : ℕ) : ℝ≥0) else 0

def centerInvariantNeNoneIffExists (r k : ℕ) {m : ℕ} (a : FinSignTypeAttributeData m) : FinSignTypeAttributeData r :=
  fun i j μ => if h : k ≤ (i : ℕ) ∧ (i : ℕ) - k ≤ m then a ⟨(i : ℕ) - k, by omega⟩ j μ else 0

def rangeSup_3 (r k : ℕ) (f : ℝ → ℕ) : FinSignTypeAttributeData r :=
  fun i j μ => (Finset.range (k + 1)).sup fun k' => centerInvariantNeNoneIffExists r k' (polynomialInProof_3 r (r - k') k' f) i j μ

def intermediateFieldGt (r k m : ℕ) {R : Type*} [CommRing R] (Z : Fin (r + 1) → R) : Fin (m + 1) → R :=
  fun l => if h : (l : ℕ) + k ≤ r then ((((l : ℕ) + k).choose k : ℕ) : R) * Z ⟨(l : ℕ) + k, by omega⟩ else 0

end ArtinLSeries.IsSaturatedImpl
