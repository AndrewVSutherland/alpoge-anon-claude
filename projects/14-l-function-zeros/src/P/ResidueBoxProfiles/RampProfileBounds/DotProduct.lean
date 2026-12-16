module

public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.ToNNRealOfApply
public import P.ResidueBoxProfiles.RampProfileBounds.OnePointZMod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.matrixInProof_102

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl

variable (h η β : ℝ) (r : ℕ) (k₀ : ℤ)

def rangeIdentity_4 : ℝ≥0 := Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r)

def matrixInProof_329 (i l : ℕ) : MatrixInProof := fun j k =>
  (((artinLSeriesCutOutInWeight β r - l : ℕ) : ℝ≥0) * matrixInProof_86 h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) j k + countablePolynomial h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ i) j k) /
    (((artinLSeriesCutOutInWeight β r - l : ℕ) : ℝ≥0) + 2 * r)

def dotProductInProof (i l : ℕ) : ℕ → ℝ → ℝ≥0 := (matrixInProof_329 h η β r k₀ i l).of_applyInProof h η

open Classical in
def matrixOfApply_4 : ℕ → ℝ → ℝ≥0 :=
  MatrixInProof.of_applyInProof (fun j k => if j < r ∧ RangeSubmoduleCondition η k₀ k then 1 else 0) h η

def LogCondition_3 (sc : UltrafilterTendstoAtTopRepData) (envInProof US : ℝ) (FixMemMvPolynomialSymplecticGroup Q : ℕ) : Prop :=
  (4 : ℝ) ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * Q ≤ FixMemMvPolynomialSymplecticGroup ∧ envInProof ≤ Real.log FixMemMvPolynomialSymplecticGroup ∧ Real.log FixMemMvPolynomialSymplecticGroup ≤ US ∧
    2 * Real.log FixMemMvPolynomialSymplecticGroup ≤ sc.T ^ (1 / 1000 : ℝ) ∧ 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q

def boxInProof_5 (Φ : Type) (Q : ℕ) :
    BoxShearEstimates.Box (fun _ : SubringOrderExponentTestData Φ β r => Q) ≃ (Φ × Fin (r + 1) → BoxShearEstimates.Box fun _ : Unit × Fin (artinLSeriesCutOutInWeight β r + 1) => Q) where
  toFun X α b := X (α, b.2)
  invFun Y x := Y x.1 ((), x.2)
  left_inv _ := rfl
  right_inv _ := rfl

def artinLSeriesCutOutInWeight_6 (sc : UltrafilterTendstoAtTopRepData) : ℕ := ⌈artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * sc.G ^ 2⌉₊ + 2

def detEqFromCols {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {FixMemMvPolynomialSymplecticGroup : ℕ} [NeZero FixMemMvPolynomialSymplecticGroup] (Q : ℕ) [NeZero Q]
    (J : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup (dotProductInProof h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) (α : Φ × Fin (r + 1)) :
    FamImpl w (BoxShearEstimates.Box fun _ : Unit × Fin (artinLSeriesCutOutInWeight β r + 1) => Q) :=
  FamilyOperations.aevalEqAlgebraMap injectiveInProof_13 (0, 1) (rangeIdentity_4 h β r) (artinLSeriesCutOutInWeight_6 h β r sc) fun v =>
    FamImpl.smul ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹)
      (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Unit × Fin (artinLSeriesCutOutInWeight β r + 1) => Q) (some (onePointZMod_3 v)) (2 * r : ℝ≥0)
        (ShiftedCoefficientFamilies.famZMod (Q := fun _ : Unit × Fin (artinLSeriesCutOutInWeight β r + 1) => FixMemMvPolynomialSymplecticGroup) (2 * r : ℝ≥0) fun b => J (α, b.2)))

open Classical in
def coreInProof_34 (w : ZeroFreeHalfPlane.PairMemDomUpperData) (n i : ℕ) (P : Nat.Primes)
    (E : MixedSampleSpace → Unit × Fin (artinLSeriesCutOutInWeight β r + 1) → ZMod ((P : ℕ) ^ n)) : (w.core P).W'.M.F :=
  (((3 : ℕ) : ℝ≥0) * rangeIdentity_4 h β r)⁻¹ •
    fibZMod (P : ℕ) (Finset.univ.image fun v : Fin 3 => SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (onePointZMod_3 v)))
      (ShiftedCoefficientFamilies.onePointZMod_20 (w := w) P n onePointZMod_3 (fun v => some (onePointZMod_3 v)) (rangeIdentity_4 h β r) (fun _ => (artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹)
        (fun _ => (2 * r : ℝ≥0)) (fun _ b => dotProductInProof h η β r k₀ i (b.2 : ℕ)) E)
      (ShiftedCoefficientFamilies.onePointZMod_21 (P : ℕ) (0, 1))

end ArtinLSeries.CutOutInWeightImpl.matrixInProof_102
