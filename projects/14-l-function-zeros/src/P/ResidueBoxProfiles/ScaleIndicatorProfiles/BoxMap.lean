module
public import P.ResidueBoxFamilies.RationalPointProperty.NeZeroMatrixToNNRealData
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EntryLoc
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones

open Classical

section NumberFieldLogHeightCondition

def artinLSeriesCutOutInWeight (β : ℝ) (r : ℕ) : ℕ := ⌈60 * (r : ℝ) / β⌉₊

def artinLSeriesCutOutInWeight_2 (β : ℝ) (r : ℕ) : ℕ := artinLSeriesCutOutInWeight β r + 2 * r

def cexpInProof_2 (β : ℝ) (r : ℕ) : ℝ := (2 - β / 2) * artinLSeriesCutOutInWeight β r / (3 * artinLSeriesCutOutInWeight_2 β r)

def artinLSeriesCutOutInWeight_3 (h : ℝ) : ℝ := 7 / 5 * h

def measureUnitAddTorus (h η : ℝ) (k : ℤ) : ℝ := h * Real.exp ((k + 1) * η)

def ExpCondition_10 (h η β : ℝ) (k : ℤ) : Prop :=
  artinLSeriesCutOutInWeight_3 h * (1 - β) ≤ h * Real.exp (k * η) ∧ measureUnitAddTorus h η k ≤ artinLSeriesCutOutInWeight_3 h * (1 + β)

def logInProof_13 (η : ℝ) : ℤ := ⌈Real.log 2 / η⌉

def RangeSubmoduleCondition (η : ℝ) (k₀ k : ℤ) : Prop := k₀ ≤ k ∧ k < logInProof_13 η

def expLog_3 (h η : ℝ) (k₀ : ℤ) : Set ℝ :=
  {μ | h * Real.exp (k₀ * η) < μ ∧ μ ≤ h * Real.exp (logInProof_13 η * η)}

end NumberFieldLogHeightCondition

section SignTypeValCondition

variable (h η β : ℝ) (r : ℕ)

def maxMin_4 (b c : ℝ) (l : ℕ) (μ : ℝ) : ℝ :=
  (3 * artinLSeriesCutOutInWeight_3 h * (c + artinLSeriesCutOutInWeight β r * b / 2) +
      max 0 (6 * min (artinLSeriesCutOutInWeight_3 h * b) μ - 3 * artinLSeriesCutOutInWeight_3 h * b - 2 * μ) * ((artinLSeriesCutOutInWeight β r : ℝ) / 2 - l)) /
    (3 * artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r)

def matrixInProof_201 (b c : MatrixInProof) (l : ℕ) : MatrixInProof := fun j k =>
  Real.toNNReal (maxMin_4 h β r (b j k) (c j k) l (measureUnitAddTorus h η k))

def submoduleMatrix_50 (ω : MatrixInProof) (l : ℕ) : MatrixInProof := matrixInProof_201 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l

variable (k₀ : ℤ)

def matrixInProof_86 (ω : MatrixInProof) : MatrixInProof := fun j k =>
  if ExpCondition_10 h η β k then ω j k else if RangeSubmoduleCondition η k₀ k then (if j < r then 1 else 0) else 0

def countablePolynomial (ω : MatrixInProof) : MatrixInProof := fun j k =>
  if ExpCondition_10 h η β k then (r : ℝ≥0) * ω j k
  else if RangeSubmoduleCondition η k₀ k then (if j < r then ((2 * r - j : ℕ) : ℝ≥0) else 0) else 0

def matrixInProof_102 (ω : MatrixInProof) (l : ℕ) : MatrixInProof := fun j k =>
  (((artinLSeriesCutOutInWeight β r - l : ℕ) : ℝ≥0) * matrixInProof_86 h η β r k₀ ω j k + countablePolynomial h η β r k₀ ω j k) / (artinLSeriesCutOutInWeight_2 β r : ℝ≥0)

def PpImpl (ω : MatrixInProof) (l : ℕ) : MatrixInProof := fun j k =>
  if ExpCondition_10 h η β k then matrixInProof_201 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k
  else if RangeSubmoduleCondition η k₀ k then
    (if j < r then Real.toNNReal ((2 - 4 / 5 * β) * artinLSeriesCutOutInWeight β r / (3 * artinLSeriesCutOutInWeight_2 β r)) else 0)
  else 0

def idealInProof_3 (l : ℕ) : MatrixInProof := fun ν k =>
  if ExpCondition_10 h η β k then
    Real.toNNReal (maxMin_4 h β r (max 0 (1 - (ν : ℝ) / r)) (r * max 0 (1 - (ν : ℝ) / r)) l (measureUnitAddTorus h η k) -
      cexpInProof_2 β r)
  else 0

end SignTypeValCondition

section NameSpanChartKindData

variable (Φ : Type) (β : ℝ) (r : ℕ)

abbrev SubringOrderExponentTestData : Type := (Φ × Fin (r + 1)) × Fin (artinLSeriesCutOutInWeight β r + 1)

variable {Φ β r} (h η : ℝ) (k₀ : ℤ)

def matrixInProof_144 (finiteIndexInProof_18 : Φ × Fin (r + 1) → MatrixInProof) : SubringOrderExponentTestData Φ β r → MatrixInProof := fun x =>
  submoduleMatrix_50 h η β r (finiteIndexInProof_18 x.1) x.2

def matrixInProof_145 : SubringOrderExponentTestData Φ β r → MatrixInProof := fun x => PpImpl h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ x.1.2) x.2

def matrixInProof_93 : SubringOrderExponentTestData Φ β r → MatrixInProof := fun x => matrixInProof_102 h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ x.1.2) x.2

def matrixInProof_167 : SubringOrderExponentTestData Φ β r → MatrixInProof := fun x j k => idealInProof_3 h η β r x.2 (x.1.2 + j) k

end NameSpanChartKindData

section Map

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

def artinLSeriesCutOutInWeight_4 (β : ℝ) (r : ℕ) (l : Fin (artinLSeriesCutOutInWeight β r + 1)) : ℝ≥0 :=
  ((artinLSeriesCutOutInWeight β r - l + r : ℕ) : ℝ≥0) / (artinLSeriesCutOutInWeight_2 β r : ℝ≥0)

def boxInProof_16 (q : ℕ) :
    BoxShearEstimates.Box (fun _ : SubringOrderExponentTestData Φ β r => q) ≃ (Fin (artinLSeriesCutOutInWeight β r + 1) → BoxShearEstimates.Box fun _ : Φ × Fin (r + 1) => q) where
  toFun X l α := X (α, l)
  invFun Y x := Y x.2 x.1
  left_inv X := rfl
  right_inv Y := rfl

def valuationSubringInProof_9 {q : ℕ} [NeZero q] (y : FamImpl w (BoxShearEstimates.Box fun _ : Φ × Fin (r + 1) => q)) :
    FamImpl w (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => q) :=
  FamilyOperations.comapSubmodule (boxInProof_16 q) (FamilyOperations.uniqueApplySymmApply _) (FamImpl.productSubmodules fun l => FamImpl.smul (artinLSeriesCutOutInWeight_4 β r l) y)

def setoidInProof {q : ℕ} [NeZero q] (v : SpecAlgebraicClosureCarrier) (q' : ℕ) [NeZero q'] (Y : FamImpl w (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => q)) :
    FamImpl w (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => q') :=
  FamImpl.smul ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹)
    (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : SubringOrderExponentTestData Φ β r => q') v (2 * r : ℝ≥0) (FamImpl.smul (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) Y))

def onePointZMod_3 : Fin 3 → ℤ := ![1, 2, -1]

theorem injectiveInProof_13 : Function.Injective onePointZMod_3 := by
  unfold Function.Injective onePointZMod_3
  decide

def famBox_3 (h : ℝ) {q : ℕ} [NeZero q] (q' : ℕ) [NeZero q'] (R₀ : ℕ)
    (Y : FamImpl w (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => q)) : FamImpl w (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => q') :=
  FamilyOperations.aevalEqAlgebraMap injectiveInProof_13 (0, 1) (Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r)) R₀ fun i =>
    setoidInProof (some (onePointZMod_3 i)) q' Y

end Map

section Hyp

structure PowBoundAddBoundLamSqLeData (h η β : ℝ) (r : ℕ) (k₀ : ℤ) : Prop where
  h_pos : 0 < h
  hValuePos : 0 < β
  hLe_12 : β ≤ 1 / 20
  hValuePos_2 : 0 < η
  hLe_3 : η ≤ β / 100
  hOneLeR : 1 ≤ r
  hValueNonpos : k₀ ≤ 0

end Hyp

end ArtinLSeries.CutOutInWeightImpl
