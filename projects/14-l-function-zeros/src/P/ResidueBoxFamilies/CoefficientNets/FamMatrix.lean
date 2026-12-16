module
public import P.ResidueBoxFamilies.CoefficientNets.ArtinLSeries

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

def icoRow_2 (g : TendstoFinsetSumCondition) (i₀ kl hMap k row : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + hMap),
    if (i₀ ≤ i ∧ row + j < k) ∨ (i < i₀ ∧ j < k) then (g.tendstoGtElimDistinct i).indicator 1 μ else 0

theorem icoRowIdentity (g : TendstoFinsetSumCondition) {κ k : ℕ} (i₀ kl hMap : ℕ) (α : matrixInProof_2 κ k) :
    icoIndicator_2 g i₀ kl hMap α = icoRow_2 g i₀ kl hMap k α.2 := rfl

def artinLSeries_30 (m k : ℕ) : ℝ≥0 := ((m - k : ℕ) : ℝ≥0) / (5 * m)

def xLeAdd (g : TendstoFinsetSumCondition) (i₀ kl hMap m k : ℕ) (t : ℕ → ℕ → ℝ → ℝ≥0) : ℕ → ℕ → ℝ → ℝ≥0 := fun row j μ =>
  if row ≤ k ∧ t row j μ = 1 then artinLSeries_30 m k + (1 - artinLSeries_30 m k) * icoRow_2 g i₀ kl hMap k row j μ else t row j μ

def icoRow (g : TendstoFinsetSumCondition) (i₀ kl hMap m : ℕ) : ℕ → ℕ → ℕ → ℝ → ℝ≥0
  | 0 => icoRow_2 g i₀ kl hMap m
  | d + 1 => xLeAdd g i₀ kl hMap m (m - (d + 1)) (icoRow g i₀ kl hMap m d)

def oneGt_2 (t : ℕ → ℕ → ℝ → ℝ≥0) (row : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ => if t row j μ = 1 then 1 else 0

def rowInProof_4 (m k : ℕ) (t : ℕ → ℕ → ℝ → ℝ≥0) (row : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  if t row j μ = 1 then artinLSeries_30 m k else t row j μ

def matrixZMod_24 {κ m k : ℕ} (Q q' : ℕ) :
    ((matrixInProof_2 κ m → ZMod Q) × (matrixInProof_2 κ k → ZMod q')) ≃ ((matrixInProof_2 κ m → ZMod Q) × (matrixInProof_2 κ k → ZMod q')) where
  toFun V := (fun α => V.1 α - ((matrixInProof_206 (m := m) k fun β => ((V.2 β).val : ℤ)) α : ZMod Q), V.2)
  invFun V := (fun α => V.1 α + ((matrixInProof_206 (m := m) k fun β => ((V.2 β).val : ℤ)) α : ZMod Q), V.2)
  left_inv V := Prod.ext (funext fun α => sub_add_cancel _ _) rfl
  right_inv V := Prod.ext (funext fun α => add_sub_cancel_right _ _) rfl

def famMatrix_4 {κ m k Q q' : ℕ} [NeZero Q] [NeZero q'] (y₁ : FamImpl w (matrixInProof_2 κ m → ZMod Q)) (y₂ : FamImpl w (matrixInProof_2 κ k → ZMod q')) :
    FamImpl w ((matrixInProof_2 κ m → ZMod Q) × (matrixInProof_2 κ k → ZMod q')) :=
  FamilyOperations.add (FamilyOperations.comapSubmodule Prod.fst FamilyOperations.toFunInvFunMap_2 y₁) (FamilyOperations.comapSubmodule Prod.snd FamilyOperations.toFunInvFunMap y₂)

def famMatrix_3 {κ m k Q q' : ℕ} [NeZero Q] [NeZero q'] (y₁ : FamImpl w (matrixInProof_2 κ m → ZMod Q))
    (y₂ : FamImpl w (matrixInProof_2 κ k → ZMod q')) : FamImpl w (matrixInProof_2 κ m → ZMod Q) :=
  FamilyOperations.push (FamilyOperations.comapSubmodule (matrixZMod_24 (κ := κ) (m := m) (k := k) Q q') (FamilyOperations.uniqueApplySymmApply _) (famMatrix_4 y₁ y₂))

end ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2
