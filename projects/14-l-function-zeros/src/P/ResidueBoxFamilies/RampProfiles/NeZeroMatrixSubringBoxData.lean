module

public import P.ResidueBoxFamilies.RationalPointProperty.NeZeroMatrixToNNRealData
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EntryLoc
public import P.ResidueBoxFamilies.RationalPointProperty.SomeRev
public import P.ResidueBoxFamilies.RationalPointProperty.ZModRpowNonneg

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.Filter ArtinLSeries.ShiftedCoefficientFamilies

open Classical

def matrixInProof_103 (r : ℕ) (g : ℤ → ℕ) (l : ℕ) : MatrixInProof := fun j k =>
  if j < g k then ((5 * r + (r - (l + j)) - (l + j + 1 - g k) : ℕ) : ℝ≥0) / (10 * r : ℝ≥0) else 0

def matrixInProof_139 (r : ℕ) (η : ℝ) (k₀ : ℤ) (i : ℕ) : MatrixInProof := fun j k =>
  if 0 ≤ k ∧ k < ⌈Real.log 2 / η⌉ then ((r - (i + j) : ℕ) : ℝ≥0) / (5 * r : ℝ≥0)
  else if k₀ ≤ k ∧ k < 0 then (if j < r then 1 else 0) else 0

variable (w : ZeroFreeHalfPlane.PairMemDomUpperData)

def ExpCondition_2 {σ₀ : Type} (η : ℝ) (m : ℕ) (g : σ₀ → ℤ → ℕ) : Prop :=
  (∀ α k, g α k ≤ m) ∧ ∀ α k, g α k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47

structure NeZeroMvPolynomialMatrixBoxData (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀] (g : σ₀ → ℤ → ℕ)
    (q : ℕ) [NeZero q] (D R o ε lo U δ : ℝ) where
  st : mvPolynomialInProof_2 w sc h η (fun α => MatrixInProof.matrixInProof_42 (g α)) (fun _ : σ₀ => q) D R o ε
  abv : ResidueFamilyEstimates.AlgebraMapCondition_2 sc (fun α => (MatrixInProof.matrixInProof_42 (g α)).of_applyInProof h η) st.y lo U δ

variable {w}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def zMod_91 (σ : Type) (r q : ℕ) :
    (∀ _ : σ × Fin (r + 1), ZMod q) ≃ (∀ _ : Fin (r + 1), ∀ _ : σ, ZMod q) where
  toFun X l a := X (a, l)
  invFun Y α := Y α.2 α.1
  left_inv _ := rfl
  right_inv _ := rfl

def famBox_5 (r : ℕ) {q : ℕ} [NeZero q] (y : FamImpl w (Box fun _ : σ => q)) :
    FamImpl w (Box fun _ : σ × Fin (r + 1) => q) :=
  comapSubmodule (zMod_91 σ r q) (FamilyOperations.uniqueApplySymmApply _)
    (FamImpl.productSubmodules fun l : Fin (r + 1) => FamImpl.smul ((r - (l : ℕ) : ℕ) : ℝ≥0) y)

def famBox_10 (r : ℕ) {q : ℕ} [NeZero q] (y : FamImpl w (Box fun _ : σ => q)) (q' : ℕ) [NeZero q'] (ϖ : ℝ≥0)
    (R : ℕ) : FamImpl w (Box fun _ : σ × Fin (r + 1) => q') :=
  FamImpl.smul (10 * r : ℝ≥0)⁻¹ (famInProof_3 ϖ R fun v => evalIdentity_2 (fun _ : σ × Fin (r + 1) => q') v 0 (famBox_5 r y))

def matrixInProof_111 (a : MatrixInProof) (θ : ℝ≥0) : MatrixInProof := fun j k => a j k - θ

def matrixInProof_146 (a : MatrixInProof) (θ : ℝ≥0) : MatrixInProof := fun j k => min (a j k) θ

def matrixInProof_299 (c : ℝ≥0) (a : MatrixInProof) : MatrixInProof := fun j k => c * a j k

variable (w)

structure NeZeroMatrixSubringBoxData (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ] (q q₁ : ℕ) [NeZero q] [NeZero q₁]
    (a b : σ → MatrixInProof) (θ c : ℝ≥0) (D R o ν e lo U δ δ₁ subringInProof_5 neZeroSubring em : ℝ) where
  y : FamImpl w (Box fun _ : σ => q)
  rat : RationalPointInProof y R D o
  filterLeB : submoduleInProof_46 y ≤ ν
  isOpenMemTarget : ∃ ζ : ∀ α, NeZeroFamZModCellData w sc q ((a α).of_applyInProof h η), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) ∧
    CondSuccCondition y (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) (e * Real.sqrt (Fintype.card σ))
  abv : ResidueFamilyEstimates.AlgebraMapCondition_2 sc (fun α => (a α).of_applyInProof h η) y lo U δ
  upper : ∀ ζ₁ : ∀ α, NeZeroFamZModCellData w sc q₁ ((b α).of_applyInProof h η), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ₁ α)) →
    Le zMod_2 y (FamilyOperations.add (FamImpl.filterLocal θ) (FamImpl.smul c (FamImpl.productSubmodules fun α => (ζ₁ α).toFamImpl)))
      (δ₁ * Real.sqrt (Fintype.card σ))
  mod : distLeAdd y subringInProof_5 neZeroSubring em

structure PowLeNamesEtaBoxData (c : ℕ) (Θ : ℝ) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (M : ℕ) : Prop where
  ge : 100 ≤ Θ
  pow_le : Θ ^ c ≤ sc.T
  names : (M : ℝ) ≤ Θ
  eta : η⁻¹ ≤ Θ
  oneLeMulOfOneLeOfOneLe : sc.n * Real.log sc.Y ≤ Θ
  hT : Real.log (h * sc.T) ≤ Θ
  subringMembershipIdentity : 0 < η
  arithmeticPos : η ≤ 1 / 10000
  hNBound : 2 ≤ sc.n

def boxInProof_17 {σ : Type} {q q₂ q₃ : ℕ} (p : (Box fun _ : σ => q) × (Box fun _ : σ => q₂)) (d : Box fun _ : σ => q₃) :
    (Box fun _ : σ => q) × (Box fun _ : σ => q₂) :=
  (p.1, zMod_2 p.2 d)

structure NeZeroMatrixSubringBoxData_2 (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ] (q q₂ q₃ : ℕ) [NeZero q]
    [NeZero q₂] [NeZero q₃] (a b : σ → MatrixInProof) (θ c : ℝ≥0) (D R o ν e lo U δ δ₁ subringInProof_5 neZeroSubring em : ℝ) where
  y : FamImpl w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))
  rat : RationalPointInProof y R D o
  filterLeB : submoduleInProof_46 y ≤ ν
  isOpenMemTarget : ∃ (hMinGt : ∀ α, NeZeroFamZModCellData w sc q ((matrixInProof_146 (a α) θ).of_applyInProof h η))
      (minInProof_12 : ∀ α, NeZeroFamZModCellData w sc q₂ ((matrixInProof_111 (a α) θ).of_applyInProof h η)),
    (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (hMinGt α)) ∧ (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (minInProof_12 α)) ∧
    CondSuccCondition y (FamImpl.box (FamImpl.productSubmodules fun α => (hMinGt α).toFamImpl) (FamImpl.productSubmodules fun α => (minInProof_12 α).toFamImpl))
      (e * Real.sqrt (Fintype.card σ))
  abv : ResidueFamilyEstimates.AlgebraMapCondition_2 sc (Sum.elim (fun α => (matrixInProof_146 (a α) θ).of_applyInProof h η) fun α => (matrixInProof_111 (a α) θ).of_applyInProof h η)
    (comapSubmodule (Equiv.sumPiEquivProdPi fun s : σ ⊕ σ => ZMod (Sum.elim (fun _ : σ => q) (fun _ : σ => q₂) s))
      (ResidueGeometry.uniqueApplySymmApply _) y) lo U δ
  upper : ∀ ζ : ∀ α, NeZeroFamZModCellData w sc q₃ ((b α).of_applyInProof h η), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
    Le boxInProof_17 y (FamImpl.smul c (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)) (δ₁ * Real.sqrt (Fintype.card σ))
  mod : distLeAdd y subringInProof_5 neZeroSubring em

end ArtinLSeries.RampProfiles
