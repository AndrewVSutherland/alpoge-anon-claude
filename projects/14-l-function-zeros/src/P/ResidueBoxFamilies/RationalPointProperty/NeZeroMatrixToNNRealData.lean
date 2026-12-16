module

public import P.ResidueBoxFamilies.OrderReduction.BoxValCastOfLt

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

open Classical

def subringIdentity (r i : ℕ) : MatrixInProof := fun j _ => Real.toNNReal (1 - ((i : ℝ) + j) / r)

def logbPrimeSmul (r : ℕ) (η : ℝ) (k₀ : ℤ) (i : ℕ) : MatrixInProof := fun j k =>
  if 0 ≤ k ∧ k < ⌈Real.log 2 / η⌉ then subringIdentity r i j k
  else if k₀ ≤ k ∧ k < 0 then (if j < r then 1 else 0) else 0

def ExpCondition_12 (η β : ℝ) (k : ℤ) : Prop :=
  7 / 5 * (1 - β) < Real.exp ((k + 1) * η) ∧ Real.exp (k * η) < 7 / 5 * (1 + β)

def ExpCondition_6 (η : ℝ) (k : ℤ) : Prop :=
  6 / 5 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 8 / 5

abbrev DerivationParCondition (n r : ℕ) (Λ : Type) : Type := {α : Λ × Fin (n + 1) // n ≤ (α.2 : ℕ) + r}

def artinLSeries_20 {n r : ℕ} {Λ : Type} (f : Λ → ℤ → ℕ) (α : DerivationParCondition n r Λ) : ℤ → ℕ :=
  fun k => f α.1.1 k + α.1.2 - n

def matrixInProof_197 (r : ℕ) (g : ℤ → ℕ) (l : ℕ) : MatrixInProof := fun j k =>
  if j < g k then
    Real.toNNReal (((r : ℝ) - ((l : ℝ) + j) - max 0 ((l : ℝ) + j + 1 - g k)) / r)
  else 0

abbrev ArtinLSeriesCarrier_3 (m r : ℕ) (Λ : Type) (N₁ : ℕ) : Type := (DerivationParCondition m r Λ × Fin N₁) × Fin (r + 1)

def matrixInProof_353 {m r : ℕ} {Λ : Type} {N₁ : ℕ} (f : Λ → ℤ → ℕ) (α : ArtinLSeriesCarrier_3 m r Λ N₁) : MatrixInProof :=
  matrixInProof_197 r (artinLSeries_20 f α.1.1) α.2

def matrixMatrix_8 (η : ℝ) (m r : ℕ) {Λ : Type} [Fintype Λ] (N₁ : ℕ) (f : Λ → ℤ → ℕ) : ℝ :=
  ∑ α : ArtinLSeriesCarrier_3 m r Λ N₁, MatrixInProof.wt (matrixInProof_353 f α) η r 0 ⌈Real.log 1.9 / η⌉

variable (w : ZeroFreeHalfPlane.PairMemDomUpperData)

structure NeZeroMatrixToNNRealData (sc : UltrafilterTendstoAtTopRepData) (h η β : ℝ) (r : ℕ) (Φ : Type) [Fintype Φ] [DecidableEq Φ]
    (q q₁ : ℕ) [NeZero q] [NeZero q₁] (finiteIndexInProof_18 : Φ × Fin (r + 1) → MatrixInProof) (k₀ : ℤ)
    (D R o ν lo U δ δ₁ S Λ e : ℝ) where
  hAddBound_3 : ∀ α j k, (finiteIndexInProof_18 α j k : ℝ) ≤ r * ((finiteIndexInProof_18 α j k : ℝ) - finiteIndexInProof_18 α (j + 1) k)
  hLe_24 : ∀ α j k, finiteIndexInProof_18 α j k ≤ logbPrimeSmul r η k₀ α.2 j k
  hValueEqZero_3 : ∀ α j k, ¬ ExpCondition_6 η k → finiteIndexInProof_18 α j k = 0
  hSubringIdentityIdentity : ∀ α j k, ExpCondition_12 η β k → finiteIndexInProof_18 α j k = subringIdentity r α.2 j k
  y : FamImpl w (BoxShearEstimates.Box fun _ : Φ × Fin (r + 1) => q)
  rat : RationalPointInProof y R D o
  filterLeB : submoduleInProof_46 y ≤ ν
  abv : ResidueFamilyEstimates.AlgebraMapCondition_2 sc (fun α => (finiteIndexInProof_18 α).of_applyInProof h η) y lo U δ
  upper : ∀ ζ₁ : ∀ α : Φ × Fin (r + 1), NeZeroFamZModCellData w sc q₁ ((logbPrimeSmul r η k₀ α.2).of_applyInProof h η),
    (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ₁ α)) →
      Le zMod_2 y (FamImpl.productSubmodules fun α => (ζ₁ α).toFamImpl)
        (δ₁ * Real.sqrt (Fintype.card (Φ × Fin (r + 1))))
  mod : distLeAdd y S Λ e
  hPowLeQ : (q₁ : ℝ) * sc.T ^ 10 ≤ q

end ArtinLSeries.RampProfiles
