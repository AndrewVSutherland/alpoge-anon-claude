module
public import P.EntropyEstimates.ScaleWindowEstimates.LogCondition
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EntryLoc

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

abbrev ArtinLSeriesCarrier_2 (G : Type) (κ m : ℕ) : Type := (G × Fin κ) × Fin (m + 1)

def zMod_51 {G : Type} {κ m : ℕ} (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) (N : ℕ) {q : ArtinLSeriesCarrier_2 G κ m → ℕ}
    (Z : ∀ α, ZMod (q α)) (γ : G → CoeffEvalCondition 𝓔 N) : ∀ α, ZMod (q α) :=
  ShiftedCoefficientFamilies.zMod_23 Z fun α => matrixInProof_47 𝓔 N (γ α.1.1) (α.1.2, α.2)

def icoIndicator_3 (g : TendstoFinsetSumCondition) {κ m : ℕ} (i₀ kl hMap : ℕ) (α : matrixInProof_2 κ m) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + hMap),
    (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) *
      (g.tendstoGtElimDistinct i).indicator 1 μ

def sumInProof_4 (ρ : SpecAlgebraicClosureCarrier → ℝ≥0) : ℝ≥0 := ∑ i : Fin 3, padicIntDistinct (artinLSeriesFilter_2 i) * ρ (artinLSeriesFilter_2 i)


section ModelValuationSubringCondition

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

def zMod_181 (q q' : σ → ℕ) : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ≃ ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) where
  toFun V := (fun α => V.1 α - ((V.2 α).val : ZMod (q α)), V.2)
  invFun V := (fun α => V.1 α + ((V.2 α).val : ZMod (q α)), V.2)
  left_inv V := Prod.ext (funext fun α => sub_add_cancel _ _) rfl
  right_inv V := Prod.ext (funext fun α => add_sub_cancel_right _ _) rfl

def famZMod_18 (lam c : ℝ≥0) (y₁ : FamImpl w (∀ α, ZMod (q α))) (y₂ : FamImpl w (∀ α, ZMod (q' α))) :
    FamImpl w ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :=
  FamilyOperations.distDistBound lam Prod.snd
    (FamilyOperations.add (FamilyOperations.comapSubmodule (zMod_181 q q') (FamilyOperations.uniqueApplySymmApply _) (FamilyOperations.comapSubmodule Prod.fst FamilyOperations.toFunInvFunMap_2 y₁))
      (FamilyOperations.comapSubmodule Prod.snd FamilyOperations.toFunInvFunMap (FamImpl.smul c y₂)))

end ModelValuationSubringCondition

section Degrees

variable {κ m k : ℕ}

def matrixInProof_206 (k : ℕ) (D : matrixInProof_2 κ k → ℤ) : matrixInProof_2 κ m → ℤ :=
  fun α => if h : (α.2 : ℕ) ≤ k then D (α.1, ⟨α.2, Nat.lt_succ_of_le h⟩) else 0

def matrixSubmodule_5 (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) (N : ℕ) (matrixInProof_962 : Finset (matrixInProof_2 κ k → ℤ)) (submoduleInProof_18 : ℕ) (x : CoeffEvalCondition 𝓔 N)
    (γ : CoeffEvalCondition matrixInProof_962 submoduleInProof_18) : CoeffEvalCondition 𝓔 N :=
  (x.1, fun α => x.2 α + (matrixInProof_206 k (matrixInProof_47 matrixInProof_962 submoduleInProof_18 γ) α : ZMod N))

def matrixZMod_8 (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) (N : ℕ) {N₁ : ℕ} (x : CoeffEvalCondition 𝓔 N) (D : matrixInProof_2 κ k → ZMod N₁) : CoeffEvalCondition 𝓔 N :=
  (x.1, fun α => x.2 α + (matrixInProof_206 k (fun β => ((D β).val : ℤ)) α : ZMod N))

def artinLSeries_26 (m k : ℕ) : SpecAlgebraicClosureCarrier → ℝ≥0
  | none => 0
  | some _ => ((m - k : ℕ) : ℝ≥0)

end Degrees

end ArtinLSeries.CoefficientNets
