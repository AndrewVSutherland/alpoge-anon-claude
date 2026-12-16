module

public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
import P.ResidueBoxFamilies.OrderReduction.RationalPointFamZMod

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.FamilyOperations

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem hXUnfold {Γ : Type} [Fintype Γ] {y : FamImpl w Γ} {S S' Λ e : ℝ} (h : distLeAdd y S Λ e) (hΛ : 0 ≤ Λ)
    (hS : S ≤ S') : distLeAdd y S' Λ e := by
  intro X X' hX hX' τ h0 h1 hpr
  refine (h X X' hX hX' τ h0 h1 hpr).trans ?_
  unfold toFunToLex
  gcongr

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem famZMod_16 {θ : ℝ≥0} (hθ : θ ≤ 1) {y : FamImpl w (∀ α, ZMod (q α))} {S Λ e : ℝ} (h : distLeAdd y S Λ e)
    (hq : ∑ α, Real.log (q α) ≤ S) (hq' : ∑ α, Real.log (q' α) ≤ S) :
    distLeAdd (famZMod_2 θ q' y) S (Λ + 20) e := by
  have hNeInProof : ∀ (r : σ → ℕ) [∀ α, NeZero (r α)], ∀ α ∈ Finset.univ, ((r α : ℕ) : ℝ) ≠ 0 :=
    fun r _ α _ => Nat.cast_ne_zero.2 (NeZero.ne (r α))
  have hc : Real.log (Fintype.card (∀ α, ZMod (q α))) ≤ S := by
    rw [OneDivLeOneDivOfLeCoeNonnegTheory.cardEqProd_2, Real.log_prod (hNeInProof q)]
    exact hq
  have hc' : Real.log (Fintype.card (∀ α, ZMod (q' α))) ≤ S := by
    rw [OneDivLeOneDivOfLeCoeNonnegTheory.cardEqProd_2, Real.log_prod (hNeInProof q')]
    exact hq'
  have hpre : famZMod_7 θ q' y = distDistBound θ Prod.snd
      (comapSubmodule (fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => zMod_2 a.1 a.2)
        (OneDivLeOneDivOfLeCoeNonnegTheory.zModGt_19 q') y) := rfl
  have h1 : distLeAdd (famZMod_7 θ q' y) S (Λ + 2 * θ) e := by
    rw [hpre]
    exact hXDist θ Prod.snd hc' (comapSubmodule_4 _ h)
  have h2 : distLeAdd (toExtLeMatrix 2 Prod.fst Prod.snd (famZMod_7 θ q' y)) S
      (Λ + 2 * θ + 2 * (2 : ℝ≥0) + 2 * (2 : ℝ≥0)) e :=
    univCard_4 2 (hXDist 2 Prod.snd hc' (hXDist 2 Prod.fst hc h1))
  refine hXValueNonneg (pushInProof_5 h2) ?_ le_rfl
  have hOneLeExp : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  push_cast
  linarith

end ArtinLSeries.FamilyOperations
