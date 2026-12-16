import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.ExplicitFormulaBounds.AnalyticOrderNatAtCore
import P.ClassFieldTheory.ExplicitFormulaBounds.CountableIdentity

namespace DeductionImpl
namespace Core
namespace AnalyticOrderNatAtLogDerivTheory

open Complex Filter Topology Metric

private lemma analyticOrderNatAtIdentity_2 {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ j ∈ S, Differentiable ℂ (F j)) (s₀ : ℂ) (h₀ : ∀ j ∈ S, F j s₀ ≠ 0) (z : ℂ) :
    analyticOrderNatAt (fun s => ∏ j ∈ S, F j s) z = ∑ j ∈ S, analyticOrderNatAt (F j) z := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h1 : analyticOrderAt (fun _ : ℂ => (1 : ℂ)) z = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr one_ne_zero)
    simp [analyticOrderNatAt, h1]
  | insert a S ha ih =>
    have hFa : Differentiable ℂ (F a) := hF a (Finset.mem_insert_self a S)
    have flatAlgebraMap : ∀ j ∈ S, Differentiable ℂ (F j) := fun j hj => hF j (Finset.mem_insert_of_mem hj)
    have hMemInsertSelfDistinct_2 : F a s₀ ≠ 0 := h₀ a (Finset.mem_insert_self a S)
    have hMemInsertOfMemDistinct : ∀ j ∈ S, F j s₀ ≠ 0 := fun j hj => h₀ j (Finset.mem_insert_of_mem hj)
    have hNatDegreeLeN : Differentiable ℂ (fun s => ∏ j ∈ S, F j s) := by
      intro s
      exact DifferentiableAt.fun_finsetProd (fun j hj => flatAlgebraMap j hj s)
    have hP0 : (fun s => ∏ j ∈ S, F j s) s₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr hMemInsertOfMemDistinct
    have hfunImpl : (fun s => ∏ j ∈ insert a S, F j s) = F a * (fun s => ∏ j ∈ S, F j s) := by
      funext s
      simp [Finset.prod_insert ha]
    rw [hfunImpl, analyticOrderNatAt_mul (hFa.analyticAt z) (hNatDegreeLeN.analyticAt z)
      (DeductionImpl.Core.TendstoIioCondition.analyticOrderAtNeTop (F a) hFa s₀ hMemInsertSelfDistinct_2 z)
      (DeductionImpl.Core.TendstoIioCondition.analyticOrderAtNeTop _ hNatDegreeLeN s₀ hP0 z), ih flatAlgebraMap hMemInsertOfMemDistinct, Finset.sum_insert ha]

private lemma supportInclusion_4 (F : ℂ → ℂ) (g : ℂ → ℝ) :
    Function.support (fun ρ : ℂ => (analyticOrderNatAt F ρ : ℝ) * g ρ) ⊆ {ρ | F ρ = 0} := by
  intro ρ hρ
  by_contra h
  apply hρ
  have h0 : analyticOrderAt F ρ = 0 := analyticOrderAt_eq_zero.mpr (Or.inr h)
  simp [analyticOrderNatAt, h0]

theorem prodEqSum_20 {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ j ∈ S, Differentiable ℂ (F j)) (s₀ : ℂ) (h₀ : ∀ j ∈ S, F j s₀ ≠ 0) (g : ℂ → ℝ)
    (hg : ∀ j ∈ S, Summable (fun ρ : {ρ : ℂ // F j ρ = 0} =>
      (analyticOrderNatAt (F j) (ρ : ℂ) : ℝ) * g ρ)) :
    analyticOrderNatAtInProof (fun s => ∏ j ∈ S, F j s) g = ∑ j ∈ S, analyticOrderNatAtInProof (F j) g := by
  classical
  have hsum : ∀ j ∈ S, Summable (fun ρ : ℂ => (analyticOrderNatAt (F j) ρ : ℝ) * g ρ) := by
    intro j hj
    have h1 := (summable_subtype_iff_indicator (s := {ρ | F j ρ = 0})
      (f := fun ρ : ℂ => (analyticOrderNatAt (F j) ρ : ℝ) * g ρ)).mp (by exact hg j hj)
    rwa [Set.indicator_eq_self.mpr (supportInclusion_4 (F j) g)] at h1
  have htjImpl : ∀ j ∈ S, analyticOrderNatAtInProof (F j) g = ∑' ρ : ℂ, (analyticOrderNatAt (F j) ρ : ℝ) * g ρ := by
    intro j _
    unfold analyticOrderNatAtInProof
    exact tsum_subtype_eq_of_support_subset (s := {ρ | F j ρ = 0})
      (supportInclusion_4 (F j) g)
  have hP : analyticOrderNatAtInProof (fun s => ∏ j ∈ S, F j s) g = ∑' ρ : ℂ,
      (analyticOrderNatAt (fun s => ∏ j ∈ S, F j s) ρ : ℝ) * g ρ := by
    unfold analyticOrderNatAtInProof
    exact tsum_subtype_eq_of_support_subset (s := {ρ | (fun s => ∏ j ∈ S, F j s) ρ = 0})
      (supportInclusion_4 _ g)
  rw [hP]
  have hcongrImpl : (fun ρ : ℂ => (analyticOrderNatAt (fun s => ∏ j ∈ S, F j s) ρ : ℝ) * g ρ) =
      fun ρ => ∑ j ∈ S, (analyticOrderNatAt (F j) ρ : ℝ) * g ρ := by
    funext ρ
    rw [analyticOrderNatAtIdentity_2 S F hF s₀ h₀ ρ, Nat.cast_sum, Finset.sum_mul]
  rw [hcongrImpl, Summable.tsum_finsetSum hsum]
  exact Finset.sum_congr rfl (fun j hj => (htjImpl j hj).symm)

end AnalyticOrderNatAtLogDerivTheory
end Core
end DeductionImpl
