import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.LSeriesContinuation.AevalIdentity
import P.ClassFieldTheory.LSeriesContinuation.EmbeddingOfIsRealExp
import P.ClassFieldTheory.LSeriesContinuation.IsRealInfinitePlace
import P.ClassFieldTheory.LSeriesContinuation.CardIdentity
import P.ClassFieldTheory.LSeriesContinuation.ExpPos2
import P.ClassFieldTheory.LSeriesContinuation.SubmoduleIdentity2

namespace DeductionImpl

namespace LSeriesContinuation

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem submoduleIdentity_172 (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0) (hMBound_11 : M ≤ Λ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B)
    (hunit : ∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * embeddingOfIsReal A ((ε : 𝓞 K) : K) = w a) :
    ∃ P : WeakFEPair ℂ, P.f = logSpaceExp (Λ : Set K) w A ∧
      P.g = logSpaceExp (hspanLinearMap (M : Set K)) (cardAddSubgroupOf (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A ∧
      P.k = finrankCard_3 K A ∧ P.ε = ((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) * ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) ∧
      P.f₀ = explicitBounds_12 K w A ∧ P.g₀ = explicitBounds_12 K (cardAddSubgroupOf (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A := by
  classical
  obtain ⟨M', hValueNonneg_63, hM'⟩ := existsFractionalIdeal M hM
  have hSubmoduleToAddSubgroup : ∀ b, ‖cardAddSubgroupOf (Λ : Submodule (𝓞 K) K).toAddSubgroup
      (M : Submodule (𝓞 K) K).toAddSubgroup w b‖ ≤ B := submoduleLeB Λ M w B hw
  have hToAddSubgroup := continuousOnIoi_2 Λ hΛ w B hw A
  have hContinuousOn : ContinuousOn (logSpaceExp (hspanLinearMap (M : Set K))
      (cardAddSubgroupOf (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A)
      (Set.Ioi 0) := by
    rw [← hM']; exact continuousOnIoi_2 M' hValueNonneg_63 _ B hSubmoduleToAddSubgroup A
  have hdec : ∀ (S : FractionalIdeal (𝓞 K)⁰ K), S ≠ 0 → ∀ (u : K → ℂ), (∀ a, ‖u a‖ ≤ B) →
      ∀ r : ℝ, (fun t ↦ logSpaceExp (S : Set K) u A t - explicitBounds_12 K u A) =O[Filter.atTop]
        (fun t : ℝ ↦ t ^ r) := by
    intro S hS u hu r
    obtain ⟨C, c, hc, hb⟩ := expPos_7 S hS u B hu A
    have h1 : (fun t : ℝ ↦ logSpaceExp (S : Set K) u A t - explicitBounds_12 K u A) =O[Filter.atTop]
        (fun t : ℝ ↦ Real.exp (-c * t)) := by
      refine Asymptotics.IsBigO.of_bound C ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with t ht
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hb t ht
    exact h1.trans (isLittleO_exp_neg_mul_rpow_atTop hc r).isBigO
  have hk : 0 < finrankCard_3 K A := by
    have h1 : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
    have h2 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    unfold finrankCard_3
    linarith
  have hε : ((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
      ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) ≠ 0 := by
    refine div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr I_ne_zero)) (mul_ne_zero ?_ ?_)
    · have : FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
        fun h ↦ hΛ (FractionalIdeal.absNorm_eq_zero_iff.mp h)
      exact_mod_cast this
    · refine Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (abs_pos.mpr ?_))
      exact_mod_cast discr_ne_zero K
  refine ⟨{ f := logSpaceExp (Λ : Set K) w A
            g := logSpaceExp (hspanLinearMap (M : Set K)) (cardAddSubgroupOf (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w) A
            k := finrankCard_3 K A
            ε := ((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
              ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)))
            f₀ := explicitBounds_12 K w A
            g₀ := explicitBounds_12 K (cardAddSubgroupOf (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w) A
            hf_int := hToAddSubgroup.locallyIntegrableOn measurableSet_Ioi
            hg_int := hContinuousOn.locallyIntegrableOn measurableSet_Ioi
            hk := hk
            hε := hε
            h_feq := fun x hx ↦ by
              rw [smul_eq_mul]
              exact cardIdentity_132 Λ M hΛ hM hMBound_11 A w B hper hw hunit x hx
            hf_top := hdec Λ hΛ w hw
            hg_top := fun r ↦ by
              have := hdec M' hValueNonneg_63 _ hSubmoduleToAddSubgroup r
              rwa [hM'] at this }, rfl, rfl, rfl, rfl, rfl, rfl⟩

end LSeriesContinuation

end DeductionImpl
