import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.LSeriesContinuation.AevalIdentity
import P.ClassFieldTheory.LSeriesContinuation.EmbeddingOfIsRealExp
import P.ClassFieldTheory.LSeriesContinuation.IsRealInfinitePlace
import P.ClassFieldTheory.LSeriesContinuation.AevalIdentityEqCard
import P.ClassFieldTheory.LSeriesContinuation.PolyIdentity
import P.ClassFieldTheory.LSeriesContinuation.LogSpaceLeR
import P.ClassFieldTheory.LSeriesContinuation.SubmoduleIdentity2

namespace DeductionImpl

namespace LSeriesContinuation

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma expEqFinrankCard (A : Finset {v : InfinitePlace K // v.IsReal}) (y : logSpace K) (t : ℝ)
    (ht : 0 < t) :
    (∏ v ∈ A, Real.exp (infinitePlaceMult_6 y v.1 / 2)) *
        ((∏ v : InfinitePlace K, (1 / t * expInProof_37 y v) ^ (-(v.mult : ℝ) / 2)) *
          ∏ v ∈ A, (1 / t * expInProof_37 y v.1)⁻¹) =
      t ^ finrankCard_3 K A * ∏ v ∈ A, Real.exp (infinitePlaceMult_6 (-y) v.1 / 2) := by
  have hY : ∀ v, 1 / t * expInProof_37 y v = Real.exp (infinitePlaceMult_6 y v - Real.log t) := by
    intro v
    rw [Real.exp_sub, Real.exp_log ht, expInProof_37]
    field_simp
  simp_rw [hY, ← Real.exp_mul, ← Real.exp_neg, negApplySumNegDistribEq, ← Real.exp_sum, ← Real.exp_add,
    Real.rpow_def_of_pos ht]
  rw [← Real.exp_add]
  congr 1
  have h1 : ∑ v : InfinitePlace K, (infinitePlaceMult_6 y v - Real.log t) * (-(v.mult : ℝ) / 2) =
      Real.log t * (Module.finrank ℚ K : ℝ) / 2 := by
    calc ∑ v : InfinitePlace K, (infinitePlaceMult_6 y v - Real.log t) * (-(v.mult : ℝ) / 2)
        = ∑ v : InfinitePlace K, (-(1 / 2) * ((v.mult : ℝ) * infinitePlaceMult_6 y v) +
            (Real.log t / 2) * (v.mult : ℝ)) := Finset.sum_congr rfl (fun _ _ ↦ by ring)
      _ = -(1 / 2) * ∑ v : InfinitePlace K, (v.mult : ℝ) * infinitePlaceMult_6 y v +
            (Real.log t / 2) * ∑ v : InfinitePlace K, (v.mult : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = Real.log t * (Module.finrank ℚ K : ℝ) / 2 := by
          rw [infinitePlaceEqZero_9, ← Nat.cast_sum, sum_mult_eq]
          ring
  have h2 : ∑ v ∈ A, -(infinitePlaceMult_6 y v.1 - Real.log t) =
      (A.card : ℝ) * Real.log t - ∑ v ∈ A, infinitePlaceMult_6 y v.1 := by
    rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have h3 : ∑ v ∈ A, -infinitePlaceMult_6 y v.1 / 2 = -(∑ v ∈ A, infinitePlaceMult_6 y v.1) / 2 := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  rw [h1, h2, h3, ← Finset.sum_div, finrankCard_3]
  ring

private lemma polyEqCard (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0)
    (hMBound_11 : M ≤ Λ) (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B) (t : ℝ) (ht : 0 < t)
    (y : logSpace K) :
    polyInProof_4 A y * aevalIdentity_4 (Λ : Set K) w A (fun v ↦ 1 / t * expInProof_37 y v) =
      (((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
          ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) * ((t ^ finrankCard_3 K A : ℝ) : ℂ)) *
        (polyInProof_4 A (-y) * aevalIdentity_4 (hspanLinearMap (M : Set K))
          (cardAddSubgroupOf (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w)
          A (fun v ↦ t * expInProof_37 (-y) v)) := by
  have hpos : ∀ v, 0 < 1 / t * expInProof_37 y v := fun v ↦ by unfold expInProof_37; positivity
  have hinv : (fun v ↦ (1 / t * expInProof_37 y v)⁻¹) = fun v ↦ t * expInProof_37 (-y) v := by
    funext v
    simp only [expInProof_37, negApplySumNegDistribEq, Real.exp_neg]
    field_simp
  rw [aevalIdentityEqCard_3 Λ M hΛ hM hMBound_11 A w B hper hw _ hpos, hinv]
  have hs := congrArg (fun r : ℝ ↦ (r : ℂ)) (expEqFinrankCard A y t ht)
  simp only [Complex.ofReal_mul] at hs
  unfold polyInProof_4
  simp only [Complex.ofReal_mul]
  linear_combination ((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
          ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * aevalIdentity_4 (hspanLinearMap (M : Set K))
          (cardAddSubgroupOf (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w)
          A (fun v ↦ t * expInProof_37 (-y) v)) * hs

theorem cardIdentity_132 (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0) (hMBound_11 : M ≤ Λ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B)
    (hunit : ∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * embeddingOfIsReal A ((ε : 𝓞 K) : K) = w a)
    (t : ℝ) (ht : 0 < t) :
    logSpaceExp (Λ : Set K) w A (1 / t) =
      (((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) * ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) * ((t ^ finrankCard_3 K A : ℝ) : ℂ)) *
        logSpaceExp (hspanLinearMap (M : Set K)) (cardAddSubgroupOf (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A t := by
  obtain ⟨M', -, hMatrixIdentity_57⟩ := existsFractionalIdeal M hM
  set ŵ := cardAddSubgroupOf (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w
    with submoduleToAddSubgroup_2
  have hPowerSeriesDistinct : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ M', ŵ ((ε : K) * a) * embeddingOfIsReal A ((ε : 𝓞 K) : K) = ŵ a :=
    fun ε a ha ↦ submoduleIdentity_96 Λ M hM hMBound_11 A w hper hunit ε a (by rw [← hMatrixIdentity_57]; exact ha)
  set h : logSpace K → ℂ := fun y ↦
    polyInProof_4 A y * aevalIdentity_4 (hspanLinearMap (M : Set K)) ŵ A (fun v ↦ t * expInProof_37 y v) with hh
  have hLogEmbeddingIdentity : ∀ (y : logSpace K) (ε : (𝓞 K)ˣ), h (y + logEmbedding K (Additive.ofMul ε)) = h y := by
    intro y ε
    simp only [hh]
    rw [← hMatrixIdentity_57]
    exact polyIdentity_4 M' ŵ A hPowerSeriesDistinct t y ε
  classical
  have hF : IsAddFundamentalDomain (unitLattice K).toAddSubgroup (logSpaceInProof K)
      (volume : Measure (logSpace K)) := by
    unfold logSpaceInProof
    have := ZSpan.isAddFundamentalDomain' ((basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K))
      (volume : Measure (logSpace K))
    rwa [(basisUnitLattice K).ofZLatticeBasis_span ℝ] at this
  have : Countable (unitLattice K).toAddSubgroup := inferInstanceAs (Countable (unitLattice K))
  have hmem : ∀ g ∈ unitLattice K, ∃ ε : (𝓞 K)ˣ, logEmbedding K (Additive.ofMul ε) = g := by
    intro g hg
    obtain ⟨x, -, rfl⟩ := Submodule.mem_map.mp hg
    exact ⟨Additive.toMul x, rfl⟩
  have hF' : IsAddFundamentalDomain (unitLattice K).toAddSubgroup
      (Neg.neg ⁻¹' logSpaceInProof K) (volume : Measure (logSpace K)) :=
    hF.preimage_of_equiv (Measure.measurePreserving_neg _).quasiMeasurePreserving
      (e := Neg.neg) neg_bijective (fun g x ↦ by
        show -(((-g : (unitLattice K).toAddSubgroup) : logSpace K) + x) = (g : logSpace K) + -x
        simp only [AddSubgroup.coe_neg]
        abel)
  have key : logSpaceExp (Λ : Set K) w A (1 / t) =
      (((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
        ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) * ((t ^ finrankCard_3 K A : ℝ) : ℂ)) *
        ∫ y in logSpaceInProof K, h (-y) := by
    unfold logSpaceExp
    rw [← integral_const_mul]
    congr 1
    funext y
    exact polyEqCard Λ M hΛ hM hMBound_11 A w B hper hw t ht y
  have hneg : ∫ y in logSpaceInProof K, h (-y) = ∫ y in Neg.neg ⁻¹' logSpaceInProof K, h y := by
    have := (Measure.measurePreserving_neg (volume : Measure (logSpace K))).setIntegral_preimage_emb
      (MeasurableEquiv.neg (logSpace K)).measurableEmbedding (fun y ↦ h (-y)) (logSpaceInProof K)
    simp only [neg_neg] at this
    exact this.symm
  have hfd : ∫ y in Neg.neg ⁻¹' logSpaceInProof K, h y = ∫ y in logSpaceInProof K, h y := by
    refine hF'.setIntegral_eq hF (fun g x ↦ ?_)
    obtain ⟨ε, hε⟩ := hmem g g.2
    show h ((g : logSpace K) + x) = h x
    rw [← hε, add_comm]
    exact hLogEmbeddingIdentity x ε
  rw [key, hneg, hfd]
  rfl

end LSeriesContinuation

end DeductionImpl
