import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.LSeriesContinuation.AevalIdentity
import P.ClassFieldTheory.LSeriesContinuation.EmbeddingOfIsRealExp
import P.ClassFieldTheory.LSeriesContinuation.IsRealInfinitePlace
import P.ClassFieldTheory.LSeriesContinuation.SummableMemMixedEmbedding
import P.ClassFieldTheory.LSeriesContinuation.SummableEqMixedEmbedding
import P.ClassFieldTheory.LSeriesContinuation.IntegrableEqFinrank
import P.ClassFieldTheory.LSeriesContinuation.ExpPos2
import P.ClassFieldTheory.LSeriesContinuation.SubEqLogSpace

namespace DeductionImpl

namespace LSeriesContinuation

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private theorem mulEqOne_76 (x : ℝ) : modulusInProof x * modulusInProof x = 1 := by
  unfold modulusInProof; split_ifs <;> norm_num

private theorem mulEqOne_125 (A : Finset {v : InfinitePlace K // v.IsReal}) (x : K) :
    embeddingOfIsReal A x * embeddingOfIsReal A x = 1 := by
  unfold embeddingOfIsReal
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun v _ ↦ mulEqOne_76 _

private theorem mulIdentity_1109 (x : ℝ) : modulusInProof x * (x : ℂ) = ((|x| : ℝ) : ℂ) := by
  unfold modulusInProof
  split_ifs with h
  · simp [abs_of_pos h]
  · rw [abs_of_nonpos (not_lt.mp h)]; push_cast; ring

private theorem finrankCardIdentity_2 (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) :
    finrankCard_2 K A (s.re : ℂ) = (((finrankCard_2 K A s).re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [finrankCard_2]

private theorem finrankCardIdentity (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) (a : K)
    (t : ℝ) (ht : 0 < t) (y : logSpace K) :
    ((‖(t : ℂ) ^ (finrankCard_2 K A s - 1) *
        (polyInProof_4 A y * cexpInProof A a (fun v ↦ t * expInProof_37 y v))‖ : ℝ) : ℂ) =
      embeddingOfIsReal A a * ((t : ℂ) ^ (finrankCard_2 K A (s.re : ℂ) - 1) *
        (polyInProof_4 A y * cexpInProof A a (fun v ↦ t * expInProof_37 y v))) := by
  have h1 : finrankCard_2 K A (s.re : ℂ) - 1 = (((finrankCard_2 K A s).re - 1 : ℝ) : ℂ) := by
    rw [finrankCardIdentity_2]; push_cast; ring
  rw [h1, ← Complex.ofReal_cpow ht.le]
  simp only [polyInProof_4, cexpInProof, norm_mul, norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real,
    Complex.norm_exp, norm_prod, Complex.sub_re, Complex.one_re]
  have h2 : embeddingOfIsReal A a * ∏ v ∈ A, ((embedding_of_isReal v.2 a : ℝ) : ℂ) =
      ((∏ v ∈ A, |embedding_of_isReal v.2 a| : ℝ) : ℂ) := by
    unfold embeddingOfIsReal; rw [← Finset.prod_mul_distrib]; push_cast
    exact Finset.prod_congr rfl fun v _ ↦ mulIdentity_1109 _
  rw [show ∀ (sg T U P E : ℂ), sg * (T * (U * (P * E))) = T * (U * ((sg * P) * E)) from
    fun _ _ _ _ _ ↦ by ring, h2]
  simp only [Real.norm_eq_abs, Real.abs_exp, Complex.neg_re, Complex.ofReal_re]
  push_cast
  ring

section
open scoped Classical

private theorem logSpaceEqFinrank (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ)
    (hs : 0 < s.re) (a : K) (ha : a ≠ 0) :
    ∫⁻ p : ℝ × logSpace K, ‖(p.1 : ℂ) ^ (finrankCard_2 K A s - 1) *
        (polyInProof_4 A p.2 * cexpInProof A a (fun v ↦ p.1 * expInProof_37 p.2 v))‖ₑ
        ∂((volume.restrict (Set.Ioi 0)).prod volume) =
      ‖((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * gammaNrRealPlaces_2 A (s.re : ℂ)‖ₑ *
        ENNReal.ofReal ((|Algebra.norm ℚ a| : ℝ) ^ (-s.re)) := by
  have hI := (integrableEqFinrank A s hs a ha).1
  have hLogSpace_2 := (integrableEqFinrank A (s.re : ℂ) (by simpa using hs) a ha).2
  rw [← ofReal_integral_norm_eq_lintegral_enorm hI]
  have hμ : (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure (logSpace K)) =
      (volume.prod volume).restrict (Set.Ioi 0 ×ˢ Set.univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hae : ∀ᵐ p : ℝ × logSpace K ∂((volume.restrict (Set.Ioi 0)).prod volume),
      ((‖(p.1 : ℂ) ^ (finrankCard_2 K A s - 1) *
        (polyInProof_4 A p.2 * cexpInProof A a (fun v ↦ p.1 * expInProof_37 p.2 v))‖ : ℝ) : ℂ) =
      embeddingOfIsReal A a * ((p.1 : ℂ) ^ (finrankCard_2 K A (s.re : ℂ) - 1) *
        (polyInProof_4 A p.2 * cexpInProof A a (fun v ↦ p.1 * expInProof_37 p.2 v))) := by
    rw [hμ]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp
    exact finrankCardIdentity A s a p.1 hp.1 p.2
  have hc : ((∫ p : ℝ × logSpace K, ‖(p.1 : ℂ) ^ (finrankCard_2 K A s - 1) *
        (polyInProof_4 A p.2 * cexpInProof A a (fun v ↦ p.1 * expInProof_37 p.2 v))‖
        ∂((volume.restrict (Set.Ioi 0)).prod volume) : ℝ) : ℂ) =
      ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * gammaNrRealPlaces_2 A (s.re : ℂ) *
        ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-(s.re : ℂ)) := by
    rw [← integral_complex_ofReal, integral_congr_ae hae, integral_const_mul, hLogSpace_2]
    linear_combination (((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * gammaNrRealPlaces_2 A (s.re : ℂ) *
        ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-(s.re : ℂ))) * mulEqOne_125 A a
  have hnn : 0 ≤ ∫ p : ℝ × logSpace K, ‖(p.1 : ℂ) ^ (finrankCard_2 K A s - 1) *
        (polyInProof_4 A p.2 * cexpInProof A a (fun v ↦ p.1 * expInProof_37 p.2 v))‖
        ∂((volume.restrict (Set.Ioi 0)).prod volume) := integral_nonneg fun _ ↦ norm_nonneg _
  rw [← abs_of_nonneg hnn, ← Real.norm_eq_abs, ← Complex.norm_real, hc, ofReal_norm, enorm_mul,
    ← Complex.ofReal_neg, ← Complex.ofReal_cpow (abs_nonneg _)]
  congr 1
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]

end

private theorem continuousLogSpace_2 (A : Finset {v : InfinitePlace K // v.IsReal}) (b : K) :
    Continuous (fun p : ℝ × logSpace K ↦
      polyInProof_4 A p.2 * cexpInProof A b (fun v ↦ p.1 * expInProof_37 p.2 v)) := by
  have hl := continuousLogSpace (K := K)
  unfold polyInProof_4 cexpInProof expInProof_37
  fun_prop

private theorem measurableKernel (A : Finset {v : InfinitePlace K // v.IsReal}) (c : ℂ) (b : K) :
    Measurable (fun p : ℝ × logSpace K ↦ (p.1 : ℂ) ^ c *
      (polyInProof_4 A p.2 * cexpInProof A b (fun v ↦ p.1 * expInProof_37 p.2 v))) :=
  ((Complex.measurable_ofReal.comp measurable_fst).pow_const c).mul
    (continuousLogSpace_2 A b).measurable

private instance instCountableInProof_2 : Countable K :=
  (Module.finBasis ℚ K).equivFun.injective.countable

private theorem xNeZero_8 (x : K) (hx : mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K) :
    x ≠ 0 := by
  rintro rfl
  have := mixedEmbedding.fundamentalCone.norm_pos_of_mem hx
  simp at this

theorem mellinConvergentEqFinrank (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal})
    (hunit : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, w ((ε : K) * a) * embeddingOfIsReal A ((ε : 𝓞 K) : K) = w a)
    (s : ℂ) (hs : 1 < s.re) :
    MellinConvergent (fun t ↦ logSpaceExp (S : Set K) w A t - explicitBounds_12 K w A) (finrankCard_2 K A s) ∧
    mellin (fun t ↦ logSpaceExp (S : Set K) w A t - explicitBounds_12 K w A) (finrankCard_2 K A s) =
      ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * gammaNrRealPlaces_2 A s *
        mixedEmbeddingFundamentalCone (S : Set K) (fun a ↦ w a * embeddingOfIsReal A a) s := by
  classical
  have hs0 : 0 < s.re := by linarith
  set G : K → ℝ × logSpace K → ℂ := fun b p ↦ w b * ((p.1 : ℂ) ^ (finrankCard_2 K A s - 1) *
    (polyInProof_4 A p.2 * cexpInProof A b (fun v ↦ p.1 * expInProof_37 p.2 v))) with hGdef
  have monicInProof_33 : ∀ b, Measurable (G b) := fun b ↦ measurable_const.mul (measurableKernel A _ b)
  have hinv : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, ∀ p : ℝ × logSpace K,
      G ((ε : K) * a) p = G a (p.1, p.2 + logEmbedding K (Additive.ofMul ε)) := by
    intro ε a ha p
    simp only [hGdef]
    rw [polyIdentity_7, ← hunit ε a ha]
    ring
  have hlinImpl : ∀ a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
      ∫⁻ p, ‖G a p‖ₑ ∂((volume.restrict (Set.Ioi 0)).prod volume) =
        ‖w a‖ₑ * (‖((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * gammaNrRealPlaces_2 A (s.re : ℂ)‖ₑ *
          ENNReal.ofReal ((|Algebra.norm ℚ (a : K)| : ℝ) ^ (-s.re))) := by
    intro a
    simp only [hGdef, enorm_mul]
    rw [lintegral_const_mul' _ _ enorm_ne_top]
    simp only [← enorm_mul]
    rw [logSpaceEqFinrank A s hs0 a (xNeZero_8 _ a.2.2)]
  have hfin : ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
      ∫⁻ p, ‖G a p‖ₑ ∂((volume.restrict (Set.Ioi 0)).prod volume) ≠ ⊤ := by
    simp only [hlinImpl]
    refine ne_top_of_le_ne_top (b := ∑' a : {x : K // x ∈ (S : Set K) ∧
        mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, ENNReal.ofReal B *
        (‖((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * gammaNrRealPlaces_2 A (s.re : ℂ)‖ₑ *
          ENNReal.ofReal ((|Algebra.norm ℚ (a : K)| : ℝ) ^ (-s.re)))) ?_ ?_
    · rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (summableMemMixedEmbedding S hS s.re hs)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top enorm_ne_top
        ENNReal.ofReal_ne_top)
    · refine ENNReal.tsum_le_tsum fun a ↦ ?_
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hw _)
  obtain ⟨hsum, hU⟩ := summableEqMixedEmbedding (volume.restrict (Set.Ioi 0)) S G
    (fun b ↦ (monicInProof_33 b).aestronglyMeasurable) hinv hfin
  have hU' := univEqMixedEmbedding (volume.restrict (Set.Ioi 0)) S (fun b p ↦ ‖G b p‖ₑ)
    (fun b ↦ (monicInProof_33 b).enorm) (fun ε a ha p ↦ by simp only [hinv ε a ha p])
  have hμ : ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure (logSpace K))).restrict
      (Set.univ ×ˢ logSpaceInProof K) =
      (volume.restrict (Set.Ioi 0)).prod (volume.restrict (logSpaceInProof K)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hμ] at hU hU'
  have hPullIdentity_6 : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ p, ‖G b p‖ₑ
      ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (logSpaceInProof K))) ≠ ⊤ := by
    rw [hU']; exact hfin
  have coefficientNormInProof := integral_tsum (μ := (volume.restrict (Set.Ioi 0)).prod (volume.restrict (logSpaceInProof K)))
    (fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ (monicInProof_33 b).aestronglyMeasurable) hPullIdentity_6
  have hInt : ∀ b : {b : K // b ∈ S ∧ b ≠ 0}, Integrable (G b)
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (logSpaceInProof K))) := fun b ↦
    ⟨(monicInProof_33 b).aestronglyMeasurable, lt_of_le_of_lt (ENNReal.le_tsum (f := fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ ∫⁻ p, ‖G b p‖ₑ
      ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (logSpaceInProof K)))) b)
      (lt_top_iff_ne_top.mpr hPullIdentity_6)⟩
  have hT2Impl : ∀ b : {b : K // b ∈ S ∧ b ≠ 0},
      ∫ p, G b p ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (logSpaceInProof K))) =
        ∫ t, ∫ y, G b (t, y) ∂(volume.restrict (logSpaceInProof K)) ∂(volume.restrict (Set.Ioi 0)) :=
    fun b ↦ integral_prod _ (hInt b)
  have hgm : ∀ b : {b : K // b ∈ S ∧ b ≠ 0}, AEStronglyMeasurable
      (fun t ↦ ∫ y, G b (t, y) ∂(volume.restrict (logSpaceInProof K))) (volume.restrict (Set.Ioi 0)) :=
    fun b ↦ (monicInProof_33 b).aestronglyMeasurable.integral_prod_right'
  have hLogSpace : ∀ b : {b : K // b ∈ S ∧ b ≠ 0},
      ∫⁻ p, ‖G b p‖ₑ ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (logSpaceInProof K))) =
        ∫⁻ t, ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (logSpaceInProof K)) ∂(volume.restrict (Set.Ioi 0)) :=
    fun b ↦ lintegral_prod _ (monicInProof_33 b).enorm.aemeasurable
  have hGEqPolynomial : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ t,
      ‖∫ y, G b (t, y) ∂(volume.restrict (logSpaceInProof K))‖ₑ ∂(volume.restrict (Set.Ioi 0)) ≠ ⊤ :=
    ne_top_of_le_ne_top hPullIdentity_6 (ENNReal.tsum_le_tsum fun b ↦ by
      rw [hLogSpace]; exact lintegral_mono fun t ↦ enorm_integral_le_lintegral_enorm _)
  have coefficientNormMvPolynomial := integral_tsum hgm hGEqPolynomial
  have hSumDistinct_2 : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∑' b : {b : K // b ∈ S ∧ b ≠ 0},
      ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (logSpaceInProof K)) < ⊤ := by
    refine ae_lt_top (Measurable.tsum fun b ↦ (monicInProof_33 b).enorm.lintegral_prod_right') ?_
    rw [lintegral_tsum (f := fun (b : {b : K // b ∈ S ∧ b ≠ 0}) t ↦
      ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (logSpaceInProof K)))
      fun b ↦ ((monicInProof_33 b).enorm.lintegral_prod_right').aemeasurable]
    simp only [← hLogSpace]
    exact hPullIdentity_6
  have hptImpl : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      (t : ℂ) ^ (finrankCard_2 K A s - 1) • (logSpaceExp (S : Set K) w A t - explicitBounds_12 K w A) =
        ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y, G b (t, y) ∂(volume.restrict (logSpaceInProof K)) := by
    filter_upwards [hSumDistinct_2, ae_restrict_mem measurableSet_Ioi] with t ht1Impl ht2Impl
    have ht : (0 : ℝ) < t := ht2Impl
    have hc : (t : ℂ) ^ (finrankCard_2 K A s - 1) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h ↦ (by exact_mod_cast ht.ne' : (t : ℂ) ≠ 0) h.1
    have hG1Impl : ∀ (b : K) (y : logSpace K), G b (t, y) = (t : ℂ) ^ (finrankCard_2 K A s - 1) *
        (w b * (polyInProof_4 A y * cexpInProof A b (fun v ↦ t * expInProof_37 y v))) := fun b y ↦ by
      simp only [hGdef]; ring
    have e : ∀ b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (logSpaceInProof K)) =
        ‖(t : ℂ) ^ (finrankCard_2 K A s - 1)‖ₑ * ∫⁻ y in logSpaceInProof K,
          ‖w b * (polyInProof_4 A y * cexpInProof A (b : K) (fun v ↦ t * expInProof_37 y v))‖ₑ := fun b ↦ by
      rw [← lintegral_const_mul' _ _ enorm_ne_top]
      exact lintegral_congr fun y ↦ by rw [hG1Impl, enorm_mul]
    have hfint : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ y in logSpaceInProof K,
        ‖w b * (polyInProof_4 A y * cexpInProof A (b : K) (fun v ↦ t * expInProof_37 y v))‖ₑ ≠ ⊤ := by
      intro htop
      rw [tsum_congr e, ENNReal.tsum_mul_left, htop, ENNReal.mul_top (enorm_ne_zero.mpr hc)] at ht1Impl
      exact lt_irrefl _ ht1Impl
    rw [subEqLogSpace S hS w B hw A t ht hfint, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun b ↦ ?_
    simp only [hG1Impl]
    exact (integral_const_mul _ _).symm
  have hMellinEqIoi : mellin (fun t ↦ logSpaceExp (S : Set K) w A t - explicitBounds_12 K w A) (finrankCard_2 K A s) =
      ∫ t, ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y, G b (t, y) ∂(volume.restrict (logSpaceInProof K))
        ∂(volume.restrict (Set.Ioi 0)) := integral_congr_ae hptImpl
  refine ⟨?_, ?_⟩
  · have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (finrankCard_2 K A s - 1) •
        (logSpaceExp (S : Set K) w A t - explicitBounds_12 K w A)) (Set.Ioi 0) :=
      ContinuousOn.smul (fun t ht ↦ (continuousAt_ofReal_cpow_const t _
        (Or.inr (ne_of_gt ht))).continuousWithinAt)
        ((continuousOnIoi_2 S hS w B hw A).sub continuousOn_const)
    refine ⟨hcont.aestronglyMeasurable measurableSet_Ioi, ?_⟩
    calc ∫⁻ (t : ℝ), ‖(t : ℂ) ^ (finrankCard_2 K A s - 1) • (logSpaceExp (S : Set K) w A t - explicitBounds_12 K w A)‖ₑ
          ∂(volume.restrict (Set.Ioi 0))
        = ∫⁻ t, ‖∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y, G b (t, y) ∂(volume.restrict (logSpaceInProof K))‖ₑ
          ∂(volume.restrict (Set.Ioi 0)) := lintegral_congr_ae (hptImpl.mono fun t h ↦ by dsimp only; rw [h])
      _ ≤ ∫⁻ t, ∑' b : {b : K // b ∈ S ∧ b ≠ 0},
          ‖∫ y, G b (t, y) ∂(volume.restrict (logSpaceInProof K))‖ₑ ∂(volume.restrict (Set.Ioi 0)) :=
          lintegral_mono fun t ↦ enorm_tsum_le_tsum_enorm
      _ = ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ t,
          ‖∫ y, G b (t, y) ∂(volume.restrict (logSpaceInProof K))‖ₑ ∂(volume.restrict (Set.Ioi 0)) :=
          lintegral_tsum fun b ↦ (hgm b).enorm
      _ < ⊤ := lt_top_iff_ne_top.mpr hGEqPolynomial
  · rw [hMellinEqIoi, coefficientNormMvPolynomial]
    simp only [← hT2Impl]
    rw [← coefficientNormInProof, hU]
    have hPolynomialEqZero_2 : ∀ a : {x : K // x ∈ (S : Set K) ∧
        mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
        ∫ p, G a p ∂((volume.restrict (Set.Ioi 0)).prod volume) =
          ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * gammaNrRealPlaces_2 A s *
            ((w a * embeddingOfIsReal A a) * ((|Algebra.norm ℚ (a : K)| : ℝ) : ℂ) ^ (-s)) := fun a ↦ by
      simp only [hGdef]
      rw [integral_const_mul, (integrableEqFinrank A s hs0 a (xNeZero_8 _ a.2.2)).2]
      ring
    rw [tsum_congr hPolynomialEqZero_2, tsum_mul_left]
    rfl


end LSeriesContinuation

end DeductionImpl
