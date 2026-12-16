import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.LSeriesContinuation.AevalIdentity
import P.ClassFieldTheory.LSeriesContinuation.EmbeddingOfIsRealExp
import P.ClassFieldTheory.LSeriesContinuation.IsRealInfinitePlace
import P.ClassFieldTheory.LSeriesContinuation.OneLeCexp
import P.ClassFieldTheory.LSeriesContinuation.LogSpaceLeR
import P.ClassFieldTheory.LSeriesContinuation.PolyIdentity

namespace DeductionImpl

namespace LSeriesContinuation

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
private lemma measurableSetLogSpace (K : Type*) [Field K] [NumberField K] :
    MeasurableSet (logSpaceInProof K) := by
  unfold logSpaceInProof
  exact ZSpan.fundamentalDomain_measurableSet _

open scoped Classical in
private lemma volumeLtTop_4 (K : Type*) [Field K] [NumberField K] :
    volume (logSpaceInProof K) < ⊤ := by
  unfold logSpaceInProof
  exact (ZSpan.fundamentalDomain_isBounded _).measure_lt_top

private lemma continuousLogSpace_3 (A : Finset {v : InfinitePlace K // v.IsReal}) :
    Continuous fun y : logSpace K ↦ polyInProof_4 A y :=
  Complex.continuous_ofReal.comp
    (continuous_finsetProd _ fun v _ ↦ Real.continuous_exp.comp ((continuousLogSpace v.1).div_const 2))

private lemma continuousLogSpace_5 (A : Finset {v : InfinitePlace K // v.IsReal}) (a : K) :
    Continuous fun p : ℝ × logSpace K ↦ cexpInProof A a (fun v ↦ p.1 * expInProof_37 p.2 v) := by
  simp only [cexpInProof, expInProof_37]
  exact continuous_const.mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (continuous_const.mul (continuous_finsetSum _ fun v _ ↦ (continuous_const.mul
      (continuous_fst.mul (Real.continuous_exp.comp ((continuousLogSpace v).comp continuous_snd)))).mul
        continuous_const))).neg))

private lemma polyLeExp (A : Finset {v : InfinitePlace K // v.IsReal}) (R : ℝ)
    (y : logSpace K) (hy : ∀ v, |infinitePlaceMult_6 y v| ≤ R) :
    ‖polyInProof_4 A y‖ ≤ Real.exp (R / 2) ^ A.card := by
  rw [polyInProof_4, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Finset.prod_pos fun _ _ ↦ Real.exp_pos _), ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun v _ ↦
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hy v.1)).2])

private lemma cexpBound_5 (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hw : ∀ a, ‖w a‖ ≤ B) (a : K) (δ : ℝ) (Y : InfinitePlace K → ℝ) (hY : ∀ v, δ ≤ Y v) :
    ‖w a * cexpInProof A a Y‖ ≤ B * ‖cexpInProof A a (fun _ ↦ δ)‖ := by
  rw [norm_mul]
  exact mul_le_mul (hw a) (cexpBound_3 A a _ _ hY) (norm_nonneg _)
    ((norm_nonneg _).trans (hw a))

private lemma summableCexp (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (δ : ℝ)
    (hδ : 0 < δ) (Y : InfinitePlace K → ℝ) (hY : ∀ v, δ ≤ Y v) :
    Summable fun a : (S : Set K) ↦ ‖w a * cexpInProof A (a : K) Y‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun a ↦ cexpBound_5 A w B hw a δ Y hY)
    ((expGt_8 S hS A _ fun _ ↦ hδ).mul_left B)

private lemma aevalIdentityLeCexp (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (δ : ℝ)
    (hδ : 0 < δ) (Y : InfinitePlace K → ℝ) (hY : ∀ v, δ ≤ Y v) :
    ‖aevalIdentity_4 (S : Set K) w A Y‖ ≤ B * ∑' a : (S : Set K), ‖cexpInProof A (a : K) (fun _ ↦ δ)‖ := by
  rw [aevalIdentityEqCexp, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm (summableCexp S hS w B hw A δ hδ Y hY)).trans
    (Summable.tsum_le_tsum (fun a ↦ cexpBound_5 A w B hw a δ Y hY)
      (summableCexp S hS w B hw A δ hδ Y hY)
      ((expGt_8 S hS A _ fun _ ↦ hδ).mul_left B))

private lemma continuousOnLeExp (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (δ : ℝ)
    (hδ : 0 < δ) :
    ContinuousOn (fun p : ℝ × logSpace K ↦
        polyInProof_4 A p.2 * aevalIdentity_4 (S : Set K) w A (fun v ↦ p.1 * expInProof_37 p.2 v))
      {p | ∀ v, δ ≤ p.1 * expInProof_37 p.2 v} := by
  refine ((continuousLogSpace_3 A).comp continuous_snd).continuousOn.mul ?_
  simp_rw [aevalIdentityEqCexp]
  refine continuousOn_tsum (u := fun a : (S : Set K) ↦ B * ‖cexpInProof A (a : K) (fun _ ↦ δ)‖)
    (fun a ↦ (continuous_const.mul (continuousLogSpace_5 A (a : K))).continuousOn)
    ((expGt_8 S hS A _ fun _ ↦ hδ).mul_left B) ?_
  intro a p hp
  exact cexpBound_5 A w B hw a δ _ hp

private lemma polyIdentity_8 (w : K → ℂ) (y : logSpace K)
    (Y : InfinitePlace K → ℝ) :
    polyInProof_4 (∅ : Finset {v : InfinitePlace K // v.IsReal}) y * (w 0 * cexpInProof ∅ 0 Y) = w 0 := by
  simp [polyInProof_4, cexpInProof]

private lemma polyEqZero (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (hA : A ≠ ∅) (y : logSpace K) (Y : InfinitePlace K → ℝ) :
    polyInProof_4 A y * (w 0 * cexpInProof A 0 Y) = 0 := by
  obtain ⟨v, hvImpl⟩ := Finset.nonempty_iff_ne_empty.mpr hA
  have h0 : (∏ v ∈ A, ((embedding_of_isReal v.2 (0 : K) : ℝ) : ℂ)) = 0 :=
    Finset.prod_eq_zero hvImpl (by simp)
  simp [cexpInProof, h0, hA]

omit [NumberField K] in
private lemma summableDistinct (S : FractionalIdeal (𝓞 K)⁰ K) (g : K → ℝ)
    (hg : Summable fun a : (S : Set K) ↦ g a) :
    Summable fun a : {b : K // b ∈ S ∧ b ≠ 0} ↦ g a :=
  hg.comp_injective (i := fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ (⟨b.1, b.2.1⟩ : (S : Set K)))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

private lemma aevalIdentityEqCexp_2 (S : FractionalIdeal (𝓞 K)⁰ K) (w : K → ℂ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (Y : InfinitePlace K → ℝ)
    (hsum : Summable fun a : (S : Set K) ↦ w a * cexpInProof A (a : K) Y) :
    aevalIdentity_4 (S : Set K) w A Y - w 0 * cexpInProof A 0 Y =
      ∑' a : {b : K // b ∈ S ∧ b ≠ 0}, w a * cexpInProof A (a : K) Y := by
  classical
  have h0 : (0 : K) ∈ (S : Set K) := S.zero_mem
  rw [aevalIdentityEqCexp, hsum.tsum_eq_add_tsum_ite ⟨0, h0⟩, add_sub_cancel_left]
  have hi : Function.Injective
      (fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ (⟨b.1, b.2.1⟩ : (S : Set K))) :=
    fun x y h ↦ Subtype.ext (Subtype.mk.inj h)
  rw [← hi.tsum_eq (f := fun n : (S : Set K) ↦
    if n = ⟨0, h0⟩ then 0 else w n * cexpInProof A (n : K) Y)]
  · refine tsum_congr fun b ↦ ?_
    rw [if_neg]
    intro h
    exact b.2.2 (congrArg Subtype.val h)
  · intro a ha
    by_cases h : a = ⟨0, h0⟩
    · simp [Function.mem_support, h] at ha
    · exact ⟨⟨a.1, a.2, fun h' ↦ h (Subtype.ext h')⟩, rfl⟩

open scoped Classical in
theorem continuousOnIoi_2 (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ) (B : ℝ)
    (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) :
    ContinuousOn (logSpaceExp (S : Set K) w A) (Set.Ioi 0) := by
  obtain ⟨R, hR⟩ := logSpaceLeR (K := K)
  have hF := measurableSetLogSpace K
  have : IsFiniteMeasure (volume.restrict (logSpaceInProof K)) :=
    isFiniteMeasure_restrict.mpr (volumeLtTop_4 K).ne
  have hlowImpl : ∀ y ∈ logSpaceInProof K, ∀ v, Real.exp (-R) ≤ expInProof_37 y v := fun y hy v ↦
    Real.exp_le_exp.mpr (abs_le.mp (hR y hy v)).1
  intro t₀ ht₀
  have hLe_111 : (0 : ℝ) < t₀ := ht₀
  refine ContinuousAt.continuousWithinAt ?_
  show ContinuousAt (fun t ↦ ∫ y in logSpaceInProof K,
    polyInProof_4 A y * aevalIdentity_4 (S : Set K) w A (fun v ↦ t * expInProof_37 y v)) t₀
  set δ := t₀ / 2 * Real.exp (-R) with hAddIdentity_8
  have hδ : 0 < δ := by positivity
  have hmem : ∀ t, t₀ / 2 < t → ∀ y ∈ logSpaceInProof K,
      (t, y) ∈ {p : ℝ × logSpace K | ∀ v, δ ≤ p.1 * expInProof_37 p.2 v} := by
    intro t ht y hy v
    exact mul_le_mul ht.le (hlowImpl y hy v) (Real.exp_pos _).le (by linarith)
  have hcont := continuousOnLeExp S hS w B hw A δ hδ
  have hnhds : ∀ᶠ t in nhds t₀, t₀ / 2 < t := Ioi_mem_nhds (by linarith)
  apply continuousAt_of_dominated (bound := fun _ ↦ Real.exp (R / 2) ^ A.card *
    (B * ∑' a : (S : Set K), ‖cexpInProof A (a : K) (fun _ ↦ δ)‖))
  · filter_upwards [hnhds] with t ht
    refine ContinuousOn.aestronglyMeasurable ?_ hF
    have h2 : ContinuousOn (fun y : logSpace K ↦
        polyInProof_4 A y * aevalIdentity_4 (S : Set K) w A (fun v ↦ t * expInProof_37 y v)) (logSpaceInProof K) := by
      have hg : Continuous fun y : logSpace K ↦ ((t, y) : ℝ × logSpace K) :=
        continuous_const.prodMk continuous_id
      have hmaps : Set.MapsTo (fun y : logSpace K ↦ ((t, y) : ℝ × logSpace K)) (logSpaceInProof K)
          {p : ℝ × logSpace K | ∀ v, δ ≤ p.1 * expInProof_37 p.2 v} := fun y hy ↦ hmem t ht y hy
      have h3 := hcont.comp hg.continuousOn hmaps
      exact h3
    exact h2
  · filter_upwards [hnhds] with t ht
    refine ae_restrict_of_forall_mem hF fun y hy ↦ ?_
    rw [norm_mul]
    exact mul_le_mul (polyLeExp A R y (hR y hy))
      (aevalIdentityLeCexp S hS w B hw A δ hδ _ (hmem t ht y hy)) (norm_nonneg _) (by positivity)
  · exact integrable_const _
  · refine ae_restrict_of_forall_mem hF fun y hy ↦ ?_
    have h1 : ContinuousOn (fun t : ℝ ↦
        polyInProof_4 A y * aevalIdentity_4 (S : Set K) w A (fun v ↦ t * expInProof_37 y v)) (Set.Ioi (t₀ / 2)) := by
      have hg : Continuous fun t : ℝ ↦ ((t, y) : ℝ × logSpace K) :=
        continuous_id.prodMk continuous_const
      have hmaps : Set.MapsTo (fun t : ℝ ↦ ((t, y) : ℝ × logSpace K)) (Set.Ioi (t₀ / 2))
          {p : ℝ × logSpace K | ∀ v, δ ≤ p.1 * expInProof_37 p.2 v} := fun t ht ↦ hmem t ht y hy
      have h3 := hcont.comp hg.continuousOn hmaps
      exact h3
    exact h1.continuousAt (Ioi_mem_nhds (by linarith))

open scoped Classical in
theorem expPos_7 (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) :
    ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t →
      ‖logSpaceExp (S : Set K) w A t - explicitBounds_12 K w A‖ ≤ C * Real.exp (-c * t) := by
  obtain ⟨R, hR⟩ := logSpaceLeR (K := K)
  have hF := measurableSetLogSpace K
  have hvol := volumeLtTop_4 K
  have : IsFiniteMeasure (volume.restrict (logSpaceInProof K)) := isFiniteMeasure_restrict.mpr hvol.ne
  have hlowImpl : ∀ y ∈ logSpaceInProof K, ∀ v, Real.exp (-R) ≤ expInProof_37 y v := fun y hy v ↦
    Real.exp_le_exp.mpr (abs_le.mp (hR y hy v)).1
  have hB : 0 ≤ B := (norm_nonneg _).trans (hw 0)
  obtain ⟨C, c, hc, hC⟩ := oneLeCexp S hS A (Real.exp (-R)) (Real.exp_pos _)
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℂ, (∀ y Y, polyInProof_4 A y * (w 0 * cexpInProof A 0 Y) = k) ∧
      explicitBounds_12 K w A = ∫ _ in logSpaceInProof K, k := by
    by_cases hA : A = ∅
    · subst hA
      refine ⟨w 0, fun y Y ↦ polyIdentity_8 w y Y, ?_⟩
      rw [setIntegral_const, Complex.real_smul, Measure.real]
      simp [explicitBounds_12, mul_comm]
    · refine ⟨0, fun y Y ↦ polyEqZero w A hA y Y, ?_⟩
      simp [explicitBounds_12, hA]
  refine ⟨Real.exp (R / 2) ^ A.card * (B * C) * volume.real (logSpaceInProof K), c, hc, fun t ht ↦ ?_⟩
  have ht0Impl : (0 : ℝ) < t := by linarith
  have hmem : ∀ y ∈ logSpaceInProof K, ∀ v, Real.exp (-R) ≤ t * expInProof_37 y v := fun y hy v ↦ by
    have := hlowImpl y hy v
    nlinarith [Real.exp_pos (-R)]
  have hint : Integrable (fun y : logSpace K ↦
      polyInProof_4 A y * aevalIdentity_4 (S : Set K) w A (fun v ↦ t * expInProof_37 y v))
      (volume.restrict (logSpaceInProof K)) := by
    refine Integrable.of_bound ?_ (Real.exp (R / 2) ^ A.card *
      (B * ∑' a : (S : Set K), ‖cexpInProof A (a : K) (fun _ ↦ Real.exp (-R))‖)) ?_
    · have hcont := continuousOnLeExp S hS w B hw A (Real.exp (-R)) (Real.exp_pos _)
      have hg : Continuous fun y : logSpace K ↦ ((t, y) : ℝ × logSpace K) :=
        continuous_const.prodMk continuous_id
      have hmaps : Set.MapsTo (fun y : logSpace K ↦ ((t, y) : ℝ × logSpace K)) (logSpaceInProof K)
          {p : ℝ × logSpace K | ∀ v, Real.exp (-R) ≤ p.1 * expInProof_37 p.2 v} :=
        fun y hy ↦ hmem y hy
      have h3 := hcont.comp hg.continuousOn hmaps
      exact h3.aestronglyMeasurable hF
    · refine ae_restrict_of_forall_mem hF fun y hy ↦ ?_
      rw [norm_mul]
      exact mul_le_mul (polyLeExp A R y (hR y hy))
        (aevalIdentityLeCexp S hS w B hw A _ (Real.exp_pos _) _ (hmem y hy)) (norm_nonneg _)
        (by positivity)
  have hptImpl : ∀ y ∈ logSpaceInProof K,
      ‖polyInProof_4 A y * aevalIdentity_4 (S : Set K) w A (fun v ↦ t * expInProof_37 y v) - k‖ ≤
        Real.exp (R / 2) ^ A.card * (B * (C * Real.exp (-c * t))) := by
    intro y hy
    set Y : InfinitePlace K → ℝ := fun v ↦ t * expInProof_37 y v with hAlgebraMapEqAeval
    have hPowEqPowPos : ∀ v, 0 < Y v := fun v ↦ mul_pos ht0Impl (Real.exp_pos _)
    have hsN := summableCexp S hS w B hw A _ (Real.exp_pos _) Y (hmem y hy)
    rw [← hk y Y, ← mul_sub, aevalIdentityEqCexp_2 S w A Y hsN.of_norm, norm_mul]
    refine mul_le_mul (polyLeExp A R y (hR y hy)) ?_ (norm_nonneg _) (by positivity)
    have hs1 := summableDistinct S (fun a ↦ ‖w a * cexpInProof A a Y‖) hsN
    have hs2Impl := summableDistinct S (fun a ↦ ‖cexpInProof A a Y‖)
      (expGt_8 S hS A Y hPowEqPowPos)
    refine (norm_tsum_le_tsum_norm hs1).trans ?_
    refine (Summable.tsum_le_tsum (g := fun a : {b : K // b ∈ S ∧ b ≠ 0} ↦
      B * ‖cexpInProof A (a : K) Y‖) (fun a ↦ ?_) hs1 (hs2Impl.mul_left B)).trans ?_
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hw _) (norm_nonneg _)
    · rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hC (expInProof_37 y) (hlowImpl y hy) t ht) hB
  have heq : logSpaceExp (S : Set K) w A t - explicitBounds_12 K w A = ∫ y in logSpaceInProof K,
      (polyInProof_4 A y * aevalIdentity_4 (S : Set K) w A (fun v ↦ t * expInProof_37 y v) - k) := by
    rw [hk', integral_sub hint (integrable_const k)]
    rfl
  rw [heq]
  calc _ ≤ Real.exp (R / 2) ^ A.card * (B * (C * Real.exp (-c * t))) *
        volume.real (logSpaceInProof K) := norm_setIntegral_le_of_norm_le_const hvol hptImpl
    _ = _ := by ring

end LSeriesContinuation

end DeductionImpl
