import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.Space

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_3.NegDefDivNegIffTheory

open Arithmetic.Hyperbolic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma differentiableAtInProof_7 {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) :
    ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
  (hf.eventually (by simp)).mono fun _ hz => hz.differentiableAt (by norm_num)

private lemma differentiableAtFderiv {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) :
    DifferentiableAt ℝ (fderiv ℝ f) y :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

private lemma fderivIdentity_27 {f g : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) :
    fderiv ℝ (fderiv ℝ (f + g)) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y := by
  have h : fderiv ℝ (f + g) =ᶠ[𝓝 y] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [differentiableAtInProof_7 hf, differentiableAtInProof_7 hg] with z hfz hgzImpl
    exact fderiv_add hfz hgzImpl
  rw [h.fderiv_eq]
  exact fderiv_add (differentiableAtFderiv hf) (differentiableAtFderiv hg)

private lemma fderivIdentity_19 {f g : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) :
    fderiv ℝ (fderiv ℝ (f - g)) y = fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ g) y := by
  have h : fderiv ℝ (f - g) =ᶠ[𝓝 y] fderiv ℝ f - fderiv ℝ g := by
    filter_upwards [differentiableAtInProof_7 hf, differentiableAtInProof_7 hg] with z hfz hgzImpl
    exact fderiv_sub hfz hgzImpl
  rw [h.fderiv_eq]
  exact fderiv_sub (differentiableAtFderiv hf) (differentiableAtFderiv hg)

theorem addIdentity_29 {f g : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    fderivInProof (f + g) y v = fderivInProof f y v + fderivInProof g y v := by
  simp only [fderivInProof, fderivIdentity_27 hf hg]
  simp
  ring

private lemma fderivIdentity_7 {f g : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    fderivInProof (f - g) y v = fderivInProof f y v - fderivInProof g y v := by
  simp only [fderivInProof, fderivIdentity_19 hf hg]
  simp
  ring

theorem mulIdentity_61 {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (c : ℝ) (v : E) :
    fderivInProof (fun z => c * f z) y v = c * fderivInProof f y v := by
  have h : fderiv ℝ (fun z => c * f z) =ᶠ[𝓝 y] fun z => c • fderiv ℝ f z := by
    filter_upwards [differentiableAtInProof_7 hf] with z hz
    exact fderiv_const_mul hz c
  have h2 : fderiv ℝ (fun z => c • fderiv ℝ f z) y = c • fderiv ℝ (fderiv ℝ f) y :=
    fderiv_const_smul (differentiableAtFderiv hf) c
  simp only [fderivInProof, h.fderiv_eq, h2]
  simp
  ring

private lemma fderivNonneg {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y)
    (hm : IsLocalMin f y) (u : E) : 0 ≤ fderiv ℝ (fderiv ℝ f) y u u := by
  by_contra hneg
  rw [not_le] at hneg
  set L := fderiv ℝ (fderiv ℝ f) y
  set g : ℝ → ℝ := fun t => fderiv ℝ f (y + t • u) u with hg
  have hLogBound_36 : ∀ x : ℝ, HasDerivAt (fun t : ℝ => y + t • u) u x := fun x => by
    simpa using ((hasDerivAt_id x).smul_const u).const_add y
  have hL : HasFDerivAt (fderiv ℝ f) L y := (differentiableAtFderiv hf).hasFDerivAt
  have hg0 : g 0 = 0 := by simp [hg, hm.fderiv_eq_zero]
  have hgd : HasDerivAt g (L u u) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ f (y + t • u)) (L u) 0 := by
      have hL' : HasFDerivAt (fderiv ℝ f) L (y + (0 : ℝ) • u) := by simpa using hL
      exact hL'.comp_hasDerivAt (0 : ℝ) (hLogBound_36 0)
    have := h1.clm_apply (hasDerivAt_const (0 : ℝ) u)
    simpa [hg] using this
  have hByIdentity_686 : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t < 0 := by
    have hs := hgd.tendsto_slope_zero_right
    have : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (g (0 + t) - g 0) < 0 :=
      hs.eventually (gt_mem_nhds hneg)
    filter_upwards [this, self_mem_nhdsWithin] with t ht htposImpl
    simp only [zero_add, hg0, sub_zero, smul_eq_mul] at ht
    exact (mul_neg_iff.mp ht).elim (fun h => h.2) fun h => absurd h.1 (not_lt.mpr (inv_pos.mpr htposImpl).le)
  have hcont : Continuous fun t : ℝ => y + t • u := by fun_prop
  have htend : Tendsto (fun t : ℝ => y + t • u) (𝓝 0) (𝓝 y) := by simpa using hcont.tendsto 0
  have hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (y + t • u) :=
    htend.eventually (differentiableAtInProof_7 hf)
  have hminImpl : ∀ᶠ t in 𝓝 (0 : ℝ), f y ≤ f (y + t • u) := htend.eventually hm
  obtain ⟨a, ha, hA⟩ := Metric.eventually_nhds_iff_ball.mp (hdiff.and hminImpl)
  obtain ⟨b, hb, hB⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.mp hByIdentity_686)
  set t := min (a / 2) (b / 2) with ht
  have htposImpl : 0 < t := lt_min (half_pos ha) (by have := hb; simp at this; linarith)
  have htbImpl : t < b := by
    have : (0 : ℝ) < b := by simpa using hb
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have addBoundCls : ∀ s ∈ Icc 0 t, s ∈ ball (0 : ℝ) a := fun s hs => by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact lt_of_le_of_lt hs.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self ha))
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => f (y + s • u)) g htposImpl
    (fun s hs => ((hA s (addBoundCls s hs)).1.hasFDerivAt.comp_hasDerivAt s (hLogBound_36 s)).continuousAt.continuousWithinAt)
    (fun s hs => by
      exact (hA s (addBoundCls s (Ioo_subset_Icc_self hs))).1.hasFDerivAt.comp_hasDerivAt s (hLogBound_36 s))
  have hgcImpl : g c < 0 := hB ⟨hc.1, lt_trans hc.2 htbImpl⟩
  have hft := (hA t (addBoundCls t ⟨htposImpl.le, le_rfl⟩)).2
  rw [hcs] at hgcImpl
  simp only [zero_smul, add_zero, sub_zero] at hgcImpl
  have : f (y + t • u) - f y < 0 := by
    have := div_neg_iff.mp hgcImpl
    rcases this with h | h
    · exact absurd h.2 (not_lt.mpr htposImpl.le)
    · exact h.1
  linarith

theorem fderivNonneg_3 {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hm : IsLocalMin f y) (v : E) :
    0 ≤ fderivInProof f y v := by
  unfold fderivInProof
  have := fderivNonneg hf hm v
  have := fderivNonneg hf hm (I • v)
  positivity

theorem fderivBound_5 {w ψ : E → ℝ} {y : E} (hw : ContDiffAt ℝ 2 w y) (hψ : ContDiffAt ℝ 2 ψ y)
    (hm : IsLocalMax (w - ψ) y) (v : E) : fderivInProof w y v ≤ fderivInProof ψ y v := by
  have hminImpl : IsLocalMin (ψ - w) y := by
    have := hm.neg
    simpa [neg_sub, Pi.neg_def, Pi.sub_def] using this
  have := fderivNonneg_3 (hψ.sub hw) hminImpl v
  rw [show (fun x => ψ x - w x) = ψ - w from rfl, fderivIdentity_7 hψ hw] at this
  linarith

variable {n : ℕ}

private lemma fderivIdentity_109 (g : Space n → ℂ) (y w : Space n) (r : ℝ) :
    fderivInProof_2 g y (r • w) = r * fderivInProof_2 g y w := by
  simp only [fderivInProof_2]
  rw [show I • (r • w) = r • (I • w) from smul_comm _ _ _, map_smul, map_smul]
  simp only [Complex.real_smul]
  ring

private lemma fderivIdentity_85 (g : Space n → ℂ) (y w : Space n) : fderivInProof_2 g y (I • w) = -I * fderivInProof_2 g y w := by
  simp only [fderivInProof_2, smul_smul, I_mul_I, neg_smul, one_smul, map_neg]
  ring_nf
  rw [I_sq]
  ring

private lemma addIdentity_347 (g : Space n → ℂ) (y w z : Space n) : fderivInProof_2 g y (w + z) = fderivInProof_2 g y w + fderivInProof_2 g y z := by
  simp only [fderivInProof_2, smul_add, map_add]
  ring

private lemma starRingEndIdentity_8 (g : Space n → ℂ) (y w : Space n) (c : ℂ) :
    fderivInProof_2 g y (c • w) = (starRingEnd ℂ) c * fderivInProof_2 g y w := by
  have hc : c • w = (c.re : ℝ) • w + (c.im : ℝ) • (I • w) := by
    conv_lhs => rw [← re_add_im c]
    rw [add_smul, mul_comm, mul_smul, Complex.coe_smul, Complex.coe_smul]
    congr 1
    exact smul_comm _ _ _
  rw [hc, addIdentity_347, fderivIdentity_109, fderivIdentity_109, fderivIdentity_85]
  apply Complex.ext <;> simp

private lemma starRingEndIdentity_5 (g : Space n → ℂ) (y v : Space n) :
    fderivInProof_2 g y v = ∑ j, (starRingEnd ℂ) (v j) * fderivInProof_2 g y (tendstoGtAtTop_3 j) := by
  have hvImpl : v = ∑ j, v j • tendstoGtAtTop_3 j := by
    ext i
    simp [tendstoGtAtTop_3, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hvImpl]
  have : ∀ s : Finset (Fin n), fderivInProof_2 g y (∑ j ∈ s, v j • tendstoGtAtTop_3 j) = ∑ j ∈ s, (starRingEnd ℂ) (v j) * fderivInProof_2 g y (tendstoGtAtTop_3 j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have := fderivIdentity_109 g y 0 0
      simpa using this
    | insert a s hasImpl ih => rw [Finset.sum_insert hasImpl, Finset.sum_insert hasImpl, addIdentity_347, starRingEndIdentity_8, ih]
  exact this _

theorem normLeDetIdentity_4 {g : Space n → ℂ} {y : Space n} (_hg : DifferentiableAt ℝ g y) (v : Space n) :
    ‖fderivInProof_2 g y v‖ ^ 2 ≤ (∑ j, ‖fderivInProof_2 g y (tendstoGtAtTop_3 j)‖ ^ 2) * detIdentity v := by
  rw [starRingEndIdentity_5]
  have h1 : ‖∑ j, (starRingEnd ℂ) (v j) * fderivInProof_2 g y (tendstoGtAtTop_3 j)‖ ≤ ∑ j, ‖v j‖ * ‖fderivInProof_2 g y (tendstoGtAtTop_3 j)‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖v j‖) fun j => ‖fderivInProof_2 g y (tendstoGtAtTop_3 j)‖
  calc ‖∑ j, (starRingEnd ℂ) (v j) * fderivInProof_2 g y (tendstoGtAtTop_3 j)‖ ^ 2 ≤ (∑ j, ‖v j‖ * ‖fderivInProof_2 g y (tendstoGtAtTop_3 j)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2
    _ = _ := by rw [detIdentity, mul_comm]

end Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_3.NegDefDivNegIffTheory
