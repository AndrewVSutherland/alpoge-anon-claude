import P.ArithmeticHyperbolicity.LogGeneralType.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic.Log.FderivSndContDiffOnSuccIffFderivOfTheory

open Arithmetic.Hyperbolic Arithmetic.Hyperbolic.Log

variable {N n : ℕ}

private lemma valueNonneg_9 (v : Space N) : 0 ≤ detIdentity v := Finset.sum_nonneg fun i _ => by positivity

private lemma normIdentity_3 (c : ℂ) (v : Space N) : detIdentity (c • v) = ‖c‖ ^ 2 * detIdentity v := by
  simp only [detIdentity, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma starEqDetIdentity (y : Space N) : star y ⬝ᵥ y = (detIdentity y : ℂ) := by
  simp only [dotProduct, Pi.star_apply, detIdentity, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

private lemma arithmeticPos_2 {y : Space N} (hy : y ≠ 0) : 0 < detIdentity y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private lemma normLeDetIdentity_2 (u : Space N) : ‖u‖ ^ 2 ≤ detIdentity u := by
  have h : ‖u‖ ≤ Real.sqrt (detIdentity u) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    (le_abs_self _).trans (Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => ‖u i‖ ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i)))
  calc ‖u‖ ^ 2 ≤ Real.sqrt (detIdentity u) ^ 2 := by gcongr
    _ = detIdentity u := Real.sq_sqrt (valueNonneg_9 u)

private lemma fderivLeOpNorm {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ) (y v : E) :
    |fderivInProof f y v| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ ^ 2 / 2 := by
  have h1 := (fderiv ℝ (fderiv ℝ f) y).le_opNorm₂ v v
  have h2 := (fderiv ℝ (fderiv ℝ f) y).le_opNorm₂ (I • v) (I • v)
  rw [norm_smul, Complex.norm_I, one_mul] at h2
  rw [Real.norm_eq_abs] at h1 h2
  have h3 := abs_add_le (fderiv ℝ (fderiv ℝ f) y v v) (fderiv ℝ (fderiv ℝ f) y (I • v) (I • v))
  unfold fderivInProof
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  nlinarith

private lemma unfoldFderivEq {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (h : f =ᶠ[𝓝 y] g) (v : E) : fderivInProof f y v = fderivInProof g y v := by
  unfold fderivInProof
  rw [h.fderiv.fderiv_eq]

private lemma contDiffAtInProof_6 {φ : Space N → ℝ} (hφ : ContDiffOnCondition φ) {y : Space N} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 φ y :=
  (hφ.1.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)

private lemma addIdentity_532 (hL : SpaceContDiffAtCondition) {φ : Space N → ℝ} (hφ : ContDiffOnCondition φ) {y : Space N} (hy : y ≠ 0)
    (V : Space N) (a : ℂ) : fderivInProof φ y (V + a • y) = fderivInProof φ y V := by
  let g : ℂ × Space N → Space N := fun p => (1 + p.1) • p.2
  have hg : HasFDerivAt g ((1 + (0 : ℂ)) • ContinuousLinearMap.snd ℂ ℂ (Space N) +
      (ContinuousLinearMap.fst ℂ ℂ (Space N)).smulRight y) ((0 : ℂ), y) :=
    ((hasFDerivAt_const (1 : ℂ) ((0 : ℂ), y)).add hasFDerivAt_fst).smul hasFDerivAt_snd |>.congr_fderiv
      (by ext <;> simp)
  have hga : AnalyticAt ℂ g ((0 : ℂ), y) := (analyticAt_const.add analyticAt_fst).smul analyticAt_snd
  have heq : φ ∘ g =ᶠ[𝓝 ((0 : ℂ), y)] φ ∘ Prod.snd := by
    have hc : Continuous fun p : ℂ × Space N => 1 + p.1 := by fun_prop
    filter_upwards [hc.continuousAt.eventually_ne (by simp : (1 : ℂ) + ((0 : ℂ), y).1 ≠ 0)] with p hp
    exact hφ.2 _ _ hp
  have hgy : g ((0 : ℂ), y) = y := by simp [g]
  have h1 := hL.2.1 (ℂ × Space N) (Space N) φ g ((0 : ℂ), y) (a, V) (by rw [hgy]; exact contDiffAtInProof_6 hφ hy) hga
  have h2 := hL.2.1 (ℂ × Space N) (Space N) φ Prod.snd ((0 : ℂ), y) (a, V) (contDiffAtInProof_6 hφ hy)
    analyticAt_snd
  rw [unfoldFderivEq heq, h2, hg.fderiv, hgy] at h1
  simpa [fderiv_snd] using h1.symm

private lemma hcompSpaceEq (hL : SpaceContDiffAtCondition) {φ : Space N → ℝ} (hφ : ContDiffOnCondition φ) {y : Space N} (hy : y ≠ 0)
    {c : ℂ} (hc : c ≠ 0) (V : Space N) : fderivInProof φ (c • y) (c • V) = fderivInProof φ y V := by
  have hcomp : φ ∘ (fun z : Space N => c • z) = φ := funext fun z => hφ.2 c z hc
  have hd : HasFDerivAt (fun z : Space N => c • z) (c • ContinuousLinearMap.id ℂ (Space N)) y :=
    (hasFDerivAt_id y).const_smul c
  have h := hL.2.1 (Space N) (Space N) φ (fun z => c • z) y V
    (contDiffAtInProof_6 hφ (smul_ne_zero hc hy)) (by fun_prop)
  rw [hcomp, hd.fderiv] at h
  simpa using h.symm

private lemma distBoundIdentity_14 {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.IsHermitian) {y : Space N}
    (hMulVecEqZero : M.mulVec y = 0) (V : Space N) (a : ℂ) : distBound_4 M (V + a • y) = distBound_4 M V := by
  have h1 : Matrix.vecMul (star y) M = 0 := by
    have := congrArg star hMulVecEqZero
    rwa [Matrix.star_mulVec, hM.eq, star_zero] at this
  unfold distBound_4
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, hMulVecEqZero, smul_zero, add_zero, star_add, add_dotProduct, star_smul,
    smul_dotProduct, Matrix.dotProduct_mulVec (star y) M V, h1, zero_dotProduct, smul_zero, add_zero]

private lemma distBoundIdentity (M : Matrix (Fin N) (Fin N) ℂ) (c : ℂ) (V : Space N) :
    distBound_4 M (c • V) = ‖c‖ ^ 2 * distBound_4 M V := by
  unfold distBound_4
  rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]

private lemma distBoundIdentity_2 (M : Matrix (Fin N) (Fin N) ℂ) (r : ℝ) (V : Space N) :
    distBound_4 (r • M) V = r * distBound_4 M V := by
  unfold distBound_4
  rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul]

private lemma distBoundIdentity_11 (C : ConeSpaceToConeEqnData N n) {y : Space N} (hy : y ∈ C.pts) {c : ℂ} (hc : c ≠ 0)
    (V : Space N) : distBound_4 (Matrix.of (C.algebraicIndependentIdentity (c • y))) (c • V) = distBound_4 (Matrix.of (C.algebraicIndependentIdentity y)) V := by
  rw [distBoundIdentity, (C.fieldIdentityInl.2.1 y hy).2.2 c hc]
  change _ = distBound_4 ((‖c‖ ^ 2 : ℝ) • Matrix.of (C.algebraicIndependentIdentity (c • y))) V
  rw [distBoundIdentity_2]

private lemma distBoundDetIdentity (M : Matrix (Fin N) (Fin N) ℂ) (u : Space N) :
    |distBound_4 M u| ≤ (∑ i, ∑ j, ‖M i j‖) * detIdentity u := by
  have hs : 0 ≤ ∑ i, ∑ j, ‖M i j‖ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  calc |distBound_4 M u| ≤ ‖star u ⬝ᵥ M.mulVec u‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ i, ∑ j, ‖M i j‖ * ‖u‖ ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, norm_star]
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul]
        have h1 := norm_le_pi_norm u i
        have h2 := norm_le_pi_norm u j
        have h3 : ‖u i‖ * ‖u j‖ ≤ ‖u‖ ^ 2 := by
          rw [sq]; exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
        nlinarith [norm_nonneg (u i), norm_nonneg (u j), norm_nonneg (M i j)]
    _ = (∑ i, ∑ j, ‖M i j‖) * ‖u‖ ^ 2 := by simp only [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (normLeDetIdentity_2 u) hs

theorem addIdentity_169 (hL : SpaceContDiffAtCondition) (fderivInProof_19 : DepLamAllDepData) (C : ConeSpaceToConeEqnData N n) (δ : ℝ) {φ : Space N → ℝ}
    (hφ : ContDiffOnCondition φ) {y : Space N} (hy : y ∈ C.pts) (V : Space N) {c : ℂ} (hc : c ≠ 0) (a : ℂ) :
    C.natDegreeIdentity δ φ (c • y) (c • V + a • y) = C.natDegreeIdentity δ φ y V := by
  have hy0 : y ≠ 0 := hy.1
  have hVa : c • V + a • y = c • (V + (a / c) • y) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ a hc]
  have hK := C.fieldIdentityInl.2.1 y hy
  unfold ConeSpaceToConeEqnData.natDegreeIdentity
  rw [(((fderivInProof_19 N 0).2 y hy0).2 V).2.2.2 c a hc, hVa, distBoundIdentity_11 C hy hc, distBoundIdentity_14 hK.1.1 hK.2.1,
    hcompSpaceEq hL hφ hy0 hc, addIdentity_532 hL hφ hy0]

private lemma spaceEqDistBound (hL : SpaceContDiffAtCondition) (fderivInProof_19 : DepLamAllDepData) (hclosedInProof_3 : ConeIsCompactCondition) (C : ConeSpaceToConeEqnData N n)
    {φ : Space N → ℝ} (hφ : ContDiffOnCondition φ) {y : Space N} (hy : y ∈ C.pts) (V : Space N) :
    ∃ y₀ ∈ {x ∈ C.pts | detIdentity x = 1}, ∃ u : Space N, detIdentity u = measurableEqCons y V ∧ φ y = φ y₀ ∧
      distBound_4 (Matrix.of (C.algebraicIndependentIdentity y)) V = distBound_4 (Matrix.of (C.algebraicIndependentIdentity y₀)) u ∧ fderivInProof φ y V = fderivInProof φ y₀ u := by
  have hy0 : y ≠ 0 := hy.1
  have hpos := arithmeticPos_2 hy0
  obtain ⟨r, hCompletionIdentityEqUnfold, hr2Impl⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = detIdentity y :=
    ⟨Real.sqrt (detIdentity y), Real.sqrt_pos.2 hpos, Real.sq_sqrt hpos.le⟩
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hCompletionIdentityEqUnfold.ne'
  have derivativeInProof_33 : (r : ℂ)⁻¹ ≠ 0 := inv_ne_zero hrc
  have hnc : (detIdentity y : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  set y₀ := (r : ℂ)⁻¹ • y with fderivInProof_26
  have hyyImpl : y = (r : ℂ) • y₀ := by rw [fderivInProof_26, smul_smul, mul_inv_cancel₀ hrc, one_smul]
  set t : ℂ := (star y ⬝ᵥ V) / (detIdentity y : ℂ)
  set W := V - t • y with hWdef
  have hW : star y ⬝ᵥ W = 0 := by
    rw [hWdef, dotProduct_sub, dotProduct_smul, starEqDetIdentity, smul_eq_mul, div_mul_cancel₀ _ hnc, sub_self]
  have hVW : V = W + t • y := by rw [hWdef, sub_add_cancel]
  have hBallMembership_7 : measurableEqCons y V = detIdentity W / detIdentity y := by
    have h := (((fderivInProof_19 N 0).2 y hy0).2 W).2.2.2 1 t one_ne_zero
    rw [one_smul, one_smul, ← hVW] at h
    rw [h]; unfold measurableEqCons; rw [hW, norm_zero]; field_simp; ring
  have hy₀ : y₀ ∈ C.pts := (((hclosedInProof_3 N n C.toPair.toCone).2.2 y hy).1 _ derivativeInProof_33).1
  have hK := C.fieldIdentityInl.2.1 y hy
  have hWr : W = (r : ℂ) • ((r : ℂ)⁻¹ • W) := by rw [smul_smul, mul_inv_cancel₀ hrc, one_smul]
  have hnr : ‖(r : ℂ)⁻¹‖ ^ 2 = (r ^ 2)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hCompletionIdentityEqUnfold.le, inv_pow]
  refine ⟨y₀, ⟨hy₀, ?_⟩, (r : ℂ)⁻¹ • W, ?_, (hφ.2 _ y derivativeInProof_33).symm, ?_, ?_⟩
  · rw [fderivInProof_26, normIdentity_3, hnr, hr2Impl, inv_mul_cancel₀ hpos.ne']
  · rw [normIdentity_3, hnr, hr2Impl, hBallMembership_7, div_eq_inv_mul]
  · rw [hVW, distBoundIdentity_14 hK.1.1 hK.2.1 W t]
    conv_lhs => rw [hWr, hyyImpl]
    exact distBoundIdentity_11 C hy₀ hrc _
  · rw [hVW, addIdentity_532 hL hφ hy0 W t]
    conv_lhs => rw [hWr, hyyImpl]
    exact hcompSpaceEq hL hφ hy₀.1 hrc _

theorem ptsLeEval (hL : SpaceContDiffAtCondition) (fderivInProof_19 : DepLamAllDepData) (hclosedInProof_3 : ConeIsCompactCondition) (C : ConeSpaceToConeEqnData N n)
    {φ : Space N → ℝ} (hφ : ContDiffOnCondition φ) : ∃ b, ∀ y ∈ C.pts, |φ y| ≤ b ∧ ∀ V,
      |distBound_4 (Matrix.of (C.algebraicIndependentIdentity y)) V| ≤ b * measurableEqCons y V ∧ |fderivInProof φ y V| ≤ b * measurableEqCons y V := by
  set S := {y ∈ C.pts | detIdentity y = 1}
  have hS : IsCompact S := (hclosedInProof_3 N n C.toPair.toCone).1
  have hS0 : S ⊆ {0}ᶜ := fun y hy => hy.1.1
  obtain ⟨b₁, hb₁⟩ := hS.exists_bound_of_continuousOn (hφ.1.continuousOn.mono hS0)
  have hφ2 : ContDiffOn ℝ 2 φ {0}ᶜ := hφ.1.of_le (by simp)
  have hD : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ φ) y) {0}ᶜ :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen isOpen_compl_singleton).1 hφ2).2.2.continuousOn_fderiv_of_isOpen
      isOpen_compl_singleton le_rfl
  obtain ⟨b₂, hb₂⟩ := hS.exists_bound_of_continuousOn (hD.mono hS0)
  have hKc : ContinuousOn C.algebraicIndependentIdentity S := C.fieldIdentityInl.1.mono fun y hy => hy.1
  have hK : ContinuousOn (fun y => ∑ i, ∑ j, ‖C.algebraicIndependentIdentity y i j‖) S :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hKc)).norm
  obtain ⟨b₃, hMulIdentity_15⟩ := hS.exists_bound_of_continuousOn hK
  refine ⟨max b₁ (max (b₂ / 2) b₃), fun y hy => ⟨?_, fun V => ?_⟩⟩
  · obtain ⟨y₀, hy₀, u, -, hContDiffAtIdentity_3, -, -⟩ := spaceEqDistBound hL fderivInProof_19 hclosedInProof_3 C hφ hy 0
    rw [hContDiffAtIdentity_3, ← Real.norm_eq_abs]
    exact (hb₁ y₀ hy₀).trans (le_max_left _ _)
  · obtain ⟨y₀, hy₀, u, hu, -, hq, hl⟩ := spaceEqDistBound hL fderivInProof_19 hclosedInProof_3 C hφ hy V
    have hf : 0 ≤ measurableEqCons y V := hu ▸ valueNonneg_9 u
    have hSumEqLeAbsSelf : ∑ i, ∑ j, ‖C.algebraicIndependentIdentity y₀ i j‖ ≤ b₃ := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hMulIdentity_15 y₀ hy₀)
    have hFderiv := hb₂ y₀ hy₀
    have hsq := normLeDetIdentity_2 u
    rw [← hu] at hf ⊢
    refine ⟨?_, ?_⟩
    · rw [hq]
      calc |distBound_4 (Matrix.of (C.algebraicIndependentIdentity y₀)) u| ≤ (∑ i, ∑ j, ‖C.algebraicIndependentIdentity y₀ i j‖) * detIdentity u := distBoundDetIdentity _ _
        _ ≤ b₃ * detIdentity u := mul_le_mul_of_nonneg_right hSumEqLeAbsSelf hf
        _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hf
    · rw [hl]
      calc |fderivInProof φ y₀ u| ≤ ‖fderiv ℝ (fderiv ℝ φ) y₀‖ * ‖u‖ ^ 2 / 2 := fderivLeOpNorm _ _ _
        _ ≤ b₂ / 2 * detIdentity u := by
            have := mul_le_mul hFderiv hsq (sq_nonneg _) ((norm_nonneg _).trans hFderiv)
            linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hf

end Arithmetic.Hyperbolic.Log.FderivSndContDiffOnSuccIffFderivOfTheory
