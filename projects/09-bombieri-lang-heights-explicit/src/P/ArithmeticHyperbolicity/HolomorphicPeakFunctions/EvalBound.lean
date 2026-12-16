import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.Space

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic.UpperSemicontinuousOnIffPreimageTheory

open Arithmetic.Hyperbolic

section contDiffConst

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma differentiableFderiv {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (fderiv ℝ f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)

private lemma addIdentity_29 {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (y v : E) :
    fderivInProof (fun z => f z + g z) y v = fderivInProof f y v + fderivInProof g y v := by
  have h : (fderiv ℝ fun z => f z + g z) = fun z => fderiv ℝ f z + fderiv ℝ g z :=
    funext fun z => fderiv_add (hf.differentiable (by norm_num) z) (hg.differentiable (by norm_num) z)
  have h2 : fderiv ℝ (fun z => fderiv ℝ f z + fderiv ℝ g z) y =
      fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y :=
    fderiv_add (differentiableFderiv hf y) (differentiableFderiv hg y)
  simp only [fderivInProof, h, h2, add_apply]
  ring

private lemma mulIdentity_61 {f : E → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (y v : E) :
    fderivInProof (fun z => c * f z) y v = c * fderivInProof f y v := by
  have h : (fderiv ℝ fun z => c * f z) = fun z => c • fderiv ℝ f z :=
    funext fun z => fderiv_const_mul (hf.differentiable (by norm_num) z) c
  have h2 : fderiv ℝ (fun z => c • fderiv ℝ f z) y = c • fderiv ℝ (fderiv ℝ f) y :=
    fderiv_const_smul (differentiableFderiv hf y) c
  simp only [fderivInProof, h, h2, smul_apply, smul_eq_mul]
  ring

private lemma fderivIdentity_8 (f : E → ℝ) (c : ℝ) (y v : E) :
    fderivInProof (fun z => f z + c) y v = fderivInProof f y v := by
  have h : (fderiv ℝ fun z => f z + c) = fderiv ℝ f := funext fun z => fderiv_add_const c
  simp only [fderivInProof, h]

private lemma reCLMIdentity : (fun c : ℂ => c.re) = ⇑reCLM := funext fun c => (reCLM_apply c).symm

private lemma fderivEqZero_7 (x u : ℂ) : fderivInProof (fun c : ℂ => c.re) x u = 0 := by
  have h : fderiv ℝ (fun c : ℂ => c.re) = fun _ => reCLM := by
    rw [reCLMIdentity]; exact funext fun _ => reCLM.fderiv
  simp [fderivInProof, h]

end contDiffConst

private lemma valueNonneg_9 {ι : Type} [Fintype ι] (u : ι → ℂ) : 0 ≤ detIdentity u :=
  Finset.sum_nonneg fun i _ => by positivity

private lemma normLeDetIdentity_2 {n : ℕ} (u : Space n) : ‖u‖ ^ 2 ≤ detIdentity u := by
  have h : ‖u‖ ≤ Real.sqrt (detIdentity u) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun k => ‖u k‖ ^ 2) (fun k _ => by positivity) (Finset.mem_univ i)
  calc ‖u‖ ^ 2 ≤ Real.sqrt (detIdentity u) ^ 2 := by gcongr
    _ = detIdentity u := Real.sq_sqrt (valueNonneg_9 u)

private lemma detIdentityEqNorm (c : ℂ) : detIdentity (fun _ : Fin 1 => c) = ‖c‖ ^ 2 := by
  simp [detIdentity]

private lemma contDiffGt {ι : Type} [Fintype ι] : ContDiff ℝ ∞ (detIdentity : (ι → ℂ) → ℝ) := by
  unfold detIdentity
  refine ContDiff.sum fun i _ => ?_
  exact (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)


private lemma withTopBound_4 : (2 : WithTop ℕ∞) ≤ ∞ := by
  exact WithTop.coe_le_coe.2 le_top

theorem evalBoundInProof_9 (hL : SpaceContDiffAtCondition) {n : ℕ} {Ω : Set (Space n)} {w : Space n → ℝ}
    (mvPowerSeriesPderiv : IsOpen Ω) (hw : ExpCondition Ω w) (ht : ContDiffIsLocalMaxCondition Ω w) {y v : Space n} (hvImpl : v ≠ 0)
    (hD : ∀ ζ ∈ closedBall (0 : ℂ) 1, y + ζ • v ∈ Ω) (P : Polynomial ℂ)
    (hP : ∀ ζ ∈ sphere (0 : ℂ) 1, w (y + ζ • v) ≤ (P.eval ζ).re) : w y ≤ (P.eval 0).re := by
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    exact hvImpl (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  set L : Space n →L[ℂ] ℂ := (v j)⁻¹ • ContinuousLinearMap.proj j with hLdef
  have basisInProof_18 : L v = 1 := by simp [hLdef, hj]
  set T : Space n →L[ℂ] Space n := ContinuousLinearMap.id ℂ (Space n) - L.smulRight v with hTdef
  have hTvImpl : T v = 0 := by simp [hTdef, basisInProof_18]
  set Lp : Space n →L[ℂ] Space 1 := ContinuousLinearMap.pi fun _ => L with spaceContinuousLinearMap
  have hsub : ∀ z, z - y = (L z - L y) • v + (T z - T y) := by
    intro z
    simp only [hTdef, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, sub_smul]
    abel
  have hdist : ∀ z, dist z (y + (L z - L y) • v) = ‖T z - T y‖ := by
    intro z
    rw [dist_eq_norm]
    congr 1
    rw [sub_add_eq_sub_sub, hsub z]
    abel
  have hLp : ∀ z, detIdentity (Lp z - Lp y) = ‖L z - L y‖ ^ 2 := by
    intro z
    have : Lp z - Lp y = fun _ => L z - L y := funext fun _ => by simp [spaceContinuousLinearMap]
    rw [this, detIdentityEqNorm]
  set m := (w y - (P.eval 0).re) / 2 with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  have hDrestrict : IsCompact ((fun ζ : ℂ => y + ζ • v) '' closedBall 0 1) :=
    (isCompact_closedBall 0 1).image (by fun_prop)
  have hDerivationGtWittVector : (fun ζ : ℂ => y + ζ • v) '' closedBall 0 1 ⊆ Ω := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact hD ζ hζ
  obtain ⟨δ0, hValueNonneg, hValueNonneg_62⟩ := hDrestrict.exists_thickening_subset_open mvPowerSeriesPderiv hDerivationGtWittVector
  set G : Space n → ℝ := fun z => (P.eval (L z - L y)).re with hG
  have hCoeffMemSubring : Continuous G := Complex.continuous_re.comp (P.continuous.comp (by fun_prop))
  have hFu : UpperSemicontinuousOn (fun z => w z + -G z) Ω :=
    hw.1.add hCoeffMemSubring.neg.continuousOn.upperSemicontinuousOn
  obtain ⟨u, hu, hUBound_7⟩ := upperSemicontinuousOn_iff_preimage_Iio.1 hFu m
  have hCc : IsCompact ((fun ζ : ℂ => y + ζ • v) '' sphere 0 1) :=
    (isCompact_sphere 0 1).image (by fun_prop)
  have hCV : (fun ζ : ℂ => y + ζ • v) '' sphere 0 1 ⊆ Ω ∩ u := by
    rintro _ ⟨ζ, hζ, rfl⟩
    rw [← hUBound_7]
    refine ⟨hD ζ (sphere_subset_closedBall hζ), ?_⟩
    have hIsPrimitiveRootEqMapOfInjective : L (y + ζ • v) - L y = ζ := by simp [basisInProof_18]
    show w _ + -G _ < m
    simp only [hG, hIsPrimitiveRootEqMapOfInjective]
    linarith [hP ζ hζ]
  obtain ⟨naturalInProof_38, hδ1, hEvalIdentity_11⟩ := hCc.exists_thickening_subset_open (mvPowerSeriesPderiv.inter hu) hCV
  set η := min δ0 naturalInProof_38 / 2 with antidiagonalTupleInProof_5
  have hValueNonneg_21 : 0 < η := by rw [antidiagonalTupleInProof_5]; exact half_pos (lt_min hValueNonneg hδ1)
  have hMinLeLeftIdentity_7 : η < δ0 := by rw [antidiagonalTupleInProof_5]; linarith [min_le_left δ0 naturalInProof_38]
  have hMinLeRightIdentity_8 : η < naturalInProof_38 := by rw [antidiagonalTupleInProof_5]; linarith [min_le_right δ0 naturalInProof_38]
  set K := {z : Space n | ‖L z - L y‖ ≤ 1 ∧ ‖T z - T y‖ ≤ η} with hLogIdentity_4
  have hIsIntegralIdentity : y ∈ K := by simp [hLogIdentity_4, hValueNonneg_21.le]
  have hKInclusion_2 : K ⊆ Ω := by
    intro z hz
    apply hValueNonneg_62
    rw [mem_thickening_iff]
    exact ⟨y + (L z - L y) • v, ⟨L z - L y, by simpa using hz.1, rfl⟩, by rw [hdist]; linarith [hz.2]⟩
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · show IsClosed ({z : Space n | ‖L z - L y‖ ≤ 1} ∩ {z : Space n | ‖T z - T y‖ ≤ η})
      exact (isClosed_le (by fun_prop) continuous_const).inter (isClosed_le (by fun_prop) continuous_const)
    · refine (isBounded_closedBall (x := y) (r := ‖v‖ + η)).subset fun z hz => ?_
      rw [mem_closedBall, dist_eq_norm, hsub z]
      calc ‖(L z - L y) • v + (T z - T y)‖ ≤ ‖L z - L y‖ * ‖v‖ + ‖T z - T y‖ :=
            (norm_add_le _ _).trans (by rw [norm_smul])
        _ ≤ 1 * ‖v‖ + η := by gcongr; exacts [hz.1, hz.2]
        _ = ‖v‖ + η := by ring
  obtain ⟨q, hIrreducibleIdentity, hq⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨y, hIsIntegralIdentity⟩ hKc (hw.1.mono hKInclusion_2)
  obtain ⟨R, hR⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    P.continuous.continuousOn
  have hGK : ∀ z ∈ K, -R ≤ G z := by
    intro z hz
    have h1 := hR (L z - L y) (by simpa using hz.1)
    have h2 := Complex.abs_re_le_norm (P.eval (L z - L y))
    simp only [hG]
    linarith [neg_abs_le (P.eval (L z - L y)).re]
  set ε := m / 2 with hε
  set A := (|w q| + |R| + m) / η ^ 2 with hA
  have hA0Impl : 0 ≤ A := by rw [hA]; positivity
  have hPowEqFieldSimp : A * η ^ 2 = |w q| + |R| + m := by rw [hA]; field_simp
  set f2 : Space n → ℝ := fun z => detIdentity (Lp z - Lp y) with hf2
  set f3Impl : Space n → ℝ := fun z => detIdentity (T z - T y) with hf3Impl
  set ψ : Space n → ℝ := fun z => G z + -ε * f2 z + A * f3Impl z + ε with hψ
  have hPs : ContDiff ℝ ∞ (fun c : ℂ => P.eval c) := (P.differentiable.contDiff).restrict_scalars ℝ
  have hMvPolynomialEqZero : ContDiff ℝ ∞ G := by
    have h1 : ContDiff ℝ ∞ (fun z : Space n => L z - L y) :=
      (L.restrictScalars ℝ).contDiff.sub contDiff_const
    exact reCLM.contDiff.comp (hPs.comp h1)
  have hContDiffEqRestrictScalars : ContDiff ℝ ∞ f2 := contDiffGt.comp ((Lp.restrictScalars ℝ).contDiff.sub contDiff_const)
  have hContDiffEqRestrictScalars_2 : ContDiff ℝ ∞ f3Impl := contDiffGt.comp ((T.restrictScalars ℝ).contDiff.sub contDiff_const)
  have hψs : ContDiff ℝ ∞ ψ := ((hMvPolynomialEqZero.add (contDiff_const.mul hContDiffEqRestrictScalars)).add (contDiff_const.mul hContDiffEqRestrictScalars_2)).add
    contDiff_const
  have hBallMembership_4 : ∀ p, fderivInProof ψ p v = -ε := by
    intro p
    have two : ∀ f : Space n → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ 2 f := fun f hf => hf.of_le withTopBound_4
    have hG0Impl : fderivInProof G p v = 0 := by
      have hga : AnalyticAt ℂ ((fun c => P.eval c) ∘ fun z : Space n => L z - L y) p :=
        (P.differentiable.analyticAt _).comp ((L.analyticAt p).sub analyticAt_const)
      have := hL.2.1 (Space n) ℂ (fun c : ℂ => c.re) (fun z => P.eval (L z - L y)) p v
        (reCLM.contDiff.contDiffAt.of_le withTopBound_4 |>.congr_of_eventuallyEq
          (Eventually.of_forall fun c => (reCLM_apply c))) hga
      rw [fderivEqZero_7] at this
      exact this
    have hFderivIdentity_7 : fderivInProof f2 p v = 1 := by
      change fderivInProof (detIdentity ∘ fun z => Lp z - Lp y) p v = 1
      have hga : AnalyticAt ℂ (fun z : Space n => Lp z - Lp y) p := (Lp.analyticAt p).sub analyticAt_const
      have := hL.2.1 (Space n) (Space 1) detIdentity (fun z => Lp z - Lp y) p v
        ((contDiffGt.of_le withTopBound_4).contDiffAt) hga
      have hd : fderiv ℂ (fun z : Space n => Lp z - Lp y) p v = fun _ => 1 := by
        rw [fderiv_sub_const, Lp.fderiv]
        funext i
        simp [spaceContinuousLinearMap, basisInProof_18]
      rw [hd, (hL.2.2.2 1 _ _).1, detIdentityEqNorm] at this
      simpa using this
    have hFderivIdentity_14 : fderivInProof f3Impl p v = 0 := by
      change fderivInProof (detIdentity ∘ fun z => T z - T y) p v = 0
      have hga : AnalyticAt ℂ (fun z : Space n => T z - T y) p := (T.analyticAt p).sub analyticAt_const
      have := hL.2.1 (Space n) (Space n) detIdentity (fun z => T z - T y) p v
        ((two _ contDiffGt).contDiffAt) hga
      have hd : fderiv ℂ (fun z : Space n => T z - T y) p v = 0 := by
        rw [fderiv_sub_const, T.fderiv, hTvImpl]
      rw [hd, (hL.2.2.2 n _ _).1] at this
      simpa [detIdentity] using this
    rw [hψ, fderivIdentity_8, addIdentity_29 (two _ (hMvPolynomialEqZero.add (contDiff_const.mul hContDiffEqRestrictScalars))) (two _ (contDiff_const.mul hContDiffEqRestrictScalars_2)),
      addIdentity_29 (two _ hMvPolynomialEqZero) (two _ (contDiff_const.mul hContDiffEqRestrictScalars)), mulIdentity_61 (two _ hContDiffEqRestrictScalars),
      mulIdentity_61 (two _ hContDiffEqRestrictScalars_2), hG0Impl, hFderivIdentity_7, hFderivIdentity_14]
    ring
  have hTendstoIdentity_4 : (w - ψ) = fun z => w z + -ψ z := funext fun z => by simp [sub_eq_add_neg]
  have hUpperSemicontinuousOnIdentity : UpperSemicontinuousOn (fun z => w z + -ψ z) K :=
    (hw.1.mono hKInclusion_2).add hψs.continuous.neg.continuousOn.upperSemicontinuousOn
  obtain ⟨p, mulRingNorm, hp⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨y, hIsIntegralIdentity⟩ hKc hUpperSemicontinuousOnIdentity
  have hMatrixIdentity_18 : ψ y = (P.eval 0).re + ε := by simp [hψ, hG, hf2, hf3Impl, detIdentity]
  have hpy : w y + -ψ y ≤ w p + -ψ p := isMaxOn_iff.1 hp y hIsIntegralIdentity
  have hAevalIdentity_45 : G p + -ε * ‖L p - L y‖ ^ 2 + A * detIdentity (T p - T y) + ε = ψ p := by simp [hψ, hf2, hf3Impl, hLp]
  have hDetIdentityEqSumNonneg := valueNonneg_9 (T p - T y)
  have hζ1 : ‖L p - L y‖ < 1 := by
    refine lt_of_le_of_ne mulRingNorm.1 fun heq => ?_
    have hpV : p ∈ Ω ∩ u := by
      apply hEvalIdentity_11
      rw [mem_thickening_iff]
      exact ⟨y + (L p - L y) • v, ⟨L p - L y, by simpa using heq, rfl⟩, by rw [hdist]; linarith [mulRingNorm.2]⟩
    have hlt' : w p + -G p < m := by
      have : p ∈ Ω ∩ (fun z => w z + -G z) ⁻¹' Iio m := by rw [hUBound_7]; exact hpV
      exact this.2
    rw [heq, one_pow, mul_one] at hAevalIdentity_45
    have h9Impl := mul_nonneg hA0Impl hDetIdentityEqSumNonneg
    linarith
  have coefficientNormInProof : ‖T p - T y‖ < η := by
    refine lt_of_le_of_ne mulRingNorm.2 fun heq => ?_
    have h1 : η ^ 2 ≤ detIdentity (T p - T y) := heq ▸ normLeDetIdentity_2 _
    have h2 : A * η ^ 2 ≤ A * detIdentity (T p - T y) := mul_le_mul_of_nonneg_left h1 hA0Impl
    have h3 : ‖L p - L y‖ ^ 2 ≤ 1 := by
      have := mulRingNorm.1
      nlinarith [norm_nonneg (L p - L y)]
    have h4 := hGK p mulRingNorm
    have h5 : w p ≤ w q := isMaxOn_iff.1 hq p mulRingNorm
    have h6Impl := le_abs_self (w q)
    have h7 := le_abs_self R
    have h8Impl : ε * ‖L p - L y‖ ^ 2 ≤ ε * 1 := mul_le_mul_of_nonneg_left h3 (by rw [hε]; linarith)
    rw [neg_mul] at hAevalIdentity_45
    linarith
  have hKn : K ∈ 𝓝 p := by
    have hUo : IsOpen ({z : Space n | ‖L z - L y‖ < 1} ∩ {z : Space n | ‖T z - T y‖ < η}) :=
      (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)
    exact Filter.mem_of_superset (hUo.mem_nhds ⟨hζ1, coefficientNormInProof⟩) fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hloc : IsLocalMax (w - ψ) p := by rw [hTendstoIdentity_4]; exact hp.isLocalMax hKn
  have := ht p (hKInclusion_2 mulRingNorm) ψ hψs hloc v
  rw [hBallMembership_4 p] at this
  linarith

end Arithmetic.Hyperbolic.UpperSemicontinuousOnIffPreimageTheory
