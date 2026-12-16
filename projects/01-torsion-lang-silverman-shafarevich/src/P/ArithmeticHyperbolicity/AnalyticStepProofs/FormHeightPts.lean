import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex WithLp
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic

variable {N n : ℕ}

private lemma unfoldFderivEq {f g : Space N → ℝ} {y : Space N} (h : f =ᶠ[𝓝 y] g) (v : Space N) :
    fderivInProof f y v = fderivInProof g y v := by
  have h' : fderiv ℝ f =ᶠ[𝓝 y] fderiv ℝ g := h.eventuallyEq_nhds.mono fun z hz => hz.fderiv_eq
  simp only [fderivInProof, h'.fderiv_eq]

private lemma addIdentity_29 {f g : Space N → ℝ} {y : Space N} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y)
    (v : Space N) : fderivInProof (fun z => f z + g z) y v = fderivInProof f y v + fderivInProof g y v := by
  have hf1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have hg1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ g z :=
    (hg.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have h : fderiv ℝ (fun z => f z + g z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z + fderiv ℝ g z :=
    (hf1.and hg1).mono fun z hz => fderiv_add hz.1 hz.2
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg2 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have e : fderiv ℝ (fun z => fderiv ℝ f z + fderiv ℝ g z) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y :=
    (hf2.hasFDerivAt.add hg2.hasFDerivAt).fderiv
  simp only [fderivInProof, h.fderiv_eq, e, FunLike.coe_add, Pi.add_apply]
  ring

private lemma mulIdentity_61 {f : Space N → ℝ} {y : Space N} (hf : ContDiffAt ℝ 2 f y) (a : ℝ) (v : Space N) :
    fderivInProof (fun z => a * f z) y v = a * fderivInProof f y v := by
  have hf1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have h : fderiv ℝ (fun z => a * f z) =ᶠ[𝓝 y] fun z => a • fderiv ℝ f z :=
    hf1.mono fun z hz => fderiv_const_mul hz a
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have e : fderiv ℝ (fun z => a • fderiv ℝ f z) y = a • fderiv ℝ (fderiv ℝ f) y :=
    (hf2.hasFDerivAt.const_smul a).fderiv
  simp only [fderivInProof, h.fderiv_eq, e, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma fderivIdentity_8 (f : Space N → ℝ) (y : Space N) (a : ℝ) (v : Space N) :
    fderivInProof (fun z => f z + a) y v = fderivInProof f y v := by
  have h : fderiv ℝ (fun z => f z + a) = fderiv ℝ f := funext fun x => fderiv_add_const a
  simp only [fderivInProof, h]

private def innerToLp (y z : Space N) : ℝ :=
  1 - ‖inner ℂ (toLp 2 y) (toLp 2 z)‖ ^ 2 / (‖toLp 2 z‖ ^ 2 * ‖toLp 2 y‖ ^ 2)

private lemma detIdentityEqToLp (z : Space N) : detIdentity z = ‖toLp 2 z‖ ^ 2 := by
  simp [detIdentity, EuclideanSpace.norm_sq_eq]

private lemma normIdentity_3 (c : ℂ) (z : Space N) : detIdentity (c • z) = ‖c‖ ^ 2 * detIdentity z := by
  simp [detIdentity, mul_pow, Finset.mul_sum]

private lemma hcPowNeZeroEq (y z : Space N) {c : ℂ} (hc : c ≠ 0) : innerToLp y (c • z) = innerToLp y z := by
  have hc' : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hc)
  simp only [innerToLp, toLp_smul, inner_smul_right, norm_smul, norm_mul, mul_pow, mul_assoc]
  rw [mul_div_mul_left _ _ hc']

private lemma valueEqZero_741 {y : Space N} (hy : y ≠ 0) : innerToLp y y = 0 := by
  have hY : toLp 2 y ≠ 0 := by simpa using hy
  have h : ‖toLp 2 y‖ ≠ 0 := norm_ne_zero_iff.2 hY
  have hn : ‖inner ℂ (toLp 2 y) (toLp 2 y)‖ = ‖toLp 2 y‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  rw [innerToLp, hn, show (‖toLp 2 y‖ ^ 2) ^ 2 = ‖toLp 2 y‖ ^ 2 * ‖toLp 2 y‖ ^ 2 by ring,
    div_self (mul_ne_zero (pow_ne_zero 2 h) (pow_ne_zero 2 h)), sub_self]

private lemma valueNonneg_184 (y z : Space N) : 0 ≤ innerToLp y z := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (toLp 2 y) (toLp 2 z)
  have h2 : ‖inner ℂ (toLp 2 y) (toLp 2 z)‖ ^ 2 ≤ ‖toLp 2 z‖ ^ 2 * ‖toLp 2 y‖ ^ 2 := by
    rw [← mul_pow, mul_comm]; exact pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [innerToLp, sub_nonneg]
  exact div_le_one_of_le₀ h2 (by positivity)

private lemma contDiffOnInProof_8 (y : Space N) : ContDiffOn ℝ ∞ (innerToLp y) {0}ᶜ := by
  by_cases hy : y = 0
  · subst hy
    have h0 : innerToLp (0 : Space N) = fun _ => 1 := by funext z; simp [innerToLp]
    rw [h0]
    exact contDiffOn_const
  have hY : ‖toLp 2 y‖ ≠ 0 := norm_ne_zero_iff.2 (by simpa using hy)
  have h1 : ContDiff ℝ ∞ (fun z : Space N => toLp 2 z) := PiLp.contDiff_toLp
  have h2 : ContDiff ℝ ∞ (fun z : Space N => inner ℂ (toLp 2 y) (toLp 2 z)) := contDiff_const.inner ℂ h1
  have h3 : ContDiff ℝ ∞ (fun z : Space N => ‖inner ℂ (toLp 2 y) (toLp 2 z)‖ ^ 2) := (contDiff_norm_sq ℂ).comp h2
  have h4 : ContDiff ℝ ∞ (fun z : Space N => ‖toLp 2 z‖ ^ 2 * ‖toLp 2 y‖ ^ 2) :=
    ((contDiff_norm_sq ℂ).comp h1).mul contDiff_const
  refine contDiffOn_const.sub (h3.contDiffOn.div h4.contDiffOn fun z hz => ?_)
  have hZImpl : ‖toLp 2 z‖ ≠ 0 := norm_ne_zero_iff.2 (by simpa using hz)
  positivity

private lemma cNeDetIdentity {y z : Space N} (hy : y ≠ 0) (hz : innerToLp y z ≤ 1 / 2) :
    ∃ c : ℂ, c ≠ 0 ∧ ‖c • z - y‖ ^ 2 ≤ 2 * detIdentity y * innerToLp y z := by
  set Y : EuclideanSpace ℂ (Fin N) := toLp 2 y with hAlgebraMapEqAeval
  set Z : EuclideanSpace ℂ (Fin N) := toLp 2 z with spaceInProof_38
  set p := inner ℂ Y Z with hSpanIdentity
  have hY : 0 < ‖Y‖ := norm_pos_iff.2 (by simpa [hAlgebraMapEqAeval] using hy)
  have hq : 1 / 2 ≤ ‖p‖ ^ 2 / (‖Z‖ ^ 2 * ‖Y‖ ^ 2) := by
    simp only [innerToLp] at hz; linarith
  have hZImpl : 0 < ‖Z‖ := by
    rcases (norm_nonneg Z).lt_or_eq with h | h
    · exact h
    · rw [← h] at hq; simp at hq; linarith
  have hP : 0 < ‖p‖ := by
    rcases (norm_nonneg p).lt_or_eq with h | h
    · exact h
    · rw [← h] at hq; simp at hq; linarith
  have hp : p ≠ 0 := norm_pos_iff.1 hP
  set c : ℂ := ((‖Y‖ ^ 2 : ℝ) : ℂ) / p with hCEqAdd
  have hc : c ≠ 0 := div_ne_zero (by exact_mod_cast (pow_pos hY 2).ne') hp
  refine ⟨c, hc, ?_⟩
  have hsup : ‖c • z - y‖ ≤ ‖c • Z - Y‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    have := PiLp.norm_apply_le (c • Z - Y) i
    simpa [hAlgebraMapEqAeval, spaceInProof_38] using this
  have hFinrankIdentity_18 : ‖c‖ = ‖Y‖ ^ 2 / ‖p‖ := by
    rw [hCEqAdd, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hY 2)]
  have hinner : RCLike.re (inner ℂ (c • Z) Y) = ‖Y‖ ^ 2 := by
    rw [inner_smul_left, ← inner_conj_symm, ← map_mul, hCEqAdd, div_mul_cancel₀ _ hp]
    norm_cast
  have hexpImpl : ‖c • Z - Y‖ ^ 2 = ‖Y‖ ^ 2 * ‖Y‖ ^ 2 * ‖Z‖ ^ 2 / ‖p‖ ^ 2 - ‖Y‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, hinner, norm_smul, hFinrankIdentity_18]
    field_simp
    ring
  have hContDiffEqContDiffId : detIdentity y = ‖Y‖ ^ 2 := detIdentityEqToLp y
  rw [hContDiffEqContDiffId]
  set q := ‖p‖ ^ 2 / (‖Z‖ ^ 2 * ‖Y‖ ^ 2) with rangePolynomial_2
  have hs : innerToLp y z = 1 - q := rfl
  have hq1Impl : q ≤ 1 := by linarith [valueNonneg_184 y z]
  have hCastPosIdentity : 0 < q := by linarith
  have hkeyImpl : ‖Y‖ ^ 2 * ‖Y‖ ^ 2 * ‖Z‖ ^ 2 / ‖p‖ ^ 2 - ‖Y‖ ^ 2 = ‖Y‖ ^ 2 * (1 - q) / q := by
    rw [rangePolynomial_2]
    field_simp
  have hmainImpl : ‖Y‖ ^ 2 * (1 - q) / q ≤ 2 * ‖Y‖ ^ 2 * (1 - q) := by
    rw [div_le_iff₀ hCastPosIdentity]
    have h1 : 0 ≤ ‖Y‖ ^ 2 * (1 - q) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  calc ‖c • z - y‖ ^ 2 ≤ ‖c • Z - Y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsup 2
    _ = _ := hexpImpl
    _ = _ := hkeyImpl
    _ ≤ _ := hmainImpl
    _ = _ := by rw [hs]

private lemma ptsGt_2 (hSup : PtsCondition_3) (hMin : SpacePtsCondition_2) (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (hn : 0 < n)
    {ι : Type} (s : Finset ι) (φ : ι → Space N → ℝ) : (∀ i ∈ s, C.PtsCondition_2 δ (φ i)) →
    ∀ η > 0, ∃ χ, C.PtsCondition_2 δ χ ∧ ∀ i ∈ s, ∀ z ∈ C.pts, χ z ≤ φ i z + η := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _ η _
    obtain ⟨c, hc⟩ := (hSup N n C δ hn).1
    exact ⟨_, hc, by simp⟩
  | insert a s ha ih =>
    intro hφ η hη
    obtain ⟨χ₀, hχ₀, hle⟩ := ih (fun i hi => hφ i (Finset.mem_insert_of_mem hi)) (η / 2) (half_pos hη)
    have ha' := hφ a (Finset.mem_insert_self a s)
    obtain ⟨χ, hχ, hOpens⟩ :=
      hMin N n C δ χ₀ (φ a) (η / 2) hn (half_pos hη) hχ₀ ha'.1 fun z hz _ => ha'.2 z hz
    refine ⟨χ, hχ, fun i hi z hz => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · linarith [(hOpens z hz).2]
    · linarith [(hOpens z hz).1, hle i hi z hz]

private lemma arithmeticPos_2 {z : Space N} (hz : z ≠ 0) : 0 < detIdentity z := by
  rw [detIdentityEqToLp]
  have : toLp 2 z ≠ 0 := by simpa using hz
  positivity

theorem formHeightPts : PtsConditionCondition_4 := by
  intro _ fderivInProof_19 hclosedInProof_3 formHeightImpl hSup hMin N n C δ ψ y hn hψ hy hlowImpl
  have hyp : y ∈ C.pts := by
    obtain ⟨_, hF, -⟩ := hy
    exact hF.1
  have hy0 : y ≠ 0 := hyp.1
  have evalEqNatDegree : ∀ z ∈ C.pts, ∀ c : ℂ, c ≠ 0 → c • z ∈ C.pts := fun z hz c hc =>
    (((hclosedInProof_3 N n C.toCone).2.2 z hz).1 c hc).1
  have hopen : ∀ z : Space N, z ≠ 0 → ({0}ᶜ : Set (Space N)) ∈ 𝓝 z := fun z hz =>
    isOpen_compl_singleton.mem_nhds hz
  obtain ⟨specCommRingCat_9, hValueNonneg_4, hloc⟩ := (hSup N n C δ hn).2.2.2 ψ hψ {y} (Set.singleton_subset_iff.2 hyp)
    isCompact_singleton fun z hz => by rw [Set.mem_singleton_iff.1 hz]; exact hy
  rw [nhdsSet_singleton, Metric.eventually_nhds_iff] at hloc
  obtain ⟨ρ₁, hSizeLePow, hloc⟩ := hloc
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlowImpl
  obtain ⟨ρ₂, hSizeLePow_2, hlowImpl⟩ := hlowImpl
  set ρ := min ρ₁ ρ₂ with hρ
  have hDominantModulusEqLtOfLeOfNe : 0 < ρ := lt_min hSizeLePow hSizeLePow_2
  have hny : 0 < detIdentity y := arithmeticPos_2 hy0
  set r₂ := min (1 / 2) (ρ ^ 2 / (4 * detIdentity y)) with hr₂
  have hLtMinIdentity_7 : 0 < r₂ := lt_min (by norm_num) (by positivity)
  have hMinLeLeftIdentity_5 : r₂ ≤ 1 / 2 := min_le_left _ _
  set r₁ := r₂ / 2 with hr₁
  have hToLp_2 : 0 < r₁ := by positivity
  have valuationAlgebraMap_5 : ∀ z ∈ C.pts, innerToLp y z ≤ r₂ → ∃ c : ℂ, c ≠ 0 ∧ c • z ∈ C.pts ∧ dist (c • z) y < ρ := by
    intro z hz hgzImpl
    obtain ⟨c, hc, hle⟩ := cNeDetIdentity hy0 (hgzImpl.trans hMinLeLeftIdentity_5)
    refine ⟨c, hc, evalEqNatDegree z hz c hc, ?_⟩
    rw [dist_eq_norm]
    have h1 : 2 * detIdentity y * innerToLp y z ≤ ρ ^ 2 / 2 := by
      calc 2 * detIdentity y * innerToLp y z ≤ 2 * detIdentity y * (ρ ^ 2 / (4 * detIdentity y)) := by
            gcongr; exact hgzImpl.trans (min_le_right _ _)
        _ = ρ ^ 2 / 2 := by field_simp; ring
    nlinarith [norm_nonneg (c • z - y)]
  have hToLp : ContDiffOnCondition (innerToLp y) := ⟨contDiffOnInProof_8 y, fun c z hc => hcPowNeZeroEq y z hc⟩
  obtain ⟨factorialBoundIdentity, hbg⟩ := (formHeightImpl N n C δ _ hToLp).2.1
  set σ := specCommRingCat_9 / (|factorialBoundIdentity| + 1) with hRoots_5
  have hσ : 0 < σ := by positivity
  have hBBound_11 : σ ≤ specCommRingCat_9 := div_le_self hValueNonneg_4.le (by linarith [abs_nonneg factorialBoundIdentity])
  have hMulEqBy_116 : σ * |factorialBoundIdentity| ≤ specCommRingCat_9 := by
    rw [hRoots_5, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg factorialBoundIdentity]
  set ε := σ * r₁ / 8 with univErase_21
  have hε : 0 < ε := by positivity
  obtain ⟨K, hLogIdentity_4⟩ : ∃ K : Set (Space N), K = {z ∈ C.pts | detIdentity z = 1} ∩ innerToLp y ⁻¹' Icc r₁ r₂ :=
    ⟨_, rfl⟩
  have hK : IsCompact K := by
    have hK0 : IsCompact {z ∈ C.pts | detIdentity z = 1} := (hclosedInProof_3 N n C.toCone).1
    have hsub : {z ∈ C.pts | detIdentity z = 1} ⊆ {0}ᶜ := fun z hz => hz.1.1
    have hclImpl : IsClosed K := hLogIdentity_4 ▸
      ((contDiffOnInProof_8 y).continuousOn.mono hsub).preimage_isClosed_of_isClosed hK0.isClosed isClosed_Icc
    exact hK0.of_isClosed_subset hclImpl (hLogIdentity_4 ▸ inter_subset_left)
  have hcov : ∀ z ∈ K, ∃ φ, C.PtsCondition_2 δ φ ∧ φ z < ψ z + ε := by
    intro z hz
    rw [hLogIdentity_4] at hz
    obtain ⟨c, hc, hcz, hdist⟩ := valuationAlgebraMap_5 z hz.1.1 hz.2.2
    obtain ⟨φ, hφ, hlt⟩ := hlowImpl (hdist.trans_le (min_le_right _ _)) hcz ε hε
    refine ⟨φ, hφ, ?_⟩
    rwa [hφ.1.2 c z hc, hψ.2 c z hc] at hlt
  choose! Φ hΦ toLpInProof_2 using hcov
  obtain ⟨t, htKImpl, hAevalGt_2⟩ := hK.elim_nhds_subcover (fun z => {w | Φ z w < ψ w + ε}) fun z hz => by
    have hz0Impl : z ≠ 0 := by rw [hLogIdentity_4] at hz; exact hz.1.1.1
    have h1 : ContinuousAt (Φ z) z := (hΦ z hz).1.1.continuousOn.continuousAt (hopen z hz0Impl)
    have h2 : ContinuousAt ψ z := hψ.1.continuousOn.continuousAt (hopen z hz0Impl)
    exact h1.eventually_lt (h2.add continuousAt_const) (toLpInProof_2 z hz)
  obtain ⟨χ, hχ, hOpens⟩ := ptsGt_2 hSup hMin C δ hn t Φ (fun i hi => hΦ i (htKImpl i hi)) ε hε
  have hLogCard_3 : ∀ z ∈ C.pts, r₁ ≤ innerToLp y z → innerToLp y z ≤ r₂ → χ z < ψ z + 2 * ε := by
    intro z hz h1 h2
    have hn0Impl : 0 < detIdentity z := arithmeticPos_2 hz.1
    have hs : 0 < Real.sqrt (detIdentity z) := Real.sqrt_pos.2 hn0Impl
    obtain ⟨c, hCEqAdd⟩ : ∃ c : ℂ, c = (((Real.sqrt (detIdentity z))⁻¹ : ℝ) : ℂ) := ⟨_, rfl⟩
    have hc : c ≠ 0 := by rw [hCEqAdd]; exact_mod_cast (inv_pos.2 hs).ne'
    have hcz : c • z ∈ K := by
      rw [hLogIdentity_4]
      refine ⟨⟨evalEqNatDegree z hz c hc, ?_⟩, ?_⟩
      · rw [normIdentity_3, hCEqAdd, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs), inv_pow,
          Real.sq_sqrt hn0Impl.le, inv_mul_cancel₀ hn0Impl.ne']
      · show innerToLp y (c • z) ∈ Icc r₁ r₂
        rw [hcPowNeZeroEq y z hc]
        exact ⟨h1, h2⟩
    obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 (hAevalGt_2 hcz)
    have h3 := hOpens i hi (c • z) (evalEqNatDegree z hz c hc)
    have h4 : Φ i (c • z) < ψ (c • z) + ε := hwi
    rw [hχ.1.2 c z hc] at h3
    rw [hψ.2 c z hc] at h4
    linarith
  obtain ⟨hNormLeB, hBEqIsLocalization⟩ := (formHeightImpl N n C δ ψ hψ).2.1
  obtain ⟨hFormHeight_2, hFormHeight⟩ := (formHeightImpl N n C δ χ hχ.1).2.1
  set M := |hNormLeB| + |hFormHeight_2| + 4 * ε + ε + 1 with hM
  have hM0Impl : 0 ≤ M := by positivity
  obtain ⟨maxMin_6, hMaxMinSpace⟩ : ∃ f : Space N → ℝ, f = fun z => Real.smoothTransition ((innerToLp y z - r₁) / (r₂ - r₁)) :=
    ⟨_, rfl⟩
  have hContDiffOnIdentity_2 : ContDiffOn ℝ ∞ maxMin_6 {0}ᶜ := hMaxMinSpace ▸
    Real.smoothTransition.contDiff.comp_contDiffOn (((contDiffOnInProof_8 y).sub contDiffOn_const).div_const _)
  have hSmoothTransitionIdentity : ∀ z, 0 ≤ maxMin_6 z := fun z => by rw [hMaxMinSpace]; exact Real.smoothTransition.nonneg _
  have hr : 0 < r₂ - r₁ := by rw [hr₁]; linarith
  obtain ⟨ψ', hSpaceMaxMin⟩ : ∃ f : Space N → ℝ, f = fun z => ψ z + σ * innerToLp y z + M * maxMin_6 z - 4 * ε := ⟨_, rfl⟩
  have hByIdentity_192 : ContDiffOnCondition ψ' := by
    refine ⟨hSpaceMaxMin ▸ ((hψ.1.add (contDiffOn_const.mul (contDiffOnInProof_8 y))).add
      (contDiffOn_const.mul hContDiffOnIdentity_2)).sub contDiffOn_const, fun c z hc => ?_⟩
    rw [hSpaceMaxMin, hMaxMinSpace]
    simp only [hψ.2 c z hc, hcPowNeZeroEq y z hc]
  have hcondImpl : ∀ z ∈ C.pts, ψ' z ≤ χ z + ε → C.SpaceConsCondition δ ψ' z := by
    intro z hz hle
    have hg0 := valueNonneg_184 y z
    rcases lt_or_ge (innerToLp y z) r₁ with h1 | h1
    · obtain ⟨c, hc, hcz, hdist⟩ := valuationAlgebraMap_5 z hz (h1.le.trans (by rw [hr₁]; linarith))
      have hw0 : c • z ≠ 0 := hcz.1
      have hEvalEqZero : innerToLp y (c • z) < r₁ := by rw [hcPowNeZeroEq y z hc]; exact h1
      have hlowerImpl : ψ (c • z) - specCommRingCat_9 ≤ ψ' (c • z) := by
        rw [hSpaceMaxMin]
        simp only
        have h2 := mul_nonneg hσ.le (valueNonneg_184 y (c • z))
        have h3 := mul_nonneg hM0Impl (hSmoothTransitionIdentity (c • z))
        have h4 : 4 * ε ≤ specCommRingCat_9 := by
          rw [univErase_21, hr₁]
          nlinarith
        linarith
      have logHeightLeFinrank : ψ' =ᶠ[𝓝 (c • z)] fun u => (ψ u + σ * innerToLp y u) + -(4 * ε) := by
        have hcont : ContinuousAt (innerToLp y) (c • z) :=
          (contDiffOnInProof_8 y).continuousOn.continuousAt (hopen _ hw0)
        filter_upwards [hcont.eventually_lt continuousAt_const hEvalEqZero] with u hu
        have h2 : maxMin_6 u = 0 := by
          rw [hMaxMinSpace]
          exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)
        rw [hSpaceMaxMin]
        simp only [h2]
        ring
      have hContDiffAtIdentity_2 : ContDiffAt ℝ 2 ψ (c • z) := (hψ.1.contDiffAt (hopen _ hw0)).of_le (WithTop.coe_le_coe.2 le_top)
      have hg2 : ContDiffAt ℝ 2 (innerToLp y) (c • z) :=
        ((contDiffOnInProof_8 y).contDiffAt (hopen _ hw0)).of_le (WithTop.coe_le_coe.2 le_top)
      have hBallMembership_4 : ∀ V, C.EqnCondition (c • z) V →
          fderivInProof ψ' (c • z) V ≤ fderivInProof ψ (c • z) V + specCommRingCat_9 * measurableEqCons (c • z) V := by
        intro V _
        rw [unfoldFderivEq logHeightLeFinrank, fderivIdentity_8,
          addIdentity_29 hContDiffAtIdentity_2 (g := fun u => σ * innerToLp y u) (contDiffAt_const.mul hg2), mulIdentity_61 hg2]
        have hF := (((fderivInProof_19 N 0).2 (c • z) hw0).2 V).2.1
        have hb := ((hbg (c • z) hcz).2 V).2.1
        have h5 : fderivInProof (innerToLp y) (c • z) V ≤ |factorialBoundIdentity| * measurableEqCons (c • z) V :=
          (le_abs_self _).trans (hb.trans (mul_le_mul_of_nonneg_right (le_abs_self factorialBoundIdentity) hF))
        have h6Impl : σ * fderivInProof (innerToLp y) (c • z) V ≤ specCommRingCat_9 * measurableEqCons (c • z) V :=
          calc _ ≤ σ * (|factorialBoundIdentity| * measurableEqCons (c • z) V) := mul_le_mul_of_nonneg_left h5 hσ.le
            _ = (σ * |factorialBoundIdentity|) * measurableEqCons (c • z) V := by ring
            _ ≤ specCommRingCat_9 * measurableEqCons (c • z) V := mul_le_mul_of_nonneg_right hMulEqBy_116 hF
        linarith
      have hw := hloc (hdist.trans_le (min_le_left _ _)) hcz ψ' hlowerImpl hBallMembership_4
      have h2 := ((hSup N n C δ hn).2.2.1 ψ' hByIdentity_192 (c • z) hcz).1 c⁻¹ (inv_ne_zero hc) hw
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h2
    · exfalso
      rw [hSpaceMaxMin] at hle
      simp only at hle
      rcases le_or_gt (innerToLp y z) r₂ with h2 | h2
      · have h3 := hLogCard_3 z hz h1 h2
        have h4 : σ * r₁ ≤ σ * innerToLp y z := mul_le_mul_of_nonneg_left h1 hσ.le
        have h5 := mul_nonneg hM0Impl (hSmoothTransitionIdentity z)
        linarith
      · have h3 : maxMin_6 z = 1 := by
          rw [hMaxMinSpace]
          exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ hr).2 (by linarith))
        rw [h3] at hle
        have h4 := (hBEqIsLocalization z hz).1
        have h5 := (hFormHeight z hz).1
        have h6Impl := mul_nonneg hσ.le hg0
        have h7 := neg_abs_le (ψ z)
        have h8Impl := le_abs_self (χ z)
        have h9Impl := le_abs_self hNormLeB
        have h10Impl := le_abs_self hFormHeight_2
        have h11Impl := abs_le.1 h4
        have h12 := abs_le.1 h5
        linarith [h11Impl.1, h12.2]
  obtain ⟨χ', hχ', hHcond⟩ := hMin N n C δ χ ψ' ε hn hε hχ hByIdentity_192 hcondImpl
  refine ⟨χ', hχ', ?_⟩
  have h1 := (hHcond y hyp).2
  have hgy : innerToLp y y = 0 := valueEqZero_741 hy0
  have hsy : maxMin_6 y = 0 := by
    rw [hMaxMinSpace]
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)
  rw [hSpaceMaxMin] at h1
  simp only [hgy, hsy] at h1
  linarith

end Arithmetic.Hyperbolic
