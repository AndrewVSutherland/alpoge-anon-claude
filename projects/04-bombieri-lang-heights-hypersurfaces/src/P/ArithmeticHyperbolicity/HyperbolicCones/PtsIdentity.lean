import P.ArithmeticHyperbolicity.HyperbolicCones.Regular
import P.ArithmeticHyperbolicity.HyperbolicCones.MvPolynomialIdentity

noncomputable section

open Metric Set Filter Topology

namespace Arithmetic.Hyperbolic.ModelLeadCondition

variable {N n : ℕ}

private lemma surjectiveMatrix_2 {k : ℕ} (g : Fin k → Space N)
    (hg : LinearIndependent ℂ g) : Function.Surjective (Matrix.of g).mulVecLin := by
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  have h := Matrix.rank_eq_finrank_span_row (Matrix.of g)
  unfold Matrix.rank at h
  rw [h, Module.finrank_fin_fun]
  exact (finrank_span_eq_card hg).trans (Fintype.card_fin k)

private lemma hasStrictFDerivAtGtMvPolynomial_2 {k : ℕ} (P : Fin k → MvPolynomial (Fin N) ℂ) (y : Space N) :
    HasStrictFDerivAt (fun z : Space N => fun a => MvPolynomial.eval z (P a))
      (LinearMap.toContinuousLinearMap (Matrix.of fun a => evalLeUniv (P a) y).mulVecLin) y := by
  rw [hasStrictFDerivAt_pi']
  intro a
  obtain ⟨L, hL, basisInProof_18⟩ := EvalContinuousLinearMapHasStrictTheory.evalGt_7 (P a) y
  convert hL using 1
  ext v
  simp [basisInProof_18, Matrix.mulVec]

private lemma eqnConditionFderiv (C : Cone N n) (χ : Space n → Space N) (t₀ : Space n)
    (hfr : C.OrthonormalCondition (χ t₀) (spaceInProof χ t₀)) (dt : Space n) : C.EqnCondition (χ t₀) (fderiv ℂ χ t₀ dt) := by
  intro j
  have hdt : dt = ∑ i, dt i • tendstoGtAtTop_3 i := by
    ext l
    simp [tendstoGtAtTop_3, Pi.single_apply]
  rw [hdt, map_sum, dotProduct_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := hfr.2.1 i.succ j
  simp only [spaceInProof, Fin.cons_succ] at this
  rw [map_smul, dotProduct_smul, this, smul_zero]

theorem ptsIdentity_6 (C : Cone N n) (χ : Space n → Space N) (t₀ : Space n) (hχ : AnalyticAt ℂ χ t₀)
    (hF : ∀ᶠ t in 𝓝 t₀, C.OrthonormalCondition (χ t) (spaceInProof χ t)) :
    ∀ W ∈ 𝓝 t₀, ∀ᶠ z in 𝓝[C.pts] χ t₀, ∃ t ∈ W, ∃ c : ℂ, z = c • χ t := by
  intro W hW
  have hfr : C.OrthonormalCondition (χ t₀) (spaceInProof χ t₀) := hF.self_of_nhds
  have hy : χ t₀ ∈ C.pts := hfr.1
  obtain ⟨μ, hμ, -⟩ := C.smooth (χ t₀) hy.1 hy.2
  let G : Matrix (Fin C.naturalInProof_8) (Fin N) ℂ := Matrix.of fun a => evalLeUniv (C.eqn (μ a)) (χ t₀)
  let F : Space N → Space C.naturalInProof_8 := fun z a => MvPolynomial.eval z (C.eqn (μ a))
  have finiteDimensionalInProof_43 : HasStrictFDerivAt F (LinearMap.toContinuousLinearMap G.mulVecLin) (χ t₀) :=
    hasStrictFDerivAtGtMvPolynomial_2 _ _
  obtain ⟨U, hU⟩ := G.mulVecLin.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (surjectiveMatrix_2 _ hμ))
  have hGU : ∀ w, G.mulVec (U w) = w := fun w => LinearMap.congr_fun hU w
  have hMulVecIdentity_4 : ∀ v, C.EqnCondition (χ t₀) v → G.mulVec v = 0 := fun v hvImpl => funext fun a => hvImpl (μ a)
  have hytImpl : C.EqnCondition (χ t₀) (χ t₀) := by simpa [spaceInProof] using hfr.2.1 0
  have hdt : ∀ dt : Space n, fderiv ℂ χ t₀ dt = ∑ i, dt i • fderiv ℂ χ t₀ (tendstoGtAtTop_3 i) := by
    intro dt
    conv_lhs => rw [show dt = ∑ i, dt i • tendstoGtAtTop_3 i by ext l; simp [tendstoGtAtTop_3, Pi.single_apply]]
    simp [map_sum, map_smul]
  let E := ℂ × Space n × Space C.naturalInProof_8
  let linearMapToContinuousLinearMap_6 : E →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ (Space n × Space C.naturalInProof_8)
  let spaceInProof_36 : E →L[ℂ] Space n :=
    (ContinuousLinearMap.fst ℂ (Space n) (Space C.naturalInProof_8)).comp (ContinuousLinearMap.snd ℂ ℂ _)
  let spaceInProof_37 : E →L[ℂ] Space C.naturalInProof_8 :=
    (ContinuousLinearMap.snd ℂ (Space n) (Space C.naturalInProof_8)).comp (ContinuousLinearMap.snd ℂ ℂ _)
  let U' : Space C.naturalInProof_8 →L[ℂ] Space N := LinearMap.toContinuousLinearMap U
  let Θ : E → Space N := fun p => p.1 • χ p.2.1 + U' p.2.2
  let p₀ : E := (1, t₀, 0)
  let carrierInProof : E →L[ℂ] Space N := (fderiv ℂ χ t₀).comp spaceInProof_36 + linearMapToContinuousLinearMap_6.smulRight (χ t₀) + U'.comp spaceInProof_37
  have hΘ : HasStrictFDerivAt Θ carrierInProof p₀ := by
    have h2 : HasStrictFDerivAt (fun p : E => χ p.2.1) ((fderiv ℂ χ t₀).comp spaceInProof_36) p₀ :=
      hχ.hasStrictFDerivAt.comp p₀ spaceInProof_36.hasStrictFDerivAt
    have h3 : HasStrictFDerivAt Θ
        (linearMapToContinuousLinearMap_6 p₀ • (fderiv ℂ χ t₀).comp spaceInProof_36 + linearMapToContinuousLinearMap_6.smulRight (χ p₀.2.1) + U'.comp spaceInProof_37) p₀ :=
      (linearMapToContinuousLinearMap_6.hasStrictFDerivAt.fun_smul h2).add (U'.comp spaceInProof_37).hasStrictFDerivAt
    refine h3.congr_fderiv ?_
    rw [show linearMapToContinuousLinearMap_6 p₀ = 1 from rfl, one_smul]
  have hValuePos_47 : ∀ supportEqUpdate dt mulIdentity_9, carrierInProof (supportEqUpdate, dt, mulIdentity_9) = fderiv ℂ χ t₀ dt + supportEqUpdate • χ t₀ + U mulIdentity_9 := by
    intro supportEqUpdate dt mulIdentity_9
    simp only [carrierInProof, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply]
    rfl
  have hMulVecEqMulIdentity : ∀ supportEqUpdate dt mulIdentity_9, G.mulVec (carrierInProof (supportEqUpdate, dt, mulIdentity_9)) = mulIdentity_9 := by
    intro supportEqUpdate dt mulIdentity_9
    rw [hValuePos_47, Matrix.mulVec_add, Matrix.mulVec_add, hMulVecIdentity_4 _ (eqnConditionFderiv C χ t₀ hfr dt),
      Matrix.mulVec_smul, hMulVecIdentity_4 _ hytImpl, hGU]
    simp
  have hinj : Function.Injective carrierInProof := by
    refine (injective_iff_map_eq_zero carrierInProof).2 ?_
    rintro ⟨supportEqUpdate, dt, mulIdentity_9⟩ h
    have hw : mulIdentity_9 = 0 := by rw [← hMulVecEqMulIdentity supportEqUpdate dt mulIdentity_9, h, Matrix.mulVec_zero]
    subst hw
    rw [hValuePos_47, map_zero, add_zero, hdt] at h
    have hsum : ∑ i, (Fin.cons supportEqUpdate dt : Fin (n + 1) → ℂ) i • spaceInProof χ t₀ i = 0 := by
      rw [Fin.sum_univ_succ]
      simpa [spaceInProof, add_comm] using h
    have hz := Fintype.linearIndependent_iff.1 hfr.2.2 _ hsum
    have hc : supportEqUpdate = 0 := by simpa using hz 0
    have ht : dt = 0 := funext fun i => by simpa using hz i.succ
    subst hc
    subst ht
    rfl
  have hdim : Module.finrank ℂ E = Module.finrank ℂ (Space N) := by
    have := C.dim
    simp only [E, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
    omega
  let e : E ≃L[ℂ] Space N :=
    (LinearMap.linearEquivOfInjective (carrierInProof : E →ₗ[ℂ] Space N) hinj hdim).toContinuousLinearEquiv
  have hHasStrictFDerivAtEqCongrFderiv : HasStrictFDerivAt Θ (e : E →L[ℂ] Space N) p₀ := hΘ.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  have hHasStrictFDerivAt_3 : Θ p₀ = χ t₀ := by simp [Θ, p₀]
  have hmapImpl : map Θ (𝓝 p₀) = 𝓝 (χ t₀) := hHasStrictFDerivAt_3 ▸ hHasStrictFDerivAtEqCongrFderiv.map_nhds_eq_of_equiv
  let Λ : E → E := fun p => (p.1, p.2.1, F (Θ p))
  have hΛ : HasStrictFDerivAt Λ ((ContinuousLinearEquiv.refl ℂ E : E ≃L[ℂ] E) : E →L[ℂ] E) p₀ := by
    have hHasStrictFDerivAtEqBy : HasStrictFDerivAt F (LinearMap.toContinuousLinearMap G.mulVecLin) (Θ p₀) := by
      rw [hHasStrictFDerivAt_3]; exact finiteDimensionalInProof_43
    have h := linearMapToContinuousLinearMap_6.hasStrictFDerivAt.prodMk (spaceInProof_36.hasStrictFDerivAt.prodMk (hHasStrictFDerivAtEqBy.comp p₀ hΘ))
    refine h.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨supportEqUpdate, dt, mulIdentity_9⟩ => ?_
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, hMulVecEqMulIdentity]
    rfl
  let P := hΛ.toOpenPartialHomeomorph Λ
  have hsrc : P.source ∈ 𝓝 p₀ := P.open_source.mem_nhds hΛ.mem_toOpenPartialHomeomorph_source
  have htend : Tendsto (fun p : E => p.2.1) (𝓝 p₀) (𝓝 t₀) := spaceInProof_36.continuous.tendsto p₀
  have hgood : ∀ᶠ p in 𝓝 p₀, p ∈ P.source ∧ p.2.1 ∈ W ∧ χ p.2.1 ∈ C.pts :=
    (Filter.eventually_of_mem hsrc fun _ h => h).and
      (htend.eventually ((Filter.eventually_of_mem hW fun _ h => h).and (hF.mono fun _ h => h.1)))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hgood
  have himgImpl : Θ '' ball p₀ ε ∈ 𝓝 (χ t₀) := hmapImpl ▸ image_mem_map (ball_mem_nhds p₀ hε)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [himgImpl] with z hz hzC
  obtain ⟨⟨c, t, w⟩, hp, rfl⟩ := hz
  have hp' : ((c, t, 0) : E) ∈ ball p₀ ε := by
    rw [mem_ball] at hp ⊢
    refine lt_of_le_of_lt ?_ hp
    simp only [Prod.dist_eq, dist_self, p₀]
    exact max_le_max le_rfl (max_le_max le_rfl dist_nonneg)
  obtain ⟨hs, htWImpl, hValueEqZero_37⟩ := hball hp
  obtain ⟨hs', -, -⟩ := hball hp'
  have hHasStrictFDerivAt_2 : Λ (c, t, w) = Λ (c, t, 0) := by
    have h1 : F (Θ (c, t, w)) = 0 := funext fun a => hzC.2 (μ a)
    have h2 : F (Θ (c, t, 0)) = 0 := by
      funext a
      obtain ⟨d, hd⟩ := C.homogeneous (μ a)
      simp only [F, Θ, map_zero, add_zero]
      rw [EvalContinuousLinearMapHasStrictTheory.mvPolynomialIdentity_13 hd, hValueEqZero_37.2 (μ a), mul_zero]
      rfl
    simp only [Λ, h1, h2]
  have heq := P.injOn hs hs' hHasStrictFDerivAt_2
  have hw : w = 0 := congrArg (fun p : E => p.2.2) heq
  subst hw
  exact ⟨t, htWImpl, c, by simp [Θ]⟩

end Arithmetic.Hyperbolic.ModelLeadCondition
