import P.SiegelModularVarieties.TangentSpaceHeights.SymCond
import P.SiegelModularVarieties.ProductLieSubalgebras.ToCFinSumFinEquiv
import P.SiegelModularVarieties.TangentSpaceHeights.ArtinLSeries
set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.ThetaHeightBounds
open Matrix Complex Filter Topology SiegelModularVarieties OptimalSubvarieties
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym isTranscendenceBasisEqTrdeg)
open MvPolynomial (X aeval rename)
open SiegelOptimalBounds (ContainsSpecialLinearImpl E)
open OptimalSubvarieties.ThetaGaloisOrbits (symIdentity_12 distBoundIdentity_6 distBoundMembership)
open OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition

theorem subringFactorialDvdFactorial (l2Impl : TendstoFilterCondition) (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (withReducibleInProof_5 : SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition) (hValuationSubringGtPowerSeries : SequenceOfBlowupsCondition.IdealCondition) (ci : SequenceOfBlowupsCondition.AnalyticAtInjectiveCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (b1Impl : B1Impl) (submoduleInProof_8 : MBImpl)
    (good : SubringSubCondition_2) (cutExistsInjective : SubringMvPolynomialCondition_2) : SubringNumberFieldCondition_7 := by
  rintro g M lv r R finiteTypeEqSpec T₀ hT₀ c₀ hNeInProof v ⟨y, y1Impl, y0Impl, y2, hRLeY⟩
  have hMonoIdentity_36 : subringInProof 6 g M := ⟨lv.1, (Nat.factorial_dvd_factorial (SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (by norm_num) _)).trans lv.2⟩
  have valuationLtOne := (good g M hMonoIdentity_36).good
  have b := submoduleInProof_8 g r M _ _ valuationLtOne
  have U := MonoidSymTheory.aevalIdentity l2Impl j2Impl hValuationSubringGtPowerSeries prodEqMul maxLeMaxRightMap b1Impl b
  obtain ⟨𝓔, E1Impl, E2⟩ := cutExistsInjective g M hMonoIdentity_36 r R finiteTypeEqSpec (none, c₀ none)
  have one : 1 ≤ E 10 R := SiegelOptimalBounds.cardLeMinpoly 10 ((SiegelOptimalBounds.cardLeMinpoly 95 lv.1).trans finiteTypeEqSpec.1)
  have two : E 9 R ≤ E 10 R := SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (by norm_num) R
  generalize E 9 R = N' at E1Impl two
  generalize E 10 R = N at hRLeY one two
  clear lv hMonoIdentity_36 finiteTypeEqSpec
  obtain ⟨S, s1, s2⟩ := isSymmIdentity (fun o => log (OptimalSubvarieties.co M T₀ (none, c₀ none) / OptimalSubvarieties.co M T₀ (o, c₀ o)) / (2 * Real.pi * I))
    (by rw [div_self (hNeInProof none), log_one, zero_div])
  obtain ⟨T, eT⟩ : ∃ T, T = T₀ + distBound_6 g S := ⟨_, rfl⟩
  have hT : T ∈ detEqUniv g r := eT ▸ distBoundMembership hT₀ s1
  have aevalIff_5 : rankLeMinpoly T = rankLeMinpoly T₀ := eT ▸ distBoundIdentity_6 _ _
  have sqrtInProof_5 : ∀ o, valueNonpos T o = valueNonpos T₀ o := fun o => congrArg (· *ᵥ comapIffValuation_3 o) (by rw [eT]; ext i j; simp [zzImpl])
  have gam_2 : ∀ p : elimAddCases g r M, OptimalSubvarieties.co M T p = y 0 p * OptimalSubvarieties.co M T₀ (none, c₀ none) := fun ⟨o, c⟩ => by
    have a1 : OptimalSubvarieties.co M T (o, c) = OptimalSubvarieties.co M T₀ (o, c) * ex (atTopElim S o) := by
      rw [eT, ← distBoundIdentity_7, (differentiableOnGtBall hT₀ isSymm_zero rfl s1 1).2, addIdentity_11 hT₀.1, mul_assoc, ← ThetaGaloisAction.addEqMul]
      simp [valueNonpos, oneIdentity_25, zzImpl, atTopElim]
    rw [a1, s2, ex, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log (div_ne_zero (hNeInProof none) (hNeInProof o)), y0Impl]
    ring
  have u0 : ∀ o, y 0 (o, c₀ o) = 1 := fun o => by rw [y0Impl]; exact div_self (hNeInProof o)
  have n1 : ∀ o, OptimalSubvarieties.co M T (o, c₀ o) ≠ 0 := fun o => by rw [gam_2, u0, one_mul]; exact hNeInProof none
  have n0 := n1 none
  have ye : ∀ k, y 0 k = OptimalSubvarieties.co M T k / OptimalSubvarieties.co M T (none, c₀ none) := fun k => by
    rw [gam_2, gam_2, u0, one_mul, mul_div_cancel_right₀ _ (hNeInProof none)]
  have coeffEqSupport : ∀ p c, y 0 p = matrixIdentity_3 M (c₀ none) (rankLeMinpoly T₀) c → v p = 0 := fun p c e =>
    (hasDerivAt_pi.1 y2 p).unique ((hasDerivAt_const _ (matrixIdentity_3 M (c₀ none) (rankLeMinpoly T₀) c)).congr_of_eventuallyEq
      ((hRLeY (X (.inr p) - X (.inl (some c))) ((subringInProof_67 _ _).mono one) (by rw [← y0Impl]; simpa [sub_eq_zero] using e)).mono
        fun s h => by simpa [sub_eq_zero] using h))
  have cn : ∀ c, y 0 (none, c) = matrixIdentity_3 M (c₀ none) (rankLeMinpoly T₀) c := fun c => by
    rw [y0Impl, matrixIdentity_3, ← spanBoundIdentity hT₀.1, ← spanBoundIdentity hT₀.1]
  rw [← y0Impl] at hRLeY
  have hTMembership : sym (isTranscendenceBasisEqTrdeg T) = T := InrInlCondition.symIdentity_2 hT.1
  have v0 : isTranscendenceBasisEqTrdeg T ∈ {v : submoduleInProof_9 (g + r) | sym v ∈ detEqUniv g r} := show sym _ ∈ detEqUniv g r by rwa [hTMembership]
  have xa := analyticAt_pi_iff.1 y1Impl
  have on : MonoidSymTheory.subringInProof_3 {v : submoduleInProof_9 (g + r) | sym v ∈ detEqUniv g r} (fun v => OptimalSubvarieties.co M (sym v)) (none, c₀ none) (isTranscendenceBasisEqTrdeg T) (y 0) :=
    ⟨v0, by simpa only [hTMembership] using n0, funext fun k => by simp only [F.totalDegreeEqAeval, hTMembership, ye]⟩
  obtain ⟨ψ, natAddIdentity, natAddIdentity_2, natAddEqAppend⟩ := U.lift ci withReducibleInProof_5 on
  have castAddEqEval : ψ (y 0) = isTranscendenceBasisEqTrdeg T := on.2.2 ▸ natAddIdentity_2.self_of_nhds
  have ne : ∀ k, OptimalSubvarieties.co M T k ≠ 0 → ∀ᶠ s in 𝓝 0, y s k ≠ 0 := fun k hk =>
    (xa _).continuousAt.eventually_ne ((ye k).trans_ne (div_ne_zero hk n0))
  have off : ∀ᶠ s in 𝓝 0, subalgebraMvPolynomial (univFilter_2 g M) (y s) := by
    obtain ⟨⟨V, hV, a1⟩, -⟩ := b.off _ hT
    filter_upwards [V.eventually_all.2 fun c hc => ne _ (Finset.prod_ne_zero_iff.1 a1 c hc),
      eventually_all.2 fun o => ne _ (n1 o)] with s s1 s2
    exact ⟨⟨V, hV, Finset.prod_ne_zero_iff.2 s1⟩, fun o => ⟨c₀ o, s2 o⟩⟩
  have finrankIdentity_2 : ∀ (x : elimAddCases g r M → ℂ) (f : MvPolynomial (Option (elimAddCases g r M)) ℤ), aeval (Sum.elim (fun o : Option (toLexInProof g M) =>
      o.elim (ThetaGaloisOrbits.mvPolynomialInProof_7 M) (matrixIdentity_3 M (c₀ none) (rankLeMinpoly T₀))) x) (rename (fun o => o.elim (.inl none) .inr) f) =
      aeval (fun o : Option (elimAddCases g r M) => o.elim (ThetaGaloisOrbits.mvPolynomialInProof_7 M) x) f := fun x f => by
    rw [MvPolynomial.aeval_rename]
    congr 2
    funext o; cases o <;> rfl
  have aevalNeEval : ∀ᶠ s in 𝓝 0, ∀ f ∈ 𝓔, aeval (fun o : Option (elimAddCases g r M) => o.elim (ThetaGaloisOrbits.mvPolynomialInProof_7 M) (y s)) f = 0 :=
    𝓔.eventually_all.2 fun f hf => (hRLeY _ (subringInProof_5.mono (submoduleRename (E1Impl f hf).1 _) two)
      (by rw [finrankIdentity_2, funext ye]; exact (E1Impl f hf).2 T hT n0)).mono fun s h => (finrankIdentity_2 _ f).symm.trans h
  have natDegreeEqQ : ∀ᶠ s in 𝓝 0, MonoidSymTheory.subringInProof_3 {v : submoduleInProof_9 (g + r) | sym v ∈ detEqUniv g r} (fun v => OptimalSubvarieties.co M (sym v)) (none, c₀ none)
      (ψ (y s)) (y s) := by
    filter_upwards [off, aevalNeEval, y1Impl.continuousAt.eventually natAddEqAppend] with s s1 s2 s4Impl
    obtain ⟨τ, t1, t2, t3Impl⟩ := E2 (y s) s2 s1
    have := InrInlCondition.symIdentity_2 t1.1
    exact s4Impl ⟨isTranscendenceBasisEqTrdeg τ, show sym _ ∈ detEqUniv g r by rwa [this], by simpa only [this] using t2,
      funext fun k => by simpa only [F.totalDegreeEqAeval, this] using congrFun t3Impl k⟩
  obtain ⟨w, hw⟩ : ∃ w, HasDerivAt (fun s => ψ (y s)) w 0 := ⟨_, (natAddIdentity.comp y1Impl).differentiableAt.hasDerivAt⟩
  have ln : HasDerivAt (fun s : ℂ => isTranscendenceBasisEqTrdeg T + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add (isTranscendenceBasisEqTrdeg T)
  have sl : ∀ s : ℂ, sym (isTranscendenceBasisEqTrdeg T + s • w) = T + s • sym w := fun s =>
    ((InrInlCondition.submoduleInProof_100 _).map_add _ _).trans (congrArg₂ (· + ·) hTMembership ((InrInlCondition.submoduleInProof_100 _).map_smul _ _))
  have caImpl := analyticAt_pi_iff.1 (U.analyticAtGtPolynomial _ v0)
  have main : ∀ p : elimAddCases g r M, HasDerivAt
      (fun s : ℂ => OptimalSubvarieties.co M (T + s • sym w) p / OptimalSubvarieties.co M (T + s • sym w) (none, c₀ none)) (v p) 0 := fun p => by
    have a1 := ((caImpl p).fun_div (caImpl (none, c₀ none)) (by simpa only [hTMembership] using n0)).differentiableAt.hasFDerivAt
    have a2 := a1.comp_hasDerivAt_of_eq 0 hw castAddEqEval.symm
    have a3 := a1.comp_hasDerivAt_of_eq 0 ln (by simp)
    rw [← (a2.congr_of_eventuallyEq (natDegreeEqQ.mono fun s s1 => (congrFun s1.2.2 p).symm)).unique (hasDerivAt_pi.1 y2 p)]
    simp only [Function.comp_def, sl] at a3
    exact a3
  have d0 := (caImpl (none, c₀ none)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ln (by simp)
  simp only [Function.comp_def, sl] at d0
  generalize fderiv ℂ (fun v => OptimalSubvarieties.co M (sym v) (none, c₀ none)) (isTranscendenceBasisEqTrdeg T) w = D at d0
  have d1 := d0.continuousAt.eventually_ne (y := 0) (by simpa using n0)
  have t0 : rankLeMinpoly (sym w : Pt (g + r)) = 0 := by
    refine valuationLtOne.base.imm (rankLeMinpoly T) hT.2 _ (D / OptimalSubvarieties.co M T (none, c₀ none)) ((symIdentity_12 w).submatrix _) fun i => ?_
    have a1 := (main (none, i)).fun_mul d0
    rw [coeffEqSupport _ _ (cn i), zero_mul, zero_add, zero_smul, add_zero] at a1
    rw [← spanBoundIdentity hT.1, div_mul_comm]
    refine HasDerivAt.deriv (a1.congr_of_eventuallyEq ?_)
    filter_upwards [d1] with s s2
    rw [div_mul_cancel₀ _ s2, spanBoundIdentity (hT.1.add ((symIdentity_12 w).smul s))]
    rfl
  refine ⟨sym w, symIdentity_12 w, t0, fun ⟨o, c⟩ => ?_⟩
  have a1 := (main (o, c)).fun_div (main (o, c₀ o)) (by simpa using ⟨n1 o, n0⟩)
  rw [coeffEqSupport (o, c₀ o) _ ((u0 o).trans ((u0 none).symm.trans (cn _))), zero_smul, add_zero, ← ye (o, c₀ o), u0, mul_zero,
    sub_zero, mul_one, one_pow, div_one] at a1
  have a2 := hasDerivAtGtAdd (τ := rankLeMinpoly T) hT.2 (valueNonpos T o) (valueNonpos (sym w) o) (s := 0) (c₁ := c₀ o) (by
    rw [zero_smul, add_zero]; exact left_ne_zero_of_mul (addIdentity_11 (M := M) hT.1 o _ ▸ n1 o)) c
  rw [← aevalIff_5, ← sqrtInProof_5]
  refine (a1.unique (a2.congr_of_eventuallyEq ?_)).trans (by rw [zero_smul, add_zero])
  filter_upwards [d1] with s s2
  rw [div_div_div_cancel_right₀ s2, ← addIdentity_332, valueNonposIdentity hT ⟨symIdentity_12 w, t0⟩ isSymm_zero]

end MixedSiegelBounds.ThetaHeightBounds
