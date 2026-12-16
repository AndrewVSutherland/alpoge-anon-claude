import P.SiegelModularVarieties.BoundedRealizations.Hscalar
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace PureShimura.MonodromyFramework
open SiegelModularVarieties.SequenceOfBlowupsCondition OptimalSubvarieties.UniformizingMaps

section
variable {g : MatrixMvPolynomialMatrixZeroLocus} {m d e : Type} [Fintype m] [Fintype d] [Fintype e]

private lemma analyticAtGt_31 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : Polynomial (MvPolynomial d ℂ)) {f : E → d → ℂ} {k : E → ℂ} {z : E}
    (hf : AnalyticAt ℂ f z) (hk : AnalyticAt ℂ k z) :
    AnalyticAt ℂ (fun x => subInProof_4 P (f x) (k x)) z := by
  have hcoeff : ∀ a : MvPolynomial d ℂ, AnalyticAt ℂ (fun x => MvPolynomial.eval (f x) a) z := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.eval_C]
      exact analyticAt_const
    | add p q hp hq =>
      simp only [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.eval_X]
      exact hp.mul ((analyticAt_pi_iff.mp hf) i)
  have hsum : (fun x => subInProof_4 P (f x) (k x)) =
      fun x => ∑ n ∈ P.support, MvPolynomial.eval (f x) (P.coeff n) * k x ^ n := by
    funext x
    simp [subInProof_4, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  rw [hsum]
  have := Finset.analyticAt_sum (𝕜 := ℂ) (c := z) P.support
    (f := fun n x => MvPolynomial.eval (f x) (P.coeff n) * k x ^ n)
    (fun n _ => (hcoeff _).mul (hk.pow n))
  rwa [Finset.sum_fn] at this

private lemma analyticAtInrIdentity_2 (hJImpl : SubmoduleSubalgebraSubringCondition) {γ : submoduleAddSubmonoid g} {q : ZModTailDistSigData g e}
    (hd : subalgebraSubring γ q.1) : AnalyticAt ℂ (inrIdentity (e := e) γ) q :=
  (((hJImpl g q.1).2 γ hd).1.comp analyticAt_fst).prod analyticAt_snd

omit [Fintype e] in
private lemma inrIdentityEqQ_4 (hJImpl : SubmoduleSubalgebraSubringCondition) {γ : submoduleAddSubmonoid g} {q : ZModTailDistSigData g e}
    (hd : subalgebraSubring γ q.1) : inrIdentity γ⁻¹ (inrIdentity γ q) = q := by
  have h := (((hJImpl g q.1).2 γ hd).2.2.2 γ⁻¹).2
  rw [inv_mul_cancel, (hJImpl g q.1).1] at h
  exact Prod.ext h.symm rfl

private lemma selfOfNhds {U : IooCarrierCondition g m} {Q : MvPolynomialTotalDegreeCondition_2 d (m ⊕ e)} {p : inrIdentitySubmodule g d e}
    (hp : p ∈ openPartialHomeomorphEqTarget U Q) : SubMatrixRelEqCases U Q p.1 p.2 := by
  obtain ⟨σ, -, hσ, logHeightLeFinrank⟩ := hp
  simpa [hσ] using logHeightLeFinrank.self_of_nhds

omit [Fintype d] [Fintype e] in
private lemma inrIdentity_17 {U : IooCarrierCondition g m} {Q : MvPolynomialTotalDegreeCondition_2 d (m ⊕ e)} {w : d → ℂ} {q : ZModTailDistSigData g e} {γ : submoduleAddSubmonoid g}
    (hγ : γ ∈ U.Γ) (hs : SubMatrixRelEqCases U Q w q) : SubMatrixRelEqCases U Q w (inrIdentity γ q) := by
  obtain ⟨hh, mvPowerSeriesPderiv, hP⟩ := hs
  obtain ⟨isSymmInProof_34, hx⟩ := U.intermediateFieldAlgebraicNumbers γ hγ q.1 mvPowerSeriesPderiv
  exact ⟨hh, isSymmInProof_34, fun j => by simpa [inrIdentity, hx] using hP j⟩

private lemma ballInProof_10 {U : IooCarrierCondition g m} {Q : MvPolynomialTotalDegreeCondition_2 d (m ⊕ e)} {finsuppStrictBound w1Impl : d → ℂ} {r : ℝ}
    {σ : (d → ℂ) → ZModTailDistSigData g e} (hσ : AnalyticOnNhd ℂ σ (ball finsuppStrictBound r))
    (mvPowerSeriesPderiv : ∀ w ∈ ball finsuppStrictBound r, (σ w).1 ∈ U.Ω) (hh : ∀ w ∈ ball finsuppStrictBound r, MvPolynomial.eval w Q.h ≠ 0)
    (hw1 : w1Impl ∈ ball finsuppStrictBound r) (logHeightLeFinrank : ∀ᶠ w in 𝓝 w1Impl, SubMatrixRelEqCases U Q w (σ w)) :
    ∀ w ∈ ball finsuppStrictBound r, SubMatrixRelEqCases U Q w (σ w) := by
  intro w hw
  refine ⟨hh w hw, mvPowerSeriesPderiv w hw, fun j => ?_⟩
  have han : AnalyticOnNhd ℂ (fun w => subInProof_4 (Q.P j) w (Sum.elim (U.x (σ w).1) (σ w).2 j))
      (ball finsuppStrictBound r) := by
    intro w' hw'
    have hfst : AnalyticAt ℂ (fun w => (σ w).1) w' :=
      (analyticAt_fst (𝕜 := ℂ) (p := σ w')).comp (hσ w' hw')
    have hx : AnalyticAt ℂ (fun w => U.x (σ w).1) w' := 
      (U.analyticAtGtPolynomial _ (mvPowerSeriesPderiv w' hw')).comp (f := fun w => (σ w).1) hfst
    have hsnd : AnalyticAt ℂ (fun w => (σ w).2) w' :=
      (analyticAt_snd (𝕜 := ℂ) (p := σ w')).comp (hσ w' hw')
    refine analyticAtGt_31 (Q.P j) analyticAt_id ?_
    cases j with
    | inl i => simpa using (analyticAt_pi_iff.mp hx) i
    | inr i => simpa using (analyticAt_pi_iff.mp hsnd) i
  have hzeroImpl := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball finsuppStrictBound r).isPreconnected
    hw1 (logHeightLeFinrank.mono fun w hw => hw.2.2 j)
  simpa using hzeroImpl hw

end

theorem denSym : MvPolynomialSubgroupCondition_21 := by
  intro hJImpl _ hC g m d e _ _ _ U Q
  refine ⟨Q.ne, fun p hp => ?_, fun γ hγ p hp => ?_, fun finsuppStrictBound hw0 => ?_, fun p hp => ?_⟩
  · have hs := selfOfNhds hp
    exact ⟨hs.1, fun γ hγ => U.arrGt_2 γ hγ _ hs.2.1⟩
  · have hs := selfOfNhds hp
    obtain ⟨σ, hAdjoinRootIdentity, hσ, logHeightLeFinrank⟩ := hp
    have hd : subalgebraSubring γ (σ p.1).1 := by
      rw [hσ]; exact U.arrGt_2 γ hγ _ hs.2.1
    exact ⟨fun w => inrIdentity γ (σ w), (analyticAtInrIdentity_2 hJImpl hd).comp hAdjoinRootIdentity, by simp [hσ],
      logHeightLeFinrank.mono fun w hw => inrIdentity_17 hγ hw⟩
  · obtain ⟨r, hr, 𝓑, hfin, hball, hb, hcov⟩ := hC g m d e U Q finsuppStrictBound hw0
    refine ⟨r, hr, (fun b => b.1) '' {b ∈ 𝓑 | ∀ w ∈ ball finsuppStrictBound r, SubMatrixRelEqCases U Q w (b.1 w)},
      (hfin.subset (Set.sep_subset _ _)).image _, ?_, ?_⟩
    · rintro _ ⟨b, ⟨analyticAtInProof_78, aevalElim_16⟩, rfl⟩
      refine ⟨(hb b analyticAtInProof_78).1, fun w hw => ⟨b.1, (hb b analyticAtInProof_78).1 w hw, rfl, ?_⟩⟩
      filter_upwards [isOpen_ball.mem_nhds hw] with w' hw' using aevalElim_16 w' hw'
    · intro p hp hp1
      have hs := selfOfNhds hp
      obtain ⟨γ, hγ, b, analyticAtInProof_78, hmem⟩ := hcov p.1 hp1 p.2 hs
      have hAnalyticAt_2 := (hb b analyticAtInProof_78).2.1
      have hAnalyticAt_4 := fun w hw => ((hb b analyticAtInProof_78).2.2 w hw).2
      obtain ⟨σ, hAdjoinRootIdentity, hσ, logHeightLeFinrank⟩ := hp
      have hd : subalgebraSubring γ (σ p.1).1 := by
        rw [hσ]; exact U.arrGt_2 γ hγ _ hs.2.1
      have hcont : ContinuousAt (fun w => inrIdentity γ (σ w)) p.1 :=
        ((analyticAtInrIdentity_2 hJImpl hd).comp hAdjoinRootIdentity).continuousAt
      have valuationAlgebraMap_5 : ∀ᶠ w in 𝓝 p.1, inrIdentity γ (σ w) ∈ b.2 :=
        hcont.preimage_mem_nhds (hAnalyticAt_2.mem_nhds (by simpa [hσ] using hmem))
      have hMvPolynomialIdentity_3 : ∀ᶠ w in 𝓝 p.1, SubMatrixRelEqCases U Q w (b.1 w) := by
        filter_upwards [valuationAlgebraMap_5, logHeightLeFinrank, isOpen_ball.mem_nhds hp1] with w hwb hws hw
        have hsa := inrIdentity_17 hγ hws
        rwa [← hAnalyticAt_4 w hw _ hwb hsa]
      have hBallIdentity_4 := ballInProof_10 (hb b analyticAtInProof_78).1 (fun w hw => ((hb b analyticAtInProof_78).2.2 w hw).1) hball hp1 hMvPolynomialIdentity_3
      refine ⟨γ⁻¹, inv_mem hγ, b.1, ⟨b, ⟨analyticAtInProof_78, hBallIdentity_4⟩, rfl⟩, ?_⟩
      rw [← hAnalyticAt_4 p.1 hp1 _ hmem (inrIdentity_17 hγ hs), inrIdentityEqQ_4 hJImpl (U.arrGt_2 γ hγ _ hs.2.1)]
  · have hs := selfOfNhds hp
    obtain ⟨r, hr, 𝓑, -, -, hb, hcov⟩ := hC g m d e U Q p.1 hs.1
    obtain ⟨γ, hγ, b, analyticAtInProof_78, hmem⟩ := hcov p.1 (mem_ball_self hr) p.2 hs
    have hcont : ContinuousAt (inrIdentity γ) p.2 :=
      (analyticAtInrIdentity_2 hJImpl (U.arrGt_2 γ hγ _ hs.2.1)).continuousAt
    refine ⟨ball p.1 r ×ˢ (inrIdentity γ ⁻¹' b.2),
      prod_mem_nhds (ball_mem_nhds _ hr) (hcont.preimage_mem_nhds ((hb b analyticAtInProof_78).2.1.mem_nhds hmem)),
      ?_⟩
    rintro ⟨w, q⟩ ⟨hq, hw, hqb⟩ ⟨w', q'⟩ ⟨hq', -, hRenameInl_2⟩ hww
    simp only at hww
    subst hww
    have hs1 := selfOfNhds hq
    have hs2Impl := selfOfNhds hq'
    have e1 := ((hb b analyticAtInProof_78).2.2 w hw).2 _ hqb (inrIdentity_17 hγ hs1)
    have e2 := ((hb b analyticAtInProof_78).2.2 w hw).2 _ hRenameInl_2 (inrIdentity_17 hγ hs2Impl)
    have hqqImpl : q = q' :=
      calc q = inrIdentity γ⁻¹ (inrIdentity γ q) := (inrIdentityEqQ_4 hJImpl (U.arrGt_2 γ hγ _ hs1.2.1)).symm
        _ = inrIdentity γ⁻¹ (inrIdentity γ q') := by rw [e1, e2]
        _ = q' := inrIdentityEqQ_4 hJImpl (U.arrGt_2 γ hγ _ hs2Impl.2.1)
    rw [hqqImpl]

end PureShimura.MonodromyFramework
