import P.SiegelModularVarieties.BoundedRealizations.Hscalar

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace PureShimura.MonodromyFramework
open SiegelModularVarieties.SequenceOfBlowupsCondition OptimalSubvarieties.UniformizingMaps

private lemma continuousInProof_51 {d : Type} [Fintype d] (P : Polynomial (MvPolynomial d ℂ)) :
    Continuous fun p : (d → ℂ) × ℂ => subInProof_4 P p.1 p.2 := by
  have h : (fun p : (d → ℂ) × ℂ => subInProof_4 P p.1 p.2) = fun p =>
      ∑ i ∈ Finset.range (P.natDegree + 1), MvPolynomial.eval p.1 (P.coeff i) * p.2 ^ i := by
    funext p
    unfold subInProof_4
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le))]
    simp [Polynomial.coeff_map]
  rw [h]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private lemma continuousAtGtElim {g : MatrixMvPolynomialMatrixZeroLocus} {m e : Type} [Fintype m] [Fintype e] (U : IooCarrierCondition g m)
    {q : ZModTailDistSigData g e} (hq : q.1 ∈ U.Ω) (j : m ⊕ e) :
    ContinuousAt (fun q' : ZModTailDistSigData g e => Sum.elim (U.x q'.1) q'.2 j) q := by
  cases j with
  | inl i => exact (continuous_apply i).continuousAt.comp ((U.analyticAtGtPolynomial _ hq).continuousAt.comp continuousAt_fst)
  | inr k => exact (continuous_apply k).continuousAt.comp continuousAt_snd

private lemma existsContinuousOnBall_2 {g : MatrixMvPolynomialMatrixZeroLocus} {m d e : Type} [Fintype m] [Fintype d] [Fintype e]
    (hA : SubmoduleCharZeroCondition_2) (U : IooCarrierCondition g m) (Q : MvPolynomialTotalDegreeCondition_2 d (m ⊕ e)) (finsuppStrictBound : d → ℂ)
    (hw0 : MvPolynomial.eval finsuppStrictBound Q.h ≠ 0) (q : ZModTailDistSigData g e) (hq : q.1 ∈ U.Ω) :
    ∃ N ∈ 𝓝 finsuppStrictBound, ∃ O : Set (ZModTailDistSigData g e), IsOpen O ∧ q ∈ O ∧ ∃ σ : (d → ℂ) → ZModTailDistSigData g e,
      AnalyticOnNhd ℂ σ N ∧ ∀ w ∈ N, (σ w).1 ∈ U.Ω ∧ ∀ q' ∈ O, SubMatrixRelEqCases U Q w q' → q' = σ w := by
  by_cases hs : SubMatrixRelEqCases U Q finsuppStrictBound q
  · obtain ⟨σ, hσ, algebraMapInProof_146, hloc⟩ := hA g m d e U Q finsuppStrictBound q hs
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hloc
    obtain ⟨pa, hpa, pb, hpb, hp⟩ := hloc
    obtain ⟨O, hO, hOo, hPolynomialIdentity_4⟩ := _root_.eventually_nhds_iff.1 hpb
    have mvPowerSeriesPderiv : ∀ᶠ w in 𝓝 finsuppStrictBound, (σ w).1 ∈ U.Ω := by
      have hc : ContinuousAt (fun w => (σ w).1) finsuppStrictBound := continuousAt_fst.comp hσ.continuousAt
      exact hc.preimage_mem_nhds (by rw [algebraMapInProof_146]; exact U.isOpen.mem_nhds hq)
    exact ⟨{w | pa w ∧ AnalyticAt ℂ σ w ∧ (σ w).1 ∈ U.Ω}, hpa.and (hσ.eventually_analyticAt.and mvPowerSeriesPderiv),
      O, hOo, hPolynomialIdentity_4, σ, fun w hw => hw.2.1,
      fun w hw => ⟨hw.2.2, fun q' hq' aevalElim_16 => hp hw.1 (hO q' hq') aevalElim_16⟩⟩
  · obtain ⟨j, hj⟩ : ∃ j, subInProof_4 (Q.P j) finsuppStrictBound (Sum.elim (U.x q.1) q.2 j) ≠ 0 := by
      by_contra h
      push Not at h
      exact hs ⟨hw0, hq, h⟩
    have hcoImpl : ContinuousAt (fun p : (d → ℂ) × ZModTailDistSigData g e => Sum.elim (U.x p.2.1) p.2.2 j) (finsuppStrictBound, q) :=
      ContinuousAt.comp (g := fun q' : ZModTailDistSigData g e => Sum.elim (U.x q'.1) q'.2 j) (f := Prod.snd)
        (continuousAtGtElim U hq j) continuousAt_snd
    have hc : ContinuousAt
        (fun p : (d → ℂ) × ZModTailDistSigData g e => subInProof_4 (Q.P j) p.1 (Sum.elim (U.x p.2.1) p.2.2 j)) (finsuppStrictBound, q) :=
      (continuousInProof_51 (Q.P j)).continuousAt.comp (f := fun p : (d → ℂ) × ZModTailDistSigData g e =>
        (p.1, Sum.elim (U.x p.2.1) p.2.2 j))
        (continuousAt_fst.prodMk hcoImpl)
    have hNeInProof := hc.eventually_ne hj
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hNeInProof
    obtain ⟨pa, hpa, pb, hpb, hp⟩ := hNeInProof
    obtain ⟨O, hO, hOo, hPolynomialIdentity_4⟩ := _root_.eventually_nhds_iff.1 hpb
    exact ⟨{w | pa w}, hpa, O, hOo, hPolynomialIdentity_4, fun _ => q, fun _ _ => analyticAt_const,
      fun w hw => ⟨hq, fun q' hq' aevalElim_16 => (hp hw (hO q' hq') (aevalElim_16.2.2 j)).elim⟩⟩

theorem elimFiniteSubcoverMemI : ZeroLocusCondition := by
  intro hA hB g m d e _ _ _ U Q finsuppStrictBound hw0
  obtain ⟨K, hK, hKInclusion_2, logHeightLeFinrank⟩ := hB g m d e U Q finsuppStrictBound hw0
  choose N hN O hO hPolynomialIdentity_4 σ hσ hMem_42 using
    fun q : K => existsContinuousOnBall_2 hA U Q finsuppStrictBound hw0 q.1 (hKInclusion_2 q.1 q.2)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i : K => O i) (fun i => hO i)
    (fun q hq => Set.mem_iUnion.2 ⟨⟨q, hq⟩, hPolynomialIdentity_4 ⟨q, hq⟩⟩)
  have hallImpl : ∀ᶠ w in 𝓝 finsuppStrictBound, MvPolynomial.eval w Q.h ≠ 0 ∧
      (∀ q, SubMatrixRelEqCases U Q w q → ∃ γ ∈ U.Γ, inrIdentity γ q ∈ K) ∧ ∀ i ∈ t, w ∈ N i :=
    ((MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne hw0).and
      (logHeightLeFinrank.and ((Filter.eventually_all_finset t).2 fun i _ => hN i))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hallImpl
  refine ⟨r, hr, (fun i : K => (σ i, O i)) '' (t : Set K), t.finite_toSet.image _,
    fun w hw => (hball w hw).1, ?_, ?_⟩
  · rintro b ⟨i, hi, rfl⟩
    have hsub : ball finsuppStrictBound r ⊆ N i := fun w hw => (hball w hw).2.2 i hi
    exact ⟨(hσ i).mono hsub, hO i, fun w hw => hMem_42 i w (hsub hw)⟩
  · intro w hw q hq
    obtain ⟨γ, hγ, hToSubfieldIdentity⟩ := (hball w hw).2.1 q hq
    obtain ⟨i, hi, wittVector_120⟩ := Set.mem_iUnion₂.1 (ht hToSubfieldIdentity)
    exact ⟨γ, hγ, (σ i, O i), ⟨i, hi, rfl⟩, wittVector_120⟩

end PureShimura.MonodromyFramework
