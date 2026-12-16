import P.SiegelModularVarieties.BoundedRealizations.Hscalar
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace PureShimura.MonodromyFramework
open SiegelModularVarieties.SequenceOfBlowupsCondition OptimalSubvarieties.UniformizingMaps

private lemma polynomialNeZero_8 {d : Type} (P : Polynomial (MvPolynomial d ℂ))
    (h : MvPolynomial d ℂ) (sep : ∃ u v, u * P + v * Polynomial.derivative P = Polynomial.C h)
    (w : d → ℂ) (y : ℂ) (hw : MvPolynomial.eval w h ≠ 0) (hy : subInProof_4 P w y = 0) :
    subInProof_4 (Polynomial.derivative P) w y ≠ 0 := by
  obtain ⟨u, v, huv⟩ := sep
  have key := congrArg (fun R => subInProof_4 R w y) huv
  simp only [subInProof_4, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C] at key hy ⊢
  rw [hy, mul_zero, zero_add] at key
  intro h0
  rw [h0, mul_zero] at key
  exact hw key.symm

theorem polynomialDerivative_2 : MvPolynomialEvalCondition_15 := by
  intro hC0Impl extInProof_31 g m d e _ _ _ U Q finsuppStrictBound q0 aevalElim_16
  classical
  obtain ⟨hh, mvPowerSeriesPderiv, oneLeExpExp⟩ := aevalElim_16
  have hderImpl : ∀ j, subInProof_4 (Polynomial.derivative (Q.P j)) finsuppStrictBound (Sum.elim (U.x q0.1) q0.2 j) ≠ 0 :=
    fun j => polynomialNeZero_8 _ _ (Q.sep j) finsuppStrictBound _ hh (oneLeExpExp j)
  choose y analyticAtPiIff hMulDistinct_4 _ analyticAtPiIff_2 using fun j => hC0Impl d (Q.P j) finsuppStrictBound _ (oneLeExpExp j) (hderImpl j)
  obtain ⟨f, hf⟩ := U.imm q0.1 mvPowerSeriesPderiv
  have hAnalyticAtEqAnalyticAtPiIff : AnalyticAt ℂ U.x q0.1 := U.analyticAtGtPolynomial q0.1 mvPowerSeriesPderiv
  have hAnalyticAtIdentity_2 : AnalyticAt ℂ (fun v (p : matrixInProof_34 g) => U.x v (f p)) q0.1 :=
    analyticAt_pi_iff.mpr fun p => analyticAt_pi_iff.mp hAnalyticAtEqAnalyticAtPiIff (f p)
  obtain ⟨ψ, hHleftHright, hψφ, -⟩ := extInProof_31 (matrixInProof_34 g) (fun v p => U.x v (f p)) q0.1 hAnalyticAtIdentity_2 hf
  have hinImpl : (fun w (p : matrixInProof_34 g) => y (Sum.inl (f p)) w) finsuppStrictBound = fun p => U.x q0.1 (f p) := by
    funext p
    exact hMulDistinct_4 (Sum.inl (f p))
  refine ⟨fun w => (ψ (fun p => y (Sum.inl (f p)) w), fun k => y (Sum.inr k) w), ?_, ?_, ?_⟩
  · refine AnalyticAt.prod (hHleftHright.comp_of_eq (analyticAt_pi_iff.mpr fun p => analyticAtPiIff _) hinImpl) ?_
    exact analyticAt_pi_iff.mpr fun k => analyticAtPiIff _
  · refine Prod.ext ?_ (funext fun k => hMulDistinct_4 (Sum.inr k))
    show ψ ((fun w (p : matrixInProof_34 g) => y (Sum.inl (f p)) w) finsuppStrictBound) = q0.1
    rw [hinImpl]
    exact hψφ.self_of_nhds
  · have hcont : ∀ j, ContinuousAt
        (fun p : (d → ℂ) × ZModTailDistSigData g e => (p.1, Sum.elim (U.x p.2.1) p.2.2 j)) (finsuppStrictBound, q0) := by
      intro j
      refine continuousAt_fst.prodMk ?_
      cases j with
      | inl i =>
        exact ((analyticAt_pi_iff.mp hAnalyticAtEqAnalyticAtPiIff i).continuousAt).comp (x := (finsuppStrictBound, q0))
          (f := fun p : (d → ℂ) × ZModTailDistSigData g e => p.2.1) continuous_snd.fst.continuousAt
      | inr k =>
        exact ((continuous_apply k).comp continuous_snd.snd).continuousAt
    have hroots := Filter.eventually_all.2 fun j => Filter.Tendsto.eventually (hcont j) (analyticAtPiIff_2 j)
    have hback := Filter.Tendsto.eventually (continuous_snd.fst.tendsto (finsuppStrictBound, q0)) hψφ
    filter_upwards [hroots, hback] with p hp hAevalIdentity_45 hs
    have key : ∀ j, Sum.elim (U.x p.2.1) p.2.2 j = y j p.1 := fun j => hp j (hs.2.2 j)
    refine Prod.ext ?_ (funext fun k => key (Sum.inr k))
    calc p.2.1 = ψ (fun q => U.x p.2.1 (f q)) := hAevalIdentity_45.symm
      _ = ψ (fun q => y (Sum.inl (f q)) p.1) := by
        congr 1
        funext q
        exact key (Sum.inl (f q))

end PureShimura.MonodromyFramework
