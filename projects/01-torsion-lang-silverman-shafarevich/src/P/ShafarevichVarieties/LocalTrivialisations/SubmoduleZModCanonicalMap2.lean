import P.ShafarevichVarieties.LocalTrivialisations.SubmoduleSourceData
import P.ShafarevichVarieties.ProjectiveImmersions.ProjectiveVarietiesMap

set_option autoImplicit false

open Filter Topology
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties.Hodge

theorem submoduleZModCanonicalMap_2 : SubmonoidConditionSourceData → ProjectiveVarietiesCondition_55 := by
  rintro o n N d a J _ θ ha ⟨m, 𝒢, Z, Y', ε, Γ, π, Ω, K, hθ⟩ k U G F y hy v h0
  have polynomialMvPolynomial_3 := o.submoduleZMod_5
  have fl := o.xNeZeroIsHomogeneousXNotMem
  have h := fun t (ht : t ∈ U) => hθ (G t) (by
    obtain ⟨Z', ε', p⟩ := o.aLeCard n N _ d a 0 J _ _ F t ht
    obtain ⟨e, γ, -, c⟩ := F.canonical
    obtain ⟨Γ', q, -⟩ := o.hMap_4 n N d a e J _ Z' ε' (γ t) ha p (c t ht)
    exact ⟨Z', ε', Γ', p, q⟩)
  have pr : ∀ t ∈ U, AddSubmonoidFormIsHomogeneousData d (G t) (Z (G t)) (ε (G t)) := fun t ht => (h t ht).1
  obtain ⟨b, ι, fr, hθ⟩ := (h y hy).2.2 _ rfl
  obtain ⟨μ, hμ⟩ := (polynomialMvPolynomial_3.2 n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F pr y hy v).1
  have comapIffValuation := (h y hy).2.1
  have z : matrixInProof_100 b ((K (G y)).flipCondition (μ ∘ π (G y))) = 0 := Matrix.ext fun i j => by
    have h2 := (smul_eq_zero.1 ((hθ _ μ hμ).symm.trans h0)).resolve_left
      (inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 i.pos))))
    exact congrArg (fun u : EuclideanSpace ℂ _ => u (i, j)) ((map_eq_zero_iff ι ι.injective).1 h2)
  have hm : ContDiffAtSourceCondition (Z (G y)) μ := fun x => by
    obtain ⟨c, _, hc, hx, -⟩ := ((polynomialMvPolynomial_3.1 n N d J (G y) _ _ _ (pr y hy)).2.2 μ hμ).1 x
    obtain ⟨p, hp⟩ := ((pr y hy).differentiableAtGtTop c).1 hc x hx
    obtain ⟨Y, hY⟩ := hμ.2.1 c p x hc hp
    have toSubmoduleInProof_2 := (pr y hy).metric c p x hc hp
    refine ⟨c, -evalEqZero_12 p Y, contDiffAtIdentity p, fun z => -(matrixInProof (p z) (Y z) / matrixInProof (p z) (p z)), hμ.2.2 c p Y x hY, ?_, ?_⟩
    · filter_upwards [(fl n N p Y _ hp.2.self_of_nhds.1).2.2.1, toSubmoduleInProof_2] with z h1 h2
      rwa [h2]
    · filter_upwards [hp.2, toSubmoduleInProof_2, hY.2.2.1.eventually_analyticAt] with z h1 h2 h3
      refine ⟨ContDiffAt.neg ?_, fun l => ?_⟩
      · simp only [div_eq_mul_inv]
        exact (hMap_23.contDiffAtGtMatrix h1.1.1 h3).mul ((hMap_23.contDiffAtGtMatrix h1.1.1 h1.1.1).inv fun e => h1.2.1.1 (dotProduct_star_self_eq_zero.1 e))
      · rw [hMap_23.evalLePow_3, ((fl n N p Y z h1.1).2.2.2.2.2.2.1 h3).1 l, h2]
        simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  have nz : ∀ x, Ω (G y) x ≠ 0 := fun x e => (comapIffValuation.inrGt_2.2 (π (G y) x)).1 (by rw [← comapIffValuation.pow, e, zero_pow ha.ne'])
  obtain ⟨w, f, hw⟩ := o.OverIndepCondition n a _ _ _ _ _ comapIffValuation μ (o.valuationSubringInProof_15 n _ 𝒢 _ (K (G y)) _ b fr (μ ∘ π (G y)) (Ω (G y)) comapIffValuation.top nz z
    (((o.IsOpenConvexCondition n a _ _ _ _ _ comapIffValuation).2.2.2.2.1 μ).2.2 hm))
  exact o.hMap_28 n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F pr y hy _ μ w f hμ hw

end ProjectiveVarieties.Hodge
