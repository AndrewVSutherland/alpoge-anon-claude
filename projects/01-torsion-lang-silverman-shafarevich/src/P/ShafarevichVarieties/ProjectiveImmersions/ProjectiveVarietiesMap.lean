import P.ShafarevichVarieties.ProjectiveImmersions.SourceFderiv

set_option autoImplicit false

open Filter Topology
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties.Hodge

theorem hMap_23.contDiffAtGtMatrix {n N : ℕ} {p Y : E n → E N} {z : E n} (hp : AnalyticAt ℂ p z) (hY : AnalyticAt ℂ Y z) : ContDiffAt ℝ ∞ (fun z => matrixInProof (p z) (Y z)) z :=
  ContDiffAt.sum (s := Finset.univ) (f := fun i z => Complex.conjCLE (p z i) * Y z i) fun i _ => (Complex.conjCLE.contDiff.contDiffAt.comp z (contDiffAt_pi.1 (hp.contDiffAt.restrict_scalars ℝ) i)).mul
    (contDiffAt_pi.1 (hY.contDiffAt.restrict_scalars ℝ) i)

theorem hMap_23.evalLePow_3 {n : ℕ} (l : Fin n) (f : E n → ℂ) (z : E n) : isPullbackSpec l (fun z => -f z) z = -isPullbackSpec l f z := by
  simp only [isPullbackSpec, fderiv_fun_neg, neg_apply, smul_eq_mul]
  ring

theorem projectiveVarietiesMap_4 : CompletionMatrixCondition_2 → PosDefMatrixCondition → AddSubmonoidProjectiveVarieties_2 → AddSubmonoidIsHomogeneousCondition → AddSubmonoidIdealCondition → fractionRingSubalgebraOpens_2 → ProjectiveVarietiesCondition_51 := by
  rintro addBoundMinpolyIdentity fl valuationLtOne_3 polynomialMvPolynomial_3 mapMulMulNeZeroEq cf n N d J _ θ ⟨m, Γ, Z, ε, K, h⟩ k U G F y hy v h0
  have pr : ∀ t ∈ U, AddSubmonoidFormIsHomogeneousData d (G t) (Z (G t)) (ε (G t)) := fun t ht => (h _ (valuationLtOne_3 n N k d 1 0 J U G F t ht)).1
  obtain ⟨b, ι, fr, hθ⟩ := (h _ (valuationLtOne_3 n N k d 1 0 J U G F y hy)).2 _ rfl
  obtain ⟨μ, hμ⟩ := (polynomialMvPolynomial_3.2 n N k d 1 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F pr y hy v).1
  obtain ⟨e, γ, -, hγ⟩ := F.canonical
  obtain ⟨Ω, oneMemPow, powBoundInProof⟩ := mapMulMulNeZeroEq n N d e J (G y) _ _ (γ y) (pr y hy) (hγ y hy)
  have z : matrixInProof_100 b ((K (G y)).flipCondition μ) = 0 := Matrix.ext fun i j => by
    have h2 := (smul_eq_zero.1 ((hθ _ μ hμ).symm.trans h0)).resolve_left
      (inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 i.pos))))
    exact congrArg (fun u : EuclideanSpace ℂ _ => u (i, j)) ((map_eq_zero_iff ι ι.injective).1 h2)
  obtain ⟨w, f, hw⟩ := addBoundMinpolyIdentity n _ Γ _ (K (G y)) _ b fr μ Ω oneMemPow powBoundInProof z fun x => by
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
  exact cf n N k d 1 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F pr y hy _ μ w f hμ hw

end ProjectiveVarieties.Hodge
