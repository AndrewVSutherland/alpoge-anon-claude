import P.SiegelModularVarieties.UniformizingMaps.Chart
import P.SiegelModularVarieties.UniformizingMaps.MaxIdentityConn
import P.SiegelModularVarieties.SiegelComplexStructures.SliceLie
import P.PureShimuraVarieties.AdicGaloisImages.NoncommRingTwoSmul
set_option autoImplicit false
noncomputable section
namespace PureShimura.MonodromyFramework
open Matrix Complex Filter Topology Metric SiegelModularVarieties.SequenceOfBlowupsCondition OptimalSubvarieties.UniformizingMaps
open SiegelModularVarieties (IdealIndRenameBindData MvPolynomialMetricCondition)
variable {D : Dt} {M : ℕ}

theorem valueEqZero_7 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {𝒯} (h : SiegelModularVarieties.F.ModelInProof X θ 𝒯) {y : A} (hy : y ∈ X) {c₀ : κ}
    (h0 : θ y c₀ ≠ 0) : ∃ T ∈ 𝒯, ∃ 𝒰 : Finset κ, T ⊆ 𝒰 ∧ c₀ ∈ 𝒰 ∧ y ∈ elimCard_4 X θ 𝒰 := by
  classical
  obtain ⟨T, hT, n⟩ := h.aevalIdentity_3 y hy
  exact ⟨T, hT, insert c₀ T, Finset.subset_insert _ _, Finset.mem_insert_self _ _, hy, Finset.prod_ne_zero_iff.2 fun k hk =>
    (Finset.mem_insert.1 hk).elim (fun e => e ▸ h0) (Finset.prod_ne_zero_iff.1 n k)⟩

theorem subringCore (n1 : submoduleMatrix) (t1 : SiegelModularVarieties.ElimPolynomialCondition) : SubmoduleConditionUniformBounds_2 := by
  intro subringInProof_26 addLePow coreInProof_25 coreInProof_28 core mon top rowIdentity ub conn D M κ _ θ 𝒯 hM h3 hB y c₀ constantCoeffEqAlgebraMap h0
  classical
  obtain ⟨c, hc⟩ := subringInProof_26 D
  obtain ⟨a₀, ρ₀, TotalDegreeValuationSubringCondition, matrixInProof_24, integrableGt, h₁, h₂⟩ := hc M
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have bjImpl := fun t ht => c.bij.2 _ (constantCoeffEqAlgebraMap.2.1 t ht)
  obtain ⟨A, hA⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  have lin : ∀ t ∈ ball (0 : ℂ) 1, ∀ p, c.cd (y t) p = ∑ i, LinearMap.toMatrix' A p i * D.co D.y₀ (y t) i := fun t ht p =>
    (congrFun (LinearMap.congr_fun hA _) p).symm.trans (by
      rw [← (bjImpl t ht).2.2]; exact congrFun (LinearMap.toMatrix'_mulVec A _).symm p)
  have differentiableAtGtTop : SiegelModularVarieties.OpensDifferentiableAtToMulData fun t => c.cd (y t) := fun p =>
    (DifferentiableOn.fun_sum fun i _ => (constantCoeffEqAlgebraMap.1 i).const_mul _).congr fun t ht => lin t ht p
  have han : AnalyticOnNhd ℂ (fun t => c.cd (y t)) (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (differentiableAtGtTop p).analyticOnNhd isOpen_ball t ht
  obtain ⟨T, hT, 𝒰, s1, s2, s3Impl⟩ := valueEqZero_7 hB.model (constantCoeffEqAlgebraMap.2.1 0 hz) (h0 0 hz)
  obtain ⟨U, -, mvPowerSeriesPderiv, hx, -, -, zc, im⟩ := ub D c M a₀ ρ₀ TotalDegreeValuationSubringCondition matrixInProof_24 h₁ h₂ integrableGt κ θ 𝒯 hM hB T hT 𝒰 s1 c₀ s2
  have m0 : c.cd (y 0) ∈ U.Ω := mvPowerSeriesPderiv ▸ ⟨(bjImpl 0 hz).1, by rwa [Set.mem_preimage, (bjImpl 0 hz).2.1]⟩
  obtain ⟨P, hP⟩ := zc ⟨_, m0⟩
  obtain ⟨f, hf⟩ := im _ m0
  obtain ⟨C, eCImpl⟩ := conn D c M a₀ ρ₀ TotalDegreeValuationSubringCondition matrixInProof_24 h₁ h₂ integrableGt κ θ 𝒯 U P c₀ f hM h3 hB hP
    (fun v hvImpl => ⟨Finset.prod_ne_zero_iff.1 (mvPowerSeriesPderiv.subset hvImpl).2.2 _ s2, fun k => by rw [hx]; rfl⟩) _ m0 hf
  obtain ⟨s, t, ρ, a, hP, hind⟩ := addLePow _ _ U (fun t => c.cd (y t)) C (han 0 hz) fun h => by
    obtain ⟨t, ht, n⟩ := constantCoeffEqAlgebraMap.2.2
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h ht
    exact n ((bjImpl t ht).2.1.symm.trans ((congrArg c.pt this).trans (bjImpl 0 hz).2.1))
  have constantCoeffEqAdd : ball (0 : ℂ) (min ρ 1) ⊆ ball 0 ρ := ball_subset_ball (min_le_left _ _)
  have p0 := lt_min hP.pos one_pos
  replace hP : submoduleInProof_22 C _ (min ρ 1) a := ⟨p0, hP.analyticOnNhdBall.mono constantCoeffEqAdd, hP.mem.mono_left constantCoeffEqAdd, hP.prodLeNorm.mono constantCoeffEqAdd, fun Q h =>
    (n1 _).2 _ a (convex_ball _ _).isPreconnected hP.prodLeNorm hP.ind 0 (mem_ball_self hP.pos) Q
      (mem_of_superset (ball_mem_nhds 0 p0) h), hP.ne, fun p => (hP.hBallGtInl p).imp fun _ x => ⟨x.1, fun w h => x.2 w (constantCoeffEqAdd h)⟩,
    fun p => (hP.coeffNeEval p).imp fun _ x => ⟨x.1, fun w h => x.2 w (constantCoeffEqAdd h)⟩,
    fun i j => (hP.hBallGt i j).imp fun _ x => ⟨x.1, fun w h => x.2 w (constantCoeffEqAdd h)⟩⟩
  obtain ⟨R⟩ := coreInProof_25 _ _ s t U _ C _ _ a hP
  obtain ⟨X⟩ := coreInProof_28 _ _ s t U _ C _ _ a hP R
  obtain ⟨u, hu, S, Γ, 𝔥, E, -, evalEqFderiv, cn, -, sec, -, lie, matrixEqExp, hE, logHeightLeFinrank⟩ := core _ _ s t U _ C _ _ a hP X
  obtain ⟨V, hV⟩ := mon D c M a₀ ρ₀ TotalDegreeValuationSubringCondition matrixInProof_24 h₁ h₂ integrableGt _ _ _ S Γ evalEqFderiv cn
  have b1Impl : ∀ u ∈ X.Δ, u ∈ ball (0 : ℂ) 1 := fun u h => ball_subset_ball (min_le_right _ _) (X.sub h)
  have hS := fun u (h : u ∈ X.Δ) => (congrArg c.pt (X.valuationBound_9 u h)).trans (bjImpl u (b1Impl u h)).2.1
  have minpolyIdentity := (top D c M a₀ ρ₀ TotalDegreeValuationSubringCondition matrixInProof_24 h₁ h₂ integrableGt _ Γ V 𝔥 E _ (bjImpl u (b1Impl u hu)).1 · hV lie matrixEqExp logHeightLeFinrank rfl)
  replace minpolyIdentity := minpolyIdentity ⟨_, (sec _ (X.constantCoeffEqAlgebraMap.maps hu)).1, congrArg c.pt (X.valuationBound_9 u hu)⟩
  obtain ⟨mvPolynomialInProof, k1Impl⟩ := hV.valuationPrimesMulVecLin _ ⟨_, (sec _ (X.constantCoeffEqAlgebraMap.maps hu)).1, hS u hu⟩
  obtain ⟨k2Impl, k3, k4⟩ := rowIdentity D V y u constantCoeffEqAlgebraMap (b1Impl u hu) mvPolynomialInProof.1 (mem_of_superset (X.constantCoeffEqAlgebraMap.isOpen.mem_nhds hu)
    fun w hw => k1Impl ⟨_, (sec _ (X.constantCoeffEqAlgebraMap.maps hw)).1, hS w hw⟩)
  refine ⟨V, k2Impl, k4, fun a' b ha hb => ?_⟩
  have h1 := cardLeR s _ hind (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a' _
    ((t1 _ _ a' _ _ constantCoeffEqAlgebraMap.1 differentiableAtGtTop ha).2 fun p => ⟨Polynomial.X - Polynomial.C (∑ i, MvPolynomial.C (LinearMap.toMatrix' A p i) *
      MvPolynomial.X i), ⟨0, hz, ((Polynomial.monic_X_sub_C _).map _).ne_zero⟩, fun t ht => by
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        lin t ht p]
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, sub_self]⟩) (by
    rintro (p | p) hp
    · exact ⟨p, fun u _ => rfl⟩
    · simp at hp)
  have h2 := cardLeR s _ hind (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
    rintro (p | p) hp
    · simp at hp
    · exact ⟨f p, fun u h => by
        rw [Sum.elim_inr, eCImpl, hx]
        exact congrArg (SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ · (f p)) (bjImpl u h).2.1⟩)
  have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
  rw [(bjImpl u (b1Impl u hu)).2.1, ← k3] at minpolyIdentity
  rw [Fintype.card_coe] at hE
  omega

theorem uniformBounds_29 : SubmoduleConditionUniformBounds := by
  intro subringInProof_26 minpolyIdentity pairIdentity_2 coreInProof_38 subringCondition mon ub D M κ _ θ 𝒯 hM h3 hB W hW
  obtain ⟨c, hc⟩ := subringInProof_26 D
  obtain ⟨a, ρ, TotalDegreeValuationSubringCondition, matrixInProof_24, integrableGt, h₁, h₂⟩ := hc M
  obtain ⟨-, -, -, -, differentiableAtGtTop⟩ := minpolyIdentity D c
  have hWs : ∀ y ∈ W, y ∈ D.X := fun y h => by
    obtain ⟨_, -, rfl⟩ := hW.1
    exact h.1
  obtain ⟨y1Impl, hy1⟩ := hW.2.1
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (hB.model.ne y1Impl (hWs _ hy1))
  obtain ⟨T, hT, 𝒰, s1, s2, s3Impl⟩ := valueEqZero_7 hB.model (hWs _ hy1) h0
  obtain ⟨U, -, mvPowerSeriesPderiv, hx, sep, -⟩ := ub D c M a ρ TotalDegreeValuationSubringCondition matrixInProof_24 h₁ h₂ integrableGt κ θ 𝒯 hM hB T hT 𝒰 s1 c₀ s2
  obtain ⟨hhom, hprime⟩ := pairIdentity_2 _ _ D.X θ 𝒰 _ s2
  obtain ⟨P, hP, hZImpl, hiff⟩ := hprime (fun x hx0 => hB.model.image x
    (Function.ne_iff.2 ⟨c₀, Finset.prod_ne_zero_iff.1 hx0 _ s2⟩) ⟨T, hT, Finset.prod_ne_zero_iff.2 fun k hk =>
      Finset.prod_ne_zero_iff.1 hx0 _ (s1 hk)⟩) W hW ⟨y1Impl, hy1, s3Impl⟩
  have hxp : ∀ v, U.x v = elimCard_2 θ c₀ 𝒰 (c.pt v) := fun v => by rw [hx]
  have hSymIdentity : ∀ y ∈ elimCard_4 D.X θ 𝒰, c.cd y ∈ U.Ω ∧ U.x (c.cd y) = elimCard_2 θ c₀ 𝒰 y := fun y h =>
    ⟨mvPowerSeriesPderiv ▸ ⟨(c.bij.2 y h.1).1, by rwa [Set.mem_preimage, (c.bij.2 y h.1).2.1]⟩, by rw [hxp, (c.bij.2 y h.1).2.1]⟩
  obtain ⟨n, i, Q, S, Γ, -, hcov, hconn, hS, submoduleZMod_126⟩ := subringCondition _ _ U P hP fun z hz => by
    obtain ⟨y, hy, rfl⟩ := hZImpl hz
    exact ⟨_, (hSymIdentity y hy).1, (hSymIdentity y hy).2⟩
  have hO := fun p hp => mvPowerSeriesPderiv.subset (hS p hp).1.2.1
  have ac := fun (γ : D.subMembership M) p hp => (congrArg c.pt (submoduleIdentity_12 γ (hO p hp).1)).trans (integrableGt.mvPolynomialEqAeval γ (hO p hp).1)
  obtain ⟨V, hV⟩ := mon D c M a ρ TotalDegreeValuationSubringCondition matrixInProof_24 h₁ h₂ integrableGt _ _ _ S Γ hcov hconn
  obtain ⟨Φ, hΦ, mvPowerSeriesConstantCoeff_4⟩ := hhom (MvPolynomial.rename i Q.h)
  simp only [MvPolynomial.eval_rename] at mvPowerSeriesConstantCoeff_4
  have hBMemW : ∀ p ∈ S, c.pt p.2.1 ∈ W := fun p hp => (hiff _ (hO p hp).2).1 (hxp _ ▸ (hS p hp).2.1)
  refine ⟨(fun p => c.pt p.2.1) '' S, Φ, V, ?_, hΦ, ?_, fun y hy h0 => ?_, fun f f' hf hf' h => ?_, hV.valuationPrimesMulVecLin,
    fun x hx => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hBMemW p hp
  · obtain ⟨p, hp⟩ := hconn.nonempty
    exact ⟨_, hBMemW p hp, (mvPowerSeriesConstantCoeff_4 _ (hO p hp).2.1).2 ⟨(hO p hp).2, by rw [← hxp, (hS p hp).2.2]; exact (hcov.mem p hp).1⟩⟩
  · obtain ⟨h3, h4⟩ := (mvPowerSeriesConstantCoeff_4 _ (hWs y hy)).1 h0
    obtain ⟨p, hp, hpx⟩ := submoduleZMod_126 _ ((hiff _ h3).2 hy) h4
    obtain ⟨γ, -, hh⟩ := sep _ (hS p hp).1.2.1 _ (hSymIdentity y h3).1 (hpx.trans (hSymIdentity y h3).2.symm)
    exact ⟨γ.1, γ.2, _, ⟨p, hp, rfl⟩, (c.bij.2 y h3.1).2.1.symm.trans ((congrArg c.pt hh).trans (ac γ p hp))⟩
  · simp only [Set.forall_mem_image] at h ⊢
    exact coreInProof_38 _ _ _ _ S Γ hcov hconn.isPreconnected (fun p => f (c.pt p.2.1)) (fun p => f' (c.pt p.2.1)) fun p hp =>
      ⟨((differentiableAtGtTop f).1 hf _ (hO p hp).1).comp_of_eq (analyticAt_fst.comp analyticAt_snd) rfl,
        ((differentiableAtGtTop f').1 hf' _ (hO p hp).1).comp_of_eq (analyticAt_fst.comp analyticAt_snd) rfl, h hp⟩
  · obtain ⟨m, t, γ, h1, h2⟩ := hV.span x hx
    have lv : ∀ j, γ j ∈ D.subMembership M := fun j => (h1 j).elim fun δ z => z.2 ▸ δ.2
    refine ⟨m, t, γ, fun j => ⟨lv j, ?_⟩, Matrix.ext_of_mulVec_single fun k => L.injectiveLieAlgebra D.mem ?_⟩
    · obtain ⟨δ, hδ, e⟩ := h1 j
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, hcov.intermediateFieldAlgebraicNumbers δ hδ p hp, (ac δ p hp).trans (congrArg (arithmeticAction · _) e)⟩
    · rw [L.mulIdentity_3, h2, sum_mulVec, L.sumIdentity_2]
      exact Finset.sum_congr rfl fun j _ => by
        rw [smul_mulVec, L.matrixMapSmulEq, sub_mulVec, one_mulVec, L.subIdentity, L.idealIdentityIdentity_5 (AlgImpl.canonicalHeightsMulNonneg (lv j))]
end PureShimura.MonodromyFramework
