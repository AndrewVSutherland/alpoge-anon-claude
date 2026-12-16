import P.MixedShimuraVarieties.MixedSiegelBounds.OfAssociativeAlgebraOfAssociativeRing
import P.SiegelModularVarieties.UniformizingMaps.Ext

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open MixedSiegelBounds (SubringSubCondition_4 OfAssociativeAlgebraCondition)

def InfinitePlaceSymCondition (infinitePlaceInProof : ℕ) : Prop := ∀ g, SubringSubCondition_4 infinitePlaceInProof g fun M => ∀ r (c₀ : elimAddCases g r M), ∃ L, 0 < L ∧ M ∣ L ∧ ∃ 𝒞 : Set (MatrixIsOpenConvexIsConnectedData g r M L c₀), 𝒞.Finite ∧
  ∀ v ∈ submoduleZModIdentity g r, co M (sym v) c₀ ≠ 0 → ∃ X ∈ 𝒞, v ∈ X.U.Ω

end OptimalSubvarieties.UniformizingMaps
end
end

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open MixedSiegelBounds (SubringSubCondition_4 OfAssociativeAlgebraCondition)

theorem infinitePlaceInProof_28 {infinitePlaceInProof : ℕ} :
    InfinitePlaceValuationCondition infinitePlaceInProof → OptimalSubvarieties.B1Impl → MBImpl → SubmoduleSymCondition → OfAddZModCondition → ValuationConditionSymCondition → ValuationConditionContainsSpecial → SubmoduleInrSubmoduleCondition → ValuationConditionSubgroupCondition → MatrixSubmoduleCondition_10 → SubmonoidMatrixSubmoduleCondition → MatrixIsPreconnectedCondition → InfinitePlaceSymCondition infinitePlaceInProof := by
  intro good _ submoduleInProof_8 coreInProof_12 valuationBound mulNotMemNonunits goodSubmodule_3 goodSubmodule weightInProof goodSubmodule_4 equivFinMatrix evalIdentity_18 g
  classical
  have hlev := fun M h1 h2 => good g M ⟨h1, h2⟩
  refine fun M ⟨hM, hd⟩ r c₀ => ⟨M * M, Nat.mul_pos hM hM, dvd_mul_right _ _, ?_⟩
  obtain ⟨c, 𝒯, hG⟩ := hlev M hM hd
  obtain ⟨c', finiteSet, hG'⟩ := hlev (M * M) (Nat.mul_pos hM hM) (hd.mul_right M)
  have hMBound_9 : 2 ∣ M := (show 2 ∣ 4 by norm_num).trans hG.maxIdentity.2.1
  let up : elimAddCases g r M → elimAddCases g r (M * M) := fun k => (k.1, fun i => ⟨k.2 i * M, Nat.mul_lt_mul_of_pos_right (k.2 i).2 hM⟩)
  have hupImpl : ∀ T k, co (M * M) T (up k) = co M T k := fun T k => by
    have : ∀ n : ℕ, ((n * M : ℕ) : ℚ) / ((M * M : ℕ) : ℚ) = (n : ℚ) / M := fun n => by
      rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 hM.ne')]
    simp only [co, up, this]
  obtain ⟨-, -, 𝓗, hH, -, -, hcoImpl, hpure⟩ := valuationBound g r
  let Ok : Finset (elimAddCases g r (M * M)) × (matrixInProof_34 (g + r) → elimAddCases g r M) × toLexInProof g M × (Fin g → toLexInProof g M) × (Fin r → toLexInProof g M) →
      submoduleInProof_9 (g + r) → Prop := fun i v => (ContainsSpecialLinearImpl finiteSet i.1 ∧ up c₀ ∈ i.1 ∧ up (none, i.2.2.1) ∈ i.1) ∧
    sym v ∈ elimCard_4 (detEqUniv g r) (co (M * M)) i.1 ∧ (addCasesSym M i.2.2.1 i.2.2.2.1 i.2.2.2.2 v).det ≠ 0 ∧
      Function.Injective (fderiv ℂ (fun y p => F.totalDegreeEqAeval (co M) c₀ (sym y) (i.2.1 p)) v)
  have key : ∀ i : {i // ∃ v, Ok i v}, ∃ X : MatrixIsOpenConvexIsConnectedData g r M (M * M) c₀, ∀ v, Ok i.1 v → v ∈ X.U.Ω := by
    rintro ⟨⟨𝒰, f, θ, y, k⟩, v1, ⟨hbig, hc₀, hθ⟩, hv1⟩
    obtain ⟨U, hIdealEqTop_4, hU, hZImpl⟩ := (mulNotMemNonunits g r _ c' finiteSet hG').2 𝒰 hbig _ hc₀
    obtain ⟨𝓜, hmodImpl, hinv, primeFactorsInProof_6, hM'⟩ := goodSubmodule_3 g r _ c' finiteSet hG' 𝒰 hbig _ hc₀ U hIdealEqTop_4 hU
    obtain ⟨hΓ, mvPowerSeriesPderiv, hx⟩ := hIdealEqTop_4
    have hO : ∀ v, v ∈ U.Ω ↔ sym v ∈ elimCard_4 (detEqUniv g r) (co (M * M)) 𝒰 := fun v => by rw [mvPowerSeriesPderiv]; rfl
    have hxr : ∀ v j, U.x v (some (up j)) = F.totalDegreeEqAeval (co M) c₀ (sym v) j := fun v j => by
      rw [hx]
      simp only [elimCard_2, Option.elim, F.totalDegreeEqAeval, hupImpl]
    have hNeInProof : ∀ v ∈ U.Ω, ∀ j, up j ∈ 𝒰 → co M (sym v) j ≠ 0 := fun v hvImpl j hj =>
      hupImpl _ _ ▸ Finset.prod_ne_zero_iff.1 ((hO v).1 hvImpl).2 _ hj
    have hValuePos_26 : ∀ v ∈ U.Ω, spanBound M (rankLeMinpoly (sym v)) θ ≠ 0 := fun v hvImpl => spanBoundIdentity M _ θ ▸ hNeInProof v hvImpl _ hθ
    obtain ⟨P, hP⟩ := hZImpl ⟨v1, (hO _).2 hv1.1⟩
    have hOrderOfEqP := hM' P (fun p => up (f p)) hP ⟨v1, (hO _).2 hv1.1, by simpa only [hxr] using hv1.2.2⟩
    have hIsIntegralEqPolynomial_2 := hinv _ hθ
    simp only [hupImpl] at hIsIntegralEqPolynomial_2
    obtain ⟨hPowEqMatrix, -, n, hn, hw⟩ := weightInProof g r M _ c' finiteSet hG' hM hMBound_9 (by rw [sq]) θ y k
    obtain ⟨δ, hδ, hAlgOfSizeIdentity_3, hValueNonneg, hC⟩ := goodSubmodule_4 _ _ U _ 𝓜 hOrderOfEqP (addCasesSym M θ y k) (fun v => (co M (sym v) (none, θ))⁻¹ ^ (2 * n)) n hn
      (fun a b => by
        refine Fin.addCases (fun b => ?_) (fun i => ?_) b
        · refine Fin.addCases (fun j => ?_) (fun j => ?_) a
          · have h1 := hmodImpl _ ((hH _).1 (hpure _ ((coreInProof_12 g fun i => ((y b i : ℕ) : ℚ) / M).2 j)))
            have h2 : ∀ v : submoduleInProof_9 (g + r), sym (isTranscendenceBasisEqTrdeg (rankLeMinpoly (sym v))) = rankLeMinpoly (sym v) := fun v =>
              symIdentity_2 (by rw [rankLeMinpoly, transpose_submatrix, symIdentity_13])
            simp only [h2, Rat.cast_div, Rat.cast_natCast] at h1
            simp only [addCasesSym, of_apply, Fin.addCases_left, ← spanBoundIdentity, div_eq_mul_inv (inrSubmodule _ _ _)]
            exact 𝓜.mul_mem h1 hIsIntegralEqPolynomial_2
          · simp only [addCasesSym, of_apply, Fin.addCases_left, Fin.addCases_right]
            exact algebraMapMemConstMem _
        · simp only [addCasesSym, of_apply, Fin.addCases_right]
          exact hOrderOfEqP.aevalEqPolynomial _ (𝓜.mul_mem (hmodImpl _ ((hH _).1 (hcoImpl M _))) hIsIntegralEqPolynomial_2) _)
      (𝓜.pow_mem hIsIntegralEqPolynomial_2 _) (fun γ hγ => by
        obtain ⟨ε, hε, hl⟩ := hPowEqMatrix γ (hΓ ▸ hγ)
        refine ⟨ε, hε, fun v hvImpl => ⟨hl v (hU.mem v hvImpl) (hValuePos_26 v hvImpl), ?_⟩⟩
        have h5 := hw γ (hΓ ▸ hγ) v (hU.mem v hvImpl)
        have h6Impl := U.arrGt_2 γ hγ v hvImpl
        have h7 := hValuePos_26 v hvImpl
        simp only [spanBoundIdentity]
        rw [inv_pow, inv_pow, h5]
        field_simp)
    have hok : ∀ v, Ok (𝒰, f, θ, y, k) v → v ∈ U.Ω ∧ δ v ≠ 0 := fun v h =>
      ⟨(hO _).2 h.2.1, hValueNonneg v ((hO _).2 h.2.1) h.2.2.1 (pow_ne_zero _ (inv_ne_zero (hNeInProof v ((hO _).2 h.2.1) _ hθ)))
        (by simpa only [hxr] using h.2.2.2)⟩
    obtain ⟨h1, h2⟩ := hok v1 ⟨⟨hbig, hc₀, hθ⟩, hv1⟩
    obtain ⟨C, hCf, hSym_7, smoothCurve_4, inclInProof_2, indepInProof_40⟩ := hC v1 h1 h2
    obtain ⟨n', U', C', ι, e1, e2, e3Impl, e4, e5, e6, e7Impl, e8⟩ := equivFinMatrix _ _ U v1 C δ (hOrderOfEqP.analyticAtGtPolynomial δ hδ) smoothCurve_4
      (hCf ▸ (hOrderOfEqP.alg δ hδ hAlgOfSizeIdentity_3).mono C.sub) fun γ hγ v hvImpl => ⟨hAlgOfSizeIdentity_3 γ hγ v (C.sub hvImpl), (indepInProof_40 γ hγ).1 v hvImpl⟩
    have hsub : U'.Ω ⊆ U.Ω := e2 ▸ C.sub
    have hnorm : ∀ v, ‖U.x v‖ ≤ ‖U'.x v‖ := fun v =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => e7Impl v j ▸ norm_le_pi_norm _ _
    have hcon : IsPreconnected U'.Ω := by rw [e2, smoothCurve_4]; exact (primeFactorsInProof_6 δ hδ).2
    have hallImpl : C'.W = U'.Ω := e3Impl.trans e2.symm
    obtain ⟨P', hP'⟩ := evalIdentity_18 _ _ U' C'.f hcon ⟨v1, C'.sub C'.mem, C'.chartImpl v1 C'.mem⟩ (hallImpl ▸ C'.coeffNeEval)
    refine ⟨⟨n', U', v1, C', P', fun j => ι (some (up j)), ⟨e1 ▸ hU.baseVarInProof_4, fun v hvImpl => hU.mem v (hsub hvImpl), ?_,
      fun v hvImpl v' hv' h => e1 ▸ hU.sep v (hsub hvImpl) v' (hsub hv') (funext fun j => by rw [← e7Impl, ← e7Impl, h]), hcon⟩,
      ⟨⟨hallImpl, e4.trans hSym_7⟩, fun γ hγ => ?_, fun i j β hβ => ?_, fun a i j => (e8 a i j).imp fun _ h v _ => h v⟩, hP',
      e1.trans hΓ, fun v hvImpl => ⟨hNeInProof v (hsub hvImpl) _ hc₀, fun j => (e7Impl v _).trans (hxr v j)⟩,
      fun p => ⟨f p, by rw [e6, hCf]; rfl⟩⟩, fun v h => ?_⟩
    · obtain ⟨K, hK⟩ := hU.matrixEqFinitePlace
      refine ⟨|K|, fun v hvImpl i j => (hK v (hsub hvImpl) i j).trans ?_⟩
      have := norm_nonneg (U.x v)
      exact mul_le_mul (le_abs_self _) (Real.log_le_log (by positivity) (by linarith [hnorm v]))
        (Real.log_nonneg (by linarith)) (abs_nonneg _)
    · rw [e5]
      exact (indepInProof_40 γ (e1 ▸ hγ)).2.imp fun ε h => ⟨h.1, fun v hvImpl => h.2 v (hsub hvImpl)⟩
    · rw [e5]
      exact (primeFactorsInProof_6 _ (inclInProof_2 i j)).1 β ⟨hβ.1, fun u hu => hsub (hβ.2.1 hu),
        hβ.2.2.imp fun K hK u hu => (hnorm _).trans (hK u hu)⟩
    · show v ∈ U'.Ω
      rw [e2, smoothCurve_4]
      exact hok v h
  choose X hX using key
  refine ⟨Set.range X, Set.finite_range X, fun v hvImpl h0 => ?_⟩
  obtain ⟨𝒰, hbig, h𝒰⟩ := containsSpecialLinearIff ((submoduleInProof_8 g r _ c' finiteSet hG').off _ hvImpl)
  obtain ⟨f, hf⟩ := (mulNotMemNonunits g r M c 𝒯 hG).1 c₀ v hvImpl h0
  choose k hk using ((submoduleInProof_8 g r M c 𝒯 hG).off _ hvImpl).2
  have h2 : sym (isTranscendenceBasisEqTrdeg (rankLeMinpoly (sym v))) = rankLeMinpoly (sym v) := symIdentity_2 hvImpl.2.1
  obtain ⟨y, hy⟩ := (goodSubmodule g M hM hMBound_9).1 (isTranscendenceBasisEqTrdeg (rankLeMinpoly (sym v))) (by show sym _ ∈ pNeEval g; rw [h2]; exact hvImpl.2)
  rw [h2] at hy
  have hok : Ok (𝒰, f, k none, y, fun i => k (some ⟨(i, i), le_rfl⟩)) v :=
    ⟨⟨hbig, (h𝒰 _).2 (by rwa [hupImpl]), (h𝒰 _).2 (by rw [hupImpl]; exact hk none)⟩,
      ⟨hvImpl, Finset.prod_ne_zero_iff.2 fun j hj => (h𝒰 j).1 hj⟩,
      (weightInProof g r M _ c' finiteSet hG' hM hMBound_9 (by rw [sq]) _ y _).2.1 v hvImpl (spanBoundIdentity M _ _ ▸ hk none) (fun i => hk _) hy, hf⟩
  exact ⟨_, ⟨⟨_, v, hok⟩, rfl⟩, hX _ v hok⟩

end OptimalSubvarieties.UniformizingMaps
end
end

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open MixedSiegelBounds (SubringSubCondition_4 OfAssociativeAlgebraCondition)

theorem submoduleMatrixInfinitePlace {infinitePlaceInProof : ℕ} :
    submoduleMatrix → SubmoduleSubmonoidMatrixCondition → SubmoduleSubmonoidMatrixCondition_2 → SubmoduleSubmonoidMatrixCondition_3 → SubmoduleSubmonoidMatrixCondition_7 → SubmoduleSubmonoidMatrixCondition_4 → SiegelModularVarieties.SequenceOfBlowupsCondition.B1Impl → MvPowerSeriesToRealCondition → MvPowerSeriesElimCondition → LieSubmoduleSubmoduleCondition_4 → LieMvPolynomialCondition_2 → InfinitePlaceSymCondition infinitePlaceInProof → SubfieldAddSubmonoidCondition → InfinitePlaceMetricCondition infinitePlaceInProof := by
  intro n1 addLePow coreInProof_25 coreInProof_28 coreInProof_31 coreInProof_4 b1Impl coreInProof_19 coreInProof_26 symInProof_6 germ atlas fin g
  classical
  have hlev := fun M h1 h2 => atlas g M ⟨h1, h2⟩
  refine fun M ⟨hM, hd⟩ r T c₀ ⟨differentiableAtGtTop, hs⟩ ⟨t1, ht1Impl, hNeInProof⟩ h0 => ?_
  obtain ⟨L, -, -, 𝒞, -, hcov⟩ := hlev M hM hd r c₀
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsym : ∀ t ∈ ball (0 : ℂ) 1, sym (isTranscendenceBasisEqTrdeg (T t)) = T t := fun t ht => symIdentity_2 (hs t ht).1
  set α : ℂ → submoduleInProof_9 (g + r) := fun t => isTranscendenceBasisEqTrdeg (T t) with hα
  have hMatrixGt_2 : ∀ t ∈ ball (0 : ℂ) 1, sym (α t) ∈ detEqUniv g r := fun t ht => by rw [hsym t ht]; exact hs t ht
  have han : AnalyticOnNhd ℂ α (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (differentiableAtGtTop p.1).analyticOnNhd isOpen_ball t ht
  obtain ⟨Y, -, hY⟩ := hcov (α 0) (hMatrixGt_2 0 hz) (by rw [hsym 0 hz]; exact h0 0 hz)
  let C : submonoidMatrix Y.U (α 0) := { Y.C with mem := Y.full.all.1 ▸ hY }
  have hF : FullImpl Y.U C := ⟨Y.full.all, Y.full.sign, Y.full.powDvdIdeal, Y.full.isTranscendenceBasisEqTrdeg⟩
  obtain ⟨s, t, ρ, a, hP, hind⟩ := addLePow _ _ Y.U α C (han 0 hz) fun h => by
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h ht1Impl
    exact hNeInProof (by rw [← hsym _ ht1Impl, ← hsym _ hz]; exact congrArg sym this)
  obtain ⟨R⟩ := coreInProof_25 _ _ s t Y.U _ C α ρ a hP
  obtain ⟨X⟩ := coreInProof_28 _ _ s t Y.U _ C α ρ a hP R
  obtain ⟨hcan, hdetImpl, honeImpl, hCore_33, isLeftInProof_7⟩ := coreInProof_4 _ _ s t Y.U _ C α ρ a X
  have h6Impl := coreInProof_31 _ _ s t Y.U _ C α ρ a hP X
  obtain ⟨primrecGtUnpair, hu2, hsum, hMulIdentity_16, hmem⟩ := b1Impl _ _ X.c a X.Δ X.D X.constantCoeffEqAlgebraMap hcan hdetImpl honeImpl hCore_33
  have hw0 : a primrecGtUnpair ∈ X.D := X.constantCoeffEqAlgebraMap.maps hu2
  have hD : ∀ᶠ w in 𝓝 (a primrecGtUnpair), w ∈ X.D := X.constantCoeffEqAlgebraMap.isOpenInProof.mem_nhds hw0
  have hΔ : ∀ᶠ u in 𝓝 primrecGtUnpair, u ∈ X.Δ := X.constantCoeffEqAlgebraMap.isOpen.mem_nhds hu2
  have hG : C.G = C.subgroupInProof_15 := funext fun v => by simp [submonoidMatrix.G, hF.all.2]
  have hc : (fun w => 1 * X.idealIdentity w * (C.subgroupInProof_15 (X.s w))⁻¹) = X.c := funext fun w => by
    rw [Matrix.one_mul, ← hG]; rfl
  have hg0 : AnalyticOnNhdMatrixCondition ℂ X.idealIdentity {a primrecGtUnpair} := fun i j w hw => by
    rw [Set.mem_singleton_iff.1 hw]; exact X.measureInProof_7 i j _ hw0
  have hvImpl : ∀ i : t, ev (sym (α primrecGtUnpair)) (subringIdentity X.c (.inr i) (a primrecGtUnpair)) = 0 := fun i => by
    have hz := (h6Impl _ hw0).2.2 (Pi.single (.inr i) 1) (fun k => by simp)
    rw [isLeftInProof_7 _ hw0 _ hz.2, ← (X.val primrecGtUnpair hu2).1]
    exact coreInProof_19 _ _ X.idealIdentity X.σ _ _ hg0 (X.analyticOnNhdInProof_5 _ hw0) (hD.mono fun w hw => (h6Impl w hw).2.1) (X.eventuallyAllMemMem _ hw0).2.1 hz.1
  obtain ⟨E, hE, logHeightLeFinrank⟩ := coreInProof_26 _ s t (sym (α primrecGtUnpair)) (fun i => subringIdentity X.c i (a primrecGtUnpair))
    (fun i => deriv (fun t => a t i) primrecGtUnpair) hvImpl hsum (X.matrixEqExp primrecGtUnpair hu2)
  have hdn : SubmoduleCondition_10 X.c (a primrecGtUnpair) := by
    rintro ψ hψ ⟨D', hD', P, hP0, hP1⟩ hkerImpl
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hψ.eventually_analyticAt.and hD')
    have addBoundCls := (X.constantCoeffEqAlgebraMap.analyticAtGtPolynomial primrecGtUnpair hu2).continuousAt.tendsto
    have h1 : ∀ᶠ u in 𝓝 primrecGtUnpair, DifferentiableAt ℂ (fun u => ψ (a u)) u ∧ fderiv ℂ (fun u => ψ (a u)) u = 0 := by
      filter_upwards [hΔ, addBoundCls.eventually hkerImpl, addBoundCls.eventually hψ.eventually_analyticAt] with u hu hk hIsUnitEqMatrix
      have hau := (X.constantCoeffEqAlgebraMap.analyticAtGtPolynomial u hu).differentiableAt
      refine ⟨hIsUnitEqMatrix.differentiableAt.comp u hau, ?_⟩
      rw [fderiv_fun_comp u hIsUnitEqMatrix.differentiableAt hau]
      ext1
      refine hk (fderiv ℂ a u 1) ?_
      rw [← matrixIdentity_78 (fun i j => (hcan i j _ (X.constantCoeffEqAlgebraMap.maps hu)).differentiableAt) hau,
        matrixIdentity_84 (Filter.mem_of_superset (X.constantCoeffEqAlgebraMap.isOpen.mem_nhds hu) honeImpl), matrixEqZero_21]
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    have h3 : ∀ᶠ u in 𝓝 primrecGtUnpair, ψ (a u) - ψ (a primrecGtUnpair) = 0 := Filter.mem_of_superset (ball_mem_nhds _ hη) fun u hu =>
      sub_eq_zero.2 (isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ) (convex_ball _ _).isPreconnected
        (fun y hy => (h2 y hy).1.differentiableWithinAt) (fun y hy => (h2 y hy).2) hu (mem_ball_self hη))
    have h4 := (n1 _).1 (ball (a primrecGtUnpair) ε) (fun w => ψ w - ψ (a primrecGtUnpair)) a primrecGtUnpair isOpen_ball (convex_ball _ _).isPreconnected
      (fun w hw => (hb w hw).1.sub analyticAt_const)
      ⟨P.comp (Polynomial.X + Polynomial.C (MvPolynomial.C (ψ (a primrecGtUnpair)))),
        Polynomial.comp_X_add_C_ne_zero_iff.2 hP0, fun w hw => by
          simpa [subInProof_4, Polynomial.map_comp, Polynomial.eval_comp] using hP1 w (hb w hw).2⟩
      (X.constantCoeffEqAlgebraMap.ind primrecGtUnpair hu2) ((addBoundCls.eventually (ball_mem_nhds _ hε)).and h3)
    exact Filter.mem_of_superset (ball_mem_nhds _ hε) fun w hw => sub_eq_zero.1 (h4 w hw)
  have hend := fin g r _ _ Y.U _ C X.Q X.D (a primrecGtUnpair) X.s X.idealIdentity 1 Y.mu hF
    ⟨⟨X.constantCoeffEqAlgebraMap.isOpenInProof, X.constantCoeffEqAlgebraMap.conv, hw0⟩, ⟨X.qDvdAeval, X.measureInProof_7⟩, fun w hw => ⟨⟨(X.aevalNeEval w hw).1, C.sub (X.eventuallyAllMemMem w hw).1, fun j => by
      have := (X.aevalNeEval w hw).2 j
      rw [← (h6Impl w hw).1] at this
      exact this⟩, (X.eventuallyAllMemMem w hw).2.1⟩, by rw [Matrix.one_mul, X.valuationBound_9 primrecGtUnpair hu2, ← hG]; exact (X.val primrecGtUnpair hu2).2.2⟩
  simp only [hc] at hend
  obtain ⟨S, Γ, 𝔩, 𝔫, -, hn, hsecImpl, hmdImpl⟩ := hend hdn hMulIdentity_16 hmem
  rw [X.valuationBound_9 primrecGtUnpair hu2] at hmdImpl
  have hB : ∀ u ∈ X.Δ, sym (α u) ∈ (fun p : inrIdentitySubmodule (g + r) (s ⊕ t) (nonUnitalSubalgebra (g + r) × nonUnitalSubalgebra (g + r)) => sym p.2.1) '' S :=
    fun u hu => ⟨_, hsecImpl _ (X.constantCoeffEqAlgebraMap.maps hu), congrArg sym (X.valuationBound_9 u hu)⟩
  obtain ⟨hNormalIdentity, hsub, -⟩ := hn.inlEqMvPolynomial _ (hB primrecGtUnpair hu2)
  have g1 := (germ g r 𝔩 (sym (α primrecGtUnpair))).2 α (ball 0 ρ) (convex_ball _ _).isPreconnected hP.analyticOnNhdBall
    (fun u hu => Y.mu.mem _ (C.sub (hP.mem hu))) primrecGtUnpair (X.sub hu2) (hΔ.mono fun u hu => hsub (hB u hu))
  have g2 := (germ g r 𝔩 (sym (α primrecGtUnpair))).2 α (ball 0 1) (convex_ball _ _).isPreconnected han hMatrixGt_2 0 hz
    (Filter.mem_of_superset (ball_mem_nhds _ hP.pos) g1)
  obtain ⟨k1Impl, k2Impl, k3⟩ := (symInProof_6 g r 𝔩 _ hNormalIdentity).2.1 _ (g2 0 hz)
  rw [hsym 0 hz] at k1Impl k2Impl k3
  refine ⟨𝔩, k1Impl, fun u hu => by rw [k2Impl, ← hsym u hu]; exact g2 u hu, fun a' b ha hb => ?_⟩
  choose f hf using Y.cf
  have linearIndependentInProof_55 : MvPolynomialEvalCondition_13 0 fun u (i : s) => Sum.elim (α u) (fun p => F.totalDegreeEqAeval (co M) c₀ (T u) (f p)) i.1 := fun P hP' => by
    refine hind P ?_
    filter_upwards [hP', ball_mem_nhds _ hP.pos, ball_mem_nhds (0 : ℂ) one_pos] with u h1 h2 h3
    have : (fun p => Y.U.x (α u) (C.f p)) = fun p => F.totalDegreeEqAeval (co M) c₀ (T u) (f p) := funext fun p => by
      rw [show C.f p = Y.ι (f p) from hf p, (Y.rat _ (C.sub (hP.mem h2))).2, hsym u h3]
    rw [this]
    exact h1
  have h1 := cardLeR s _ linearIndependentInProof_55 (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a' _ ha (by
    rintro (p | p) hp
    · exact ⟨p.1, fun u _ => rfl⟩
    · simp at hp)
  have h2 := cardLeR s _ linearIndependentInProof_55 (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
    rintro (p | p) hp
    · simp at hp
    · exact ⟨f p, fun u _ => rfl⟩)
  have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
  have h5 := hmdImpl E logHeightLeFinrank
  rw [Fintype.card_coe] at hE
  omega

end OptimalSubvarieties.UniformizingMaps
end
end

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open MixedSiegelBounds (SubringSubCondition_4 OfAssociativeAlgebraCondition)

theorem infinitePlaceInProof_35 {infinitePlaceInProof : ℕ} :
    InfinitePlaceValuationCondition infinitePlaceInProof → LieIntegralBoundCondition → MBImpl → IsDomainHenselianLocalRingCondition → SubmoduleSubalgebraSubringCondition → MvPolynomialElimCardCondition → ValuationConditionSymCondition → PolynomialDifferentiableCondition → IdealMvPolynomialCondition_16 → MvPolynomialSymCondition → SubmoduleSubmoduleLieCondition → InfinitePlaceClosedCondition_7 infinitePlaceInProof := by
  intro good symInProof_5 submoduleInProof_8 cl exactsSubmoduleIdentity pairIdentity_2 mulNotMemNonunits root subringCondition goodSubmodule_2 least g
  have hlev := fun M h1 h2 => good g M ⟨h1, h2⟩
  refine fun M ⟨hM, hd⟩ r W hW => ?_
  obtain ⟨c, 𝒯, hG⟩ := hlev M hM hd
  have hB := submoduleInProof_8 g r M c 𝒯 hG
  have hWs : ∀ T ∈ W, T ∈ detEqUniv g r := fun T h => by
    obtain ⟨_, -, rfl⟩ := hW.1
    exact h.1
  obtain ⟨T1, coefficientNormInProof⟩ := hW.2.1
  obtain ⟨𝒰, hbig, h𝒰⟩ := containsSpecialLinearIff (hB.off T1 (hWs _ coefficientNormInProof))
  obtain ⟨c₀, hc₀⟩ := hbig.2 none
  obtain ⟨U, ⟨hΓ, mvPowerSeriesPderiv, hx⟩, hU, -⟩ := (mulNotMemNonunits g r M c 𝒯 hG).2 𝒰 hbig _ hc₀
  obtain ⟨hhom, hprime⟩ := pairIdentity_2 _ _ (detEqUniv g r) (co M) 𝒰 _ hc₀
  obtain ⟨𝔭, -, hWeightedHomogeneousComponent⟩ := (symInProof_5 g r).2.1
  obtain ⟨P, hP, hZImpl, hiff⟩ := hprime (fun x hx0 hrel => by
    have := (cl g r M c 𝒯 hG 𝔭 T1 (hWeightedHomogeneousComponent T1 (hWs _ coefficientNormInProof)).1).2.2.2 x (prodNeZeroIffImp hbig hx0)
    rw [(hWeightedHomogeneousComponent T1 (hWs _ coefficientNormInProof)).2.1] at this
    exact this hrel) W hW ⟨T1, coefficientNormInProof, hWs _ coefficientNormInProof, Finset.prod_ne_zero_iff.2 fun k hk => (h𝒰 k).1 hk⟩
  have hSymIdentity : ∀ T ∈ elimCard_4 (detEqUniv g r) (co M) 𝒰, isTranscendenceBasisEqTrdeg T ∈ U.Ω ∧ U.x (isTranscendenceBasisEqTrdeg T) = elimCard_2 (co M) (none, c₀) 𝒰 T := fun T h => by
    rw [mvPowerSeriesPderiv, hx, Set.mem_preimage]
    simp only [symIdentity_2 h.1.1]
    exact ⟨h, trivial⟩
  obtain ⟨n, i, Q, S, Γ, hle, hcov, hconn, hS, submoduleZMod_126⟩ := subringCondition _ _ U P hP fun z hz => by
    obtain ⟨T, hT, rfl⟩ := hZImpl hz
    exact ⟨_, (hSymIdentity T hT).1, (hSymIdentity T hT).2⟩
  have hBaseEqHCsubN : ∀ p ∈ S, p.2.1 ∈ U.Ω := fun p hp => (hS p hp).1.2.1
  have hO : ∀ p ∈ S, sym p.2.1 ∈ elimCard_4 (detEqUniv g r) (co M) 𝒰 := fun p hp => by
    have := hBaseEqHCsubN p hp
    rwa [mvPowerSeriesPderiv] at this
  have hxp : ∀ v, U.x v = elimCard_2 (co M) (none, c₀) 𝒰 (sym v) := fun v => by rw [hx]
  obtain ⟨𝔩, 𝔫, hn⟩ := goodSubmodule_2 g r _ _ Q.h S Γ ⟨hcov, hconn, fun γ hγ => (hU.baseVarInProof_4 γ (hle hγ)).1,
    fun p hp => hU.mem _ (hBaseEqHCsubN p hp), fun β hβ => hU.lift (root _ _ _ _ U Q S β (fun p hp => (hS p hp).1) hβ).1⟩
  obtain ⟨Φ, hΦ, mvPowerSeriesConstantCoeff_4⟩ := hhom (MvPolynomial.rename i Q.h)
  simp only [MvPolynomial.eval_rename] at mvPowerSeriesConstantCoeff_4
  have hBMemW : ∀ p ∈ S, sym p.2.1 ∈ W := fun p hp => (hiff _ (hO p hp)).1 (hxp _ ▸ (hS p hp).2.1)
  refine ⟨(fun p => sym p.2.1) '' S, Φ, 𝔩, ?_, hΦ, ?_, fun T hT h0 => ?_,
    fun T hT => ⟨(hn.inlEqMvPolynomial T hT).1, (hn.inlEqMvPolynomial T hT).2.1, least g r _ Γ 𝔩 𝔫 hn T hT⟩, fun A hA => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hBMemW p hp
  · obtain ⟨p, hp⟩ := hconn.nonempty
    exact ⟨_, hBMemW p hp, (mvPowerSeriesConstantCoeff_4 _ (hO p hp).1).2 ⟨hO p hp, by rw [← hxp, (hS p hp).2.2]; exact (hcov.mem p hp).1⟩⟩
  · obtain ⟨h3, h4⟩ := (mvPowerSeriesConstantCoeff_4 _ (hWs T hT)).1 h0
    obtain ⟨p, hp, hpx⟩ := submoduleZMod_126 _ ((hiff _ h3).2 hT) h4
    obtain ⟨γ, hγ, hh⟩ := hU.sep _ (hBaseEqHCsubN p hp) _ (hSymIdentity T h3).1 (hpx.trans (hSymIdentity T h3).2.symm)
    refine ⟨γ, hΓ ▸ hγ, _, ⟨p, hp, rfl⟩, ?_⟩
    rw [← ((exactsSubmoduleIdentity _ _).2 γ (U.arrGt_2 γ hγ _ (hBaseEqHCsubN p hp))).2.1, ← hh, symIdentity_2 (hWs T hT).1]
  · obtain ⟨k, t, γ, h1, h2⟩ := hn.span A hA
    exact ⟨k, t, γ, fun j => ⟨hΓ ▸ hle (h1 j), (hn.intermediateFieldAlgebraicNumbers _ (h1 j)).2.1⟩, h2⟩

end OptimalSubvarieties.UniformizingMaps
end
end

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open MixedSiegelBounds (SubringSubCondition_4 OfAssociativeAlgebraCondition)

theorem infinitePlaceInProof_22 {infinitePlaceInProof : ℕ} (r : TruncCarrier) (e : Ext) (go : InfinitePlaceValuationCondition infinitePlaceInProof) : InfinitePlaceMetricCondition infinitePlaceInProof ∧ InfinitePlaceClosedCondition_7 infinitePlaceInProof :=
  have extInProof_76 : IsOpenDifferentiableOnCondition_2 := r.extInProof_76
  have extInProof_40 : MvPolynomialElimCardCondition := r.extInProof_40
  have extInProof_17 : OfAddZModCondition := r.extInProof_17 e.idealCondition e.extInProof_63
  have extInProof_38 : IsOpenConvexCondition_2 := r.extInProof_38
  have extInProof_24 : ValuationConditionSymCondition := r.extInProof_24 e.hL2 e.extInProof_10 e.extInProof_8 e.extInProof_9 e.extInProof_3 e.extInProof_86 e.extInProof_2 e.extInProof_5 extInProof_38 extInProof_40 extInProof_17
  have extInProof_39 : PolynomialDifferentiableCondition := r.extInProof_39
  have extInProof_42 : MvPolynomialSubgroupCondition_12 := r.extInProof_42 e.extInProof_86 e.extInProof_73
  have extInProof_36 : MvPolynomialAnalyticOnNhdCondition := r.extInProof_36 e.extInProof_90
  have extInProof_45 : MvPolynomialSubgroupCondition_29 := r.extInProof_45 e.extInProof_86 e.extInProof_90 extInProof_42 extInProof_36
  have extInProof_50 : MatrixIsPreconnectedCondition_2 := r.extInProof_50 e.elimCondition_5 e.extInProof_32 e.extInProof_31 e.extInProof_82 e.hF1Impl e.hMap_2 e.hmapSpan extInProof_39 extInProof_45
  have extInProof_47 : SubmoduleAnalyticOnNhdCondition_2 := r.extInProof_47
  have symCondition : MatrixIsPreconnectedCondition := r.symCondition e.extInProof_30 e.extInProof_31 e.hMap_2
  have conjInProof_22 : ValuationConditionDifferentiableOn := pairIdentityValuationBound_2 e.extInProof_2 e.inlInr extInProof_76 extInProof_40 extInProof_17 extInProof_24 extInProof_50 extInProof_47 symCondition
  have extInProof_77 : SubmoduleSymCondition_2 := r.extInProof_77 e.extInProof e.hU2Impl
  have extInProof_74 : LieMvPolynomialCondition_2 := r.extInProof_74 e.idealCondition e.frameInProof_28 e.extInProof_9 extInProof_77
  have extInProof_37 : SubmoduleSpanBoundCondition := r.extInProof_37 e.submoduleMatrix_88 e.hJ2 e.extInProof_86
  have extInProof_41 : AnalyticOnNhdMapsToCondition_2 := r.extInProof_41 e.hJ1 e.hJ2 e.idealCondition e.extInProof_62
  have extInProof_43 : FiniteDimensionalNumberField := r.extInProof_43 e.extInProof_8 extInProof_41
  have extInProof_33 : ValuationConditionContainsSpecial := r.extInProof_33 e.extInProof_63 extInProof_38 extInProof_17 extInProof_37 extInProof_43 extInProof_50
  have extInProof_49 : SubmoduleInrSubmoduleCondition := r.extInProof_49 e.extInProof_26 e.extInProof_44 e.extInProof_34 e.extInProof_48
  have extInProof_27 : ValuationConditionSubgroupCondition := r.extInProof_27 e.hL2 e.extInProof_10 e.extInProof_8 e.extInProof_86 e.extInProof_91 e.extInProof_63 e.extInProof_2 extInProof_17 extInProof_49
  have hInlInrIdentity : MatrixSubmoduleCondition_10 := submoduleMatrix_72 e.extInProof_86 e.extInProof_91 e.inlInr
  have extInProof_52 : SubmonoidMatrixSubmoduleCondition := r.extInProof_52 e.inlInr extInProof_47
  have hInfinitePlaceIdentity_7 := infinitePlaceInProof_28 go e.extInProof_63 e.extInProof_2 e.extInProof_35 extInProof_17 extInProof_24 extInProof_33 extInProof_49 extInProof_27 hInlInrIdentity extInProof_52 symCondition
  have extInProof_59 : MvPolynomialCondition_11 := r.extInProof_59
  have hHV : ArithmeticUnivCondition := r.hHV e.extInProof e.hJ1 e.idealCondition e.extInProof_18
  have hHT : AffineHeightInlIdentityCondition := r.hHT e.idealCondition
  have extInProof_85 : MvPolynomialSubgroupCondition_37 := r.extInProof_85 hHV hHT e.extInProof_14
  have extInProof_89 : SubmoduleCondition_13 := r.extInProof_89 e.extInProof_94 hHV hHT e.extInProof_98 extInProof_85
  have extInProof_87 : MvPolynomialSubgroupCondition_33 := r.extInProof_87 e.hJ1 e.idealCondition e.extInProof_46 e.hA3 e.extInProof_100
  have extInProof_88 : MatrixMorGtCondition := r.extInProof_88
  have extInProof_56 : MvPolynomialCondition_12 := r.extInProof_56 e.hL2 e.extInProof_10 e.extInProof_8 e.extInProof_86 extInProof_41 extInProof_77 extInProof_88
  have extInProof_58 : PrimrecSubringCondition := r.extInProof_58 hHV hHT
  have extInProof_22 : MvPolynomialSubgroupCondition_6 := r.extInProof_22 e.frameInProof_28
  have extInProof_4 : SSImpl := r.extInProof_4 e.extInProof e.hU2Impl e.idealCondition e.extInProof_95 e.extInProof_14 extInProof_22
  have extInProof_81 : MvPolynomialSubgroupCondition_30 := r.extInProof_81 hHT extInProof_58 extInProof_4
  have extInProof_16 : SubmoduleMatrixCondition_4 := r.extInProof_16
  have extInProof_75 : SubringSubmoduleCondition_5 := r.extInProof_75
  have extInProof_64 : SubringStabCondition := r.extInProof_64 e.hJ1 extInProof_41
  have extInProof_53 : MvPolynomialSubgroupCondition_9 := r.extInProof_53 e.hMap_19 e.frameInProof_28 e.hK2 extInProof_42
  have extInProof_25 : MatrixPosDefCondition_4 := r.extInProof_25 e.extInProof
  have extInProof_54 : StabSubringCondition_3 := r.extInProof_54 hHV hHT extInProof_4
  have extInProof_80 : StabSubringCondition_4 := r.extInProof_80 e.extInProof e.hJ1 e.idealCondition e.extInProof_18 extInProof_53 extInProof_25 extInProof_22 extInProof_54
  have torsionPoints_3 : TorsionPointsImpl := r.torsionPoints_3
  have hD0 : D0Impl := r.hD0 torsionPoints_3 extInProof_81 extInProof_75 extInProof_64 extInProof_80
  have extInProof_60 : SubmoduleSpanCondition_21 := r.extInProof_60 extInProof_22 extInProof_89
  have hW1Impl : uniformPointsIffValuationSubring := r.hW1Impl extInProof_81 extInProof_16 extInProof_75 extInProof_64 extInProof_80 hD0 extInProof_60
  have extInProof_71 : DifferentiableOnExpCondition := r.extInProof_71 e.extInProof_62
  have extInProof_55 : StabSubringCondition_2 := r.extInProof_55 e.hJ1 extInProof_89 extInProof_54
  have extInProof_51 : IsOpenDifferentiableOnCondition_3 := r.extInProof_51 e.extInProof e.hJ1 e.idealCondition extInProof_41 extInProof_53 extInProof_71 extInProof_22 extInProof_89 extInProof_55
  have hW2Impl : IsOpenConvexCondition := r.hW2Impl extInProof_81 extInProof_89 extInProof_16 extInProof_64 extInProof_51
  have extInProof_66 : SubmoduleCondition_39 := r.extInProof_66 torsionPoints_3
  have intCard_3 : BinaryPolynomialIsAlgClosedCondition := r.intCard_3 torsionPoints_3 extInProof_66
  have extInProof_57 : SubmoduleAdjoinCondition := r.extInProof_57 e.extInProof_7 e.extInProof_10 torsionPoints_3 intCard_3
  have hFrameIdentity_9 : MvPolynomialSymCondition := monSpanBound e.hL2 e.frameInProof_20 e.extInProof_7 e.extInProof_10 e.extInProof_8 e.extInProof_9 e.extInProof_20 e.extInProof_23 e.extInProof_86 e.submoduleCondition_26 e.extInProof_100 extInProof_89 extInProof_87 extInProof_56 hW1Impl hW2Impl extInProof_57
  have extInProof_65 : CharZeroIsAlgClosedCondition := r.extInProof_65 e.hL2 e.frameInProof_13 e.frameInProof_20 e.extInProof_92 e.extInProof_10 e.extInProof_8
  have extInProof_84 : MvPolynomialSubgroupCondition_40 := r.extInProof_84 e.extInProof e.inlInr e.frameInProof_28 extInProof_45
  have extInProof_61 : SubgroupLieCondition := r.extInProof_61 e.hL3 e.frameInProof_10 e.extInProof_10
  have extInProof_69 : LieSubmoduleCondition_2 := r.extInProof_69 e.extInProof e.hU2Impl e.extInProof_7
  have extInProof_70 : MvPolynomialSubgroupCondition := r.extInProof_70 e.hL1Impl e.frameInProof_10
  have extInProof_78 : LieToCCondition := r.extInProof_78 e.hL3 e.frameInProof_10
  have extInProof_72 : LieSubmoduleCondition_4 := r.extInProof_72 e.extInProof_7 e.extInProof_9 e.extInProof_23 extInProof_70 extInProof_78
  have extInProof_67 : HImageDisjointAckConditionCondition := r.extInProof_67 e.extInProof_7 e.extInProof_10 e.extInProof_9 e.extInProof_20 extInProof_72
  have hRootFixIdentity : SubfieldAddSubmonoidCondition := rootFix e.extInProof e.extInProof_82 e.extInProof_96 e.hB2 e.extInProof_99 extInProof_59 extInProof_39 hFrameIdentity_9 extInProof_65 extInProof_84 extInProof_61 extInProof_69 extInProof_67
  have conjInProof_26 := submoduleMatrixInfinitePlace e.hN1 e.extInProof_19 e.extInProof_108 e.extInProof_111 e.extInProof_110 e.extInProof_21 e.extInProof_120 e.extInProof_97 e.extInProof_101 e.extInProof_12 extInProof_74 hInfinitePlaceIdentity_7 hRootFixIdentity
  have hHmapSpanIdentity : IdealMvPolynomialCondition_16 := mvPolynomialZeroLocus e.elimCondition_5 e.extInProof_32 e.extInProof_82 e.extInProof_96 e.frameInProof_28 e.hF1Impl e.hmapSpan e.frameCondition_2
  have extInProof_93 : SubmoduleSubmoduleLieCondition := r.extInProof_93 e.hL2 e.hL3 e.frameInProof_20 e.extInProof_7 e.extInProof_10 e.extInProof_9 e.extInProof_20 e.extInProof_23
  have conjInProof_36 := infinitePlaceInProof_35 go e.extInProof_3 e.extInProof_2 e.extInProof_5 e.extInProof_86 extInProof_40 extInProof_24 extInProof_39 hHmapSpanIdentity hFrameIdentity_9 extInProof_93
  ⟨conjInProof_26, conjInProof_36⟩

end OptimalSubvarieties.UniformizingMaps
end
end

