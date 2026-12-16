import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.ValuationBoundCanonicalHeights
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem prodNeElimCard {A κ : Type} {θ : A → κ → ℂ} (c₀ : κ) (𝒰 : Finset κ) {T T' : A} (h : IdealIndRenameBindData (θ T) (θ T')) :
    (∏ k ∈ 𝒰, θ T k ≠ 0 → ∏ k ∈ 𝒰, θ T' k ≠ 0) ∧ elimCard_2 θ c₀ 𝒰 T' = elimCard_2 θ c₀ 𝒰 T := by
  obtain ⟨s, hs, h⟩ := h
  have h1 : ∏ k ∈ 𝒰, θ T' k = s ^ 𝒰.card * ∏ k ∈ 𝒰, θ T k := by
    simp only [h, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const]
  refine ⟨fun h0 => h1 ▸ mul_ne_zero (pow_ne_zero _ hs) h0, funext ?_⟩
  rintro (_ | k)
  · show θ T' c₀ ^ _ / _ = θ T c₀ ^ _ / _
    rw [h1, h, Pi.smul_apply, smul_eq_mul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ hs)]
  · show θ T' k / θ T' c₀ = θ T k / θ T c₀
    rw [h, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hs]

theorem pairIdentityValuationBound : SubmoduleSpanBoundCondition_2 := by
  intro l2Impl charZeroSymplecticGroup connInProof_3 detFinsuppIdentity symInProof_5 exactsSubmoduleIdentity submoduleInProof_8 cl analyticAtAnalyticAtConst pairIdentity_2 valuationBound g r M c 𝒯 hG
  classical
  have hB := submoduleInProof_8 g r M c 𝒯 hG
  obtain ⟨hopImpl, hcvImpl, 𝓗, hH, -, -, intermediateFieldAdjoin_53, -⟩ := valuationBound g r
  have hA : ∀ k, AnalyticOnNhd ℂ (fun v => co M (sym v) k) (submoduleZModIdentity g r) := fun k => ((hH _).1 (intermediateFieldAdjoin_53 M k)).1
  have chartImpl : ∀ c₀, ∀ v ∈ submoduleZModIdentity g r, co M (sym v) c₀ ≠ 0 → ∃ f : matrixInProof_34 (g + r) → elimAddCases g r M,
      Function.Injective (fderiv ℂ (fun y p => F.totalDegreeEqAeval (co M) c₀ (sym y) (f p)) v) := fun c₀ v hvImpl h0 => by
    have hR : ∀ k, DifferentiableAt ℂ (fun y => F.totalDegreeEqAeval (co M) c₀ (sym y) k) v := fun k =>
      ((hA k v hvImpl).div (hA c₀ v hvImpl) h0).differentiableAt
    obtain ⟨f, hf⟩ := zEqZero
      (fun k => (fderiv ℂ (fun y => F.totalDegreeEqAeval (co M) c₀ (sym y) k) v : submoduleInProof_9 (g + r) →ₗ[ℂ] ℂ)) fun z hz => by
        refine vEqW ((hB.imm (sym v) hvImpl (sym z) (fderiv ℂ (fun y => co M (sym y) c₀) v z / co M (sym v) c₀)
          (symIdentity_13 z) fun k => ?_).trans submoduleInProof_100.map_zero.symm)
        have h1 := derivEqFderiv (hA k v hvImpl).differentiableAt (sym z)
        have h2 : ∀ t : ℂ, sym (isTranscendenceBasisEqTrdeg (sym v + t • sym z)) = sym v + t • sym z := fun t =>
          symIdentity_2 (by rw [transpose_add, transpose_smul, symIdentity_13, symIdentity_13])
        have h3 : (fun y => co M (sym y) k) =ᶠ[𝓝 v] (fun y => F.totalDegreeEqAeval (co M) c₀ (sym y) k) * fun y => co M (sym y) c₀ :=
          ((hA c₀ v hvImpl).continuousAt.eventually_ne h0).mono fun y hy => (div_mul_cancel₀ _ hy).symm
        simp only [h2, symEqV] at h1
        rw [h1, h3.fderiv_eq, fderiv_mul (hR k) (hA c₀ v hvImpl).differentiableAt]
        have h4 : fderiv ℂ (fun y => F.totalDegreeEqAeval (co M) c₀ (sym y) k) v z = 0 := hz k
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, h4]
        unfold F.totalDegreeEqAeval
        ring
    refine ⟨f, ?_⟩
    rw [fderiv_pi fun p => hR (f p)]
    exact (injective_iff_map_eq_zero _).2 fun z hz => hf z fun p => congrFun hz p
  refine ⟨chartImpl, fun 𝒰 hbig c₀ hc₀ => ?_⟩
  set Ω : Set (submoduleInProof_9 (g + r)) := sym ⁻¹' elimCard_4 (detEqUniv g r) (co M) 𝒰 with mvPowerSeriesPderiv
  have hπ : AnalyticOnNhd ℂ (fun v => ∏ k ∈ 𝒰, co M (sym v) k) (submoduleZModIdentity g r) := ((hH _).1 (prodMembership_8 _ fun k => intermediateFieldAdjoin_53 M k)).1
  have hNeInProof : ∀ v ∈ Ω, co M (sym v) c₀ ≠ 0 := fun v hvImpl => Finset.prod_ne_zero_iff.1 hvImpl.2 _ hc₀
  have hden : ∀ γ ∈ subgroupInProof_5 g r M, ∀ v ∈ submoduleZModIdentity g r, (den γ.1 (sym v)).det ≠ 0 := fun γ hγ v hvImpl => by
    obtain ⟨-, γ₀, -, -, h, -⟩ := (charZeroSymplecticGroup g r).2.2.1 γ ((hB.mem γ).1 hγ).1
    rw [(connInProof_3 g r).2.2.1 γ ((hB.mem γ).1 hγ).1, ← h]
    exact (((l2Impl g).2.1 γ₀).2 _ hvImpl.2).1
  have hst : ∀ γ ∈ subgroupInProof_5 g r M, ∀ v ∈ Ω, submoduleInProof_13 γ v ∈ Ω ∧ elimCard_2 (co M) c₀ 𝒰 (sym (submoduleInProof_13 γ v)) = elimCard_2 (co M) c₀ 𝒰 (sym v) := by
    intro γ hγ v hvImpl
    obtain ⟨h1, h2⟩ := (hB.mem γ).1 hγ
    obtain ⟨h3, h4⟩ := prodNeElimCard c₀ 𝒰 (h2 _ hvImpl.1)
    rw [mvPowerSeriesPderiv, Set.mem_preimage, ((exactsSubmoduleIdentity _ v).2 γ (hden γ hγ v hvImpl.1)).2.1]
    refine ⟨⟨?_, h3 hvImpl.2⟩, h4⟩
    rw [(l2Impl _).1]
    exact ((detFinsuppIdentity g r _ hvImpl.1).2.2.2 _ ((charZeroSymplecticGroup g r).2.2.1 γ h1).1).1
  have hcrImpl : ∀ T ∈ detEqUniv g r, isTranscendenceBasisEqTrdeg T ∈ submoduleZModIdentity g r := fun T h => by show sym _ ∈ detEqUniv g r; rwa [symIdentity_2 h.1]
  refine ⟨⟨subgroupInProof_5 g r M, Ω, fun v => elimCard_2 (co M) c₀ 𝒰 (sym v),
    isOpen_iff_mem_nhds.2 fun v hvImpl => Filter.Eventually.and (hopImpl.mem_nhds hvImpl.1)
      ((hπ v hvImpl.1).continuousAt.eventually_ne hvImpl.2), fun γ hγ v hvImpl => hden γ hγ v hvImpl.1, hst,
    fun v hvImpl => analyticAt_pi_iff.2 ?_, fun v hvImpl => (chartImpl c₀ v hvImpl.1 (hNeInProof v hvImpl)).elim fun f hf => ⟨fun p => some (f p), hf⟩,
    fun K hK => ?_⟩, ⟨rfl, rfl, rfl⟩, ⟨fun γ hγ => ⟨((hB.mem γ).1 hγ).1, ?_⟩, fun v hvImpl => hvImpl.1, ?_,
      fun v hvImpl v' hv' h => ?_, analyticAtAnalyticAtConst _ _ _ hopImpl hcvImpl hπ⟩, fun hValuePos_34 => ?_⟩
  · rintro (_ | k)
    exacts [((hA c₀ v hvImpl.1).pow _).div (hπ v hvImpl.1) hvImpl.2, (hA k v hvImpl.1).div (hA c₀ v hvImpl.1) (hNeInProof v hvImpl)]
  · obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    obtain ⟨K', hK1, hK2, subgroupInProof_124⟩ := hB.proper {y ∈ closedBall 0 R | 1 ≤ R * ‖∏ k ∈ 𝒰, y k‖}
      ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_closedBall.isClosed_le (by fun_prop) (by fun_prop))
        fun _ h => h.1) fun y hy => prodNeZeroIffImp hbig fun h0 => by
          have := hy.2
          rw [h0, norm_zero, mul_zero] at this
          exact absurd this (by norm_num)
    have hc : IsCompact (isTranscendenceBasisEqTrdeg '' K') := hK2.image (continuous_pi fun p => continuous_apply_apply p.1.1 p.1.2)
    have hsub : isTranscendenceBasisEqTrdeg '' K' ⊆ submoduleZModIdentity g r := by
      rintro _ ⟨T, hT, rfl⟩
      exact hcrImpl T (hK1 hT)
    refine ⟨{v ∈ isTranscendenceBasisEqTrdeg '' K' | ‖co M (sym v)‖ ^ 𝒰.card ≤
      ((2 + R) ^ (𝒰.card + 1)) ^ 𝒰.card * ‖∏ k ∈ 𝒰, co M (sym v) k‖}, fun v hvImpl => ⟨hsub hvImpl.1, fun h0 => ?_⟩,
      hc.of_isClosed_subset (hc.isClosed.isClosed_le
        (((continuousOn_pi.2 fun k => (hA k).continuousOn.mono hsub).norm).pow _)
        (continuousOn_const.mul (hπ.continuousOn.mono hsub).norm)) fun _ h => h.1, fun v hvImpl hx => ?_⟩
    · obtain ⟨j, hj⟩ := (hB.off _ (hsub hvImpl.1)).2 none
      have := hvImpl.2
      rw [h0, norm_zero, mul_zero] at this
      exact absurd this (not_le.2 (pow_pos (norm_pos_iff.2 fun h => hj (congrFun h _)) _))
    · have hle : ∀ j, ‖elimCard_2 (co M) c₀ 𝒰 (sym v) j‖ ≤ R := fun j => (norm_le_pi_norm _ j).trans (hR _ hx)
      obtain ⟨γ, hγ, T, hT, h1⟩ := subgroupInProof_124 _ hvImpl.1 (co M (sym v) c₀)⁻¹ ⟨by
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hR _ hx))]
        exact fun k => (congrArg norm (div_eq_inv_mul _ _)).symm.trans_le (hle (some k)), by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hle none) (norm_nonneg _))
        have h2 := hNeInProof v hvImpl
        have h3 := hvImpl.2
        rw [← norm_mul, ← norm_one (α := ℂ)]
        congr 1
        simp only [elimCard_2, Option.elim, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, inv_pow]
        field_simp⟩
      have h2 : submoduleInProof_13 γ⁻¹ v = isTranscendenceBasisEqTrdeg T := by
        have h3 := (exactsSubmoduleIdentity _ (isTranscendenceBasisEqTrdeg T)).2 γ (hden γ hγ _ (hcrImpl T (hK1 hT)))
        rw [vEqW (v := v) (h1.trans (by rw [h3.2.1, symIdentity_2 (hK1 hT).1])), ← (h3.2.2.2 γ⁻¹).2, inv_mul_cancel,
          (exactsSubmoduleIdentity _ _).1]
      obtain ⟨h4, h5⟩ := hst γ⁻¹ ((subgroupInProof_5 g r M).inv_mem hγ) v hvImpl
      refine ⟨γ⁻¹, (subgroupInProof_5 g r M).inv_mem hγ, ⟨T, hT, h2.symm⟩, ?_⟩
      rw [norm_prod, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k hk => 
        ((normLeElimCard (X := detEqUniv g r) (θ := co M) (T := sym (submoduleInProof_13 γ⁻¹ v)) hc₀ h4).2 k hk).trans ?_
      rw [h5]
      gcongr
      exact hR _ hx
  · have hd : ((4 : ℕ) : ℤ) ∣ ((2 * M : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 (hG.maxIdentity.2.1.mul_left 2)
    exact (hB.idealIdentity_2 γ hγ).1.imp (fun h i j => hd.trans (h i j)) fun h i j => hd.trans (h.2 i j)
  · obtain ⟨C, hC⟩ := hB.matrixEqFinitePlace
    refine ⟨C * (((𝒰.card + 1) * 4 ^ g : ℕ) : ℝ), fun v hvImpl i j => ?_⟩
    obtain ⟨-, h2⟩ := normLeElimCard (X := detEqUniv g r) (θ := co M) (T := sym v) hc₀ hvImpl
    obtain ⟨T, hT, hT'⟩ := hbig.1
    rw [mul_assoc, ← Real.log_pow]
    have hR2Impl : 2 ≤ 2 + ‖elimCard_2 (co M) c₀ 𝒰 (sym v)‖ := le_add_of_nonneg_right (norm_nonneg _)
    refine hC _ hvImpl.1 T hT _ (hR2Impl.trans (le_self_pow₀ (by linarith) (by positivity))) ?_ (fun o => ?_) i j
    · rw [pow_mul, ← hG.base.card T hT, norm_prod, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => h2 _ (hT' j hj)
    · obtain ⟨j, hj⟩ := hbig.2 o
      exact (h2 _ hj).trans (mul_le_mul (pow_le_pow_right₀ (by linarith) (Nat.le_mul_of_pos_right _ (by positivity)))
        (norm_le_pi_norm (fun c => co M (sym v) (o, c)) j) (norm_nonneg _) (by positivity))
  · obtain ⟨γ, hγ, h1⟩ := hB.sep _ hvImpl.1 _ hv'.1 ⟨co M (sym v') c₀ / co M (sym v) c₀,
      div_ne_zero (hNeInProof _ hv') (hNeInProof _ hvImpl), funext fun k => by
        have h3 : co M (sym v) k / _ = co M (sym v') k / _ := congrFun h (some k)
        rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, h3, div_mul_cancel₀ _ (hNeInProof _ hv')]⟩
    exact ⟨γ, hγ, by rw [submoduleInProof_13, ← h1, symEqV]⟩
  · obtain ⟨v0, hv0Impl : v0 ∈ Ω⟩ := hValuePos_34
    obtain ⟨𝔭, -, hWeightedHomogeneousComponent⟩ := (symInProof_5 g r).2.1
    obtain ⟨P, hP, hZImpl, hiff⟩ := (pairIdentity_2 _ _ (detEqUniv g r) (co M) 𝒰 _ hc₀).2 (fun x hx0 hrel => by
      have := (cl g r M c 𝒯 hG 𝔭 _ (hWeightedHomogeneousComponent _ hv0Impl.1).1).2.2.2 x (prodNeZeroIffImp hbig hx0)
      rw [(hWeightedHomogeneousComponent _ hv0Impl.1).2.1] at this
      exact this hrel) (detEqUniv g r) ⟨⟨∅, Set.empty_subset _, by simp⟩, ⟨_, hv0Impl.1⟩, by
        rintro _ _ ⟨𝒴, interiorInProof_4, rfl⟩ ⟨𝒵, hIsClosedEqEmpty, rfl⟩ hU
        refine or_iff_not_imp_left.2 fun hn T' hT' => ⟨hT', fun Φ' latticeInProof_18 => ?_⟩
        obtain ⟨T, hT, hn⟩ := Set.not_subset.1 hn
        obtain ⟨Φ, hΦ, h0⟩ : ∃ Φ ∈ 𝒴, Φ T ≠ 0 := by
          by_contra h
          exact hn ⟨hT, fun Φ hΦ => by_contra fun h1 => h ⟨Φ, hΦ, h1⟩⟩
        have han : ∀ Ψ ∈ F.isHomogeneousIdentity (co (g := g) (r := r) M), AnalyticOnNhd ℂ (fun v => Ψ (sym v)) (submoduleZModIdentity g r) := by
          rintro _ ⟨k, Q, -, -, rfl⟩ v hvImpl
          exact AnalyticAt.aeval_mvPolynomial (fun k => hA k v hvImpl) Q
        have := (han Φ' (hIsClosedEqEmpty latticeInProof_18)).eqOn_zero_of_preconnected_of_eventuallyEq_zero hcvImpl.isPreconnected (hcrImpl T hT) (by
          filter_upwards [hopImpl.mem_nhds (hcrImpl T hT), (han Φ (interiorInProof_4 hΦ) _ (hcrImpl T hT)).continuousAt.eventually_ne
            (by rwa [symIdentity_2 hT.1])] with y h1 h2
          exact ((hU h1).resolve_left fun h3 => h2 (h3.2 Φ hΦ)).2 Φ' latticeInProof_18) (hcrImpl T' hT')
        rw [← symIdentity_2 hT'.1]
        exact this⟩ ⟨_, hv0Impl.1, hv0Impl⟩
    refine ⟨P, hP, Set.Subset.antisymm (fun z hz => ?_) ?_⟩
    · obtain ⟨T, hT, rfl⟩ := hZImpl hz
      exact ⟨isTranscendenceBasisEqTrdeg T, by show sym _ ∈ elimCard_4 _ _ _; rwa [symIdentity_2 hT.1.1], by simp only [symIdentity_2 hT.1.1]⟩
    · rintro _ ⟨v, hvImpl, rfl⟩
      exact (hiff _ hvImpl).2 hvImpl.1

end OptimalSubvarieties.UniformizingMaps
