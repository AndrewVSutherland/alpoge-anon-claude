import Mathlib
import P.SiegelModularVarieties.EtaleCoordinates.SymFderiv
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.SequenceOfBlowupsCondition
open Matrix Complex Filter Topology Metric

variable {g : ℕ}

private theorem aevalIdentityEqCard_5 (M : ℕ) (T : Finset (toLexInProof g M)) (τ τ' : Pt g) (s : ℂ)
    (h : spanBound M τ' = s • spanBound M τ) : aevalIdentity_3 M T τ' = s ^ T.card * aevalIdentity_3 M T τ := by
  unfold aevalIdentity_3
  rw [h]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const]

private theorem analyticOnNhdGtSpanBound (coreInProof_12 : SubmoduleSymCondition) (M : ℕ) (c : toLexInProof g M) :
    AnalyticOnNhd ℂ (fun v : submoduleInProof_9 g => spanBound M (sym v) c) (submoduleInProof_11 g) :=
  (coreInProof_12 g fun i => ((c i : ℕ) : ℚ) / M).1.1

private theorem analyticOnNhdGtAevalIdentity_2 (coreInProof_12 : SubmoduleSymCondition) (M : ℕ) (T : Finset (toLexInProof g M)) :
    AnalyticOnNhd ℂ (fun v : submoduleInProof_9 g => aevalIdentity_3 M T (sym v)) (submoduleInProof_11 g) := fun v hvImpl => by
  unfold aevalIdentity_3
  exact Finset.analyticAt_fun_prod T fun c _ => analyticOnNhdGtSpanBound coreInProof_12 M c v hvImpl

private theorem continuousOnGtSpanBound (coreInProof_12 : SubmoduleSymCondition) (M : ℕ) :
    ContinuousOn (fun v : submoduleInProof_9 g => spanBound M (sym v)) (submoduleInProof_11 g) :=
  continuousOn_pi.2 fun c => (analyticOnNhdGtSpanBound coreInProof_12 M c).continuousOn

private theorem continuousInProof_83 : Continuous (isTranscendenceBasisEqTrdeg (g := g)) := by
  unfold isTranscendenceBasisEqTrdeg
  fun_prop

theorem locHcard : LieSubringCondition := by
  intro a2 loc j2Impl exactsSubmoduleIdentity hValuationSubringGtPowerSeries coreInProof_12 maxLeMaxRightMap g M 𝒯 hL c₀ T hT
  have hcard : T.card = 4 ^ g := by
    obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := id hL
    exact hB.card T hT
  refine ⟨⟨adjoinLeSubmodule g M, submoduleInProof M c₀ T, elimSpanBound M c₀ T, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · have h1 := (analyticOnNhdGtSpanBound coreInProof_12 M c₀).continuousOn
    have h2 := (analyticOnNhdGtAevalIdentity_2 coreInProof_12 M T).continuousOn
    have h := (h1.mul h2).isOpen_inter_preimage (hValuationSubringGtPowerSeries g).1 (isOpen_compl_singleton (x := (0 : ℂ)))
    convert h using 1
    ext v
    simp only [submoduleInProof, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_singleton_iff,
      Pi.mul_apply, mul_ne_zero_iff]
  · intro γ _ v hvImpl
    exact ((j2Impl g).2.2.2 γ v hvImpl.1).1
  · intro γ hγ v hvImpl
    obtain ⟨hvH, h0, hχ⟩ := hvImpl
    have hd := (j2Impl g).2.2.2 γ v hvH
    have hsym : sym (submoduleInProof_13 γ v) = arithmeticActionImpl γ.1 (sym v) := ((exactsSubmoduleIdentity g v).2 γ hd.1).2.1
    obtain ⟨s, hs, hsvImpl⟩ := ((a2 g M 𝒯 hL).1 γ).1 hγ (sym v) hvH
    have hn : spanBound M (sym (submoduleInProof_13 γ v)) = s • spanBound M (sym v) := by rw [hsym, hsvImpl]
    have hχ' := aevalIdentityEqCard_5 M T _ _ s hn
    have hc0 : spanBound M (sym (submoduleInProof_13 γ v)) c₀ = s * spanBound M (sym v) c₀ := by rw [hn]; rfl
    refine ⟨⟨hd.2.1, ?_, ?_⟩, ?_⟩
    · rw [hc0]; exact mul_ne_zero hs h0
    · rw [hχ']; exact mul_ne_zero (pow_ne_zero _ hs) hχ
    · funext j
      cases j with
      | none =>
        simp only [elimSpanBound, Option.elim, hc0, hχ', hcard]
        rw [mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ hs)]
      | some c =>
        simp only [elimSpanBound, Option.elim, matrixIdentity_3, hn, Pi.smul_apply, smul_eq_mul]
        rw [mul_div_mul_left _ _ hs]
  · intro v hvImpl
    obtain ⟨hvH, h0, hχ⟩ := hvImpl
    rw [analyticAt_pi_iff]
    intro j
    cases j with
    | none =>
      exact ((analyticOnNhdGtSpanBound coreInProof_12 M c₀ v hvH).pow _).div (analyticOnNhdGtAevalIdentity_2 coreInProof_12 M T v hvH) hχ
    | some c =>
      exact (analyticOnNhdGtSpanBound coreInProof_12 M c v hvH).div (analyticOnNhdGtSpanBound coreInProof_12 M c₀ v hvH) h0
  · intro v hvImpl
    obtain ⟨f, hf⟩ := maxLeMaxRightMap g M 𝒯 hL c₀ v hvImpl.1 hvImpl.2.1
    exact ⟨fun p => some (f p), hf⟩
  · intro K hK
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
    set R : ℝ := max R₀ 1
    have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
    obtain ⟨K₀, hReps, hLoc_6, hK₀⟩ := loc g M 𝒯 hL (R ^ (4 ^ g + 1))⁻¹ (by positivity)
    have hS : IsCompact (isTranscendenceBasisEqTrdeg '' K₀) := hLoc_6.image continuousInProof_83
    have hCoeffInProof_8 : isTranscendenceBasisEqTrdeg '' K₀ ⊆ submoduleInProof_11 g := by
      rintro _ ⟨τ, hτ, rfl⟩
      show sym (isTranscendenceBasisEqTrdeg τ) ∈ pNeEval g
      rw [(j2Impl g).1 τ (hReps hτ)]
      exact hReps hτ
    let F : submoduleInProof_9 g → ℝ := fun w => (R * ‖spanBound M (sym w) c₀‖ - ‖spanBound M (sym w)‖) ⊓
      (R * ‖aevalIdentity_3 M T (sym w)‖ - ‖spanBound M (sym w) c₀‖ ^ 4 ^ g)
    have hF : ContinuousOn F (submoduleInProof_11 g) := by
      have h1 := (analyticOnNhdGtSpanBound coreInProof_12 M c₀).continuousOn
      have h2 := (analyticOnNhdGtAevalIdentity_2 coreInProof_12 M T).continuousOn
      have h3 := continuousOnGtSpanBound coreInProof_12 M (g := g)
      exact ContinuousOn.inf ((continuousOn_const.mul h1.norm).sub h3.norm)
        ((continuousOn_const.mul h2.norm).sub (h1.norm.pow _))
    refine ⟨isTranscendenceBasisEqTrdeg '' K₀ ∩ F ⁻¹' Set.Ici 0, ?_, ?_, ?_⟩
    · rintro w ⟨hw, hContinuousIdentity⟩
      have hwH := hCoeffInProof_8 hw
      simp only [F, Set.mem_preimage, Set.mem_Ici, le_inf_iff, sub_nonneg] at hContinuousIdentity
      obtain ⟨hθ, hχ⟩ := hContinuousIdentity
      have hNeInProof : spanBound M (sym w) ≠ 0 := (a2 g M 𝒯 hL).2.2.2.1 (sym w) hwH
      have h0 : spanBound M (sym w) c₀ ≠ 0 := by
        intro h
        rw [h, norm_zero, mul_zero] at hθ
        exact hNeInProof (norm_le_zero_iff.1 hθ)
      refine ⟨hwH, h0, fun h => ?_⟩
      rw [h, norm_zero, mul_zero] at hχ
      have hz : ‖spanBound M (sym w) c₀‖ ^ 4 ^ g = 0 := le_antisymm hχ (by positivity)
      exact h0 (norm_eq_zero.1 ((pow_eq_zero_iff').1 hz).1)
    · exact hS.of_isClosed_subset
        (ContinuousOn.preimage_isClosed_of_isClosed (hF.mono hCoeffInProof_8) hS.isClosed isClosed_Ici)
        Set.inter_subset_left
    · intro v hvImpl hxK
      obtain ⟨hvH, h0, hχ⟩ := hvImpl
      have hb : ∀ j, ‖elimSpanBound M c₀ T v j‖ ≤ R := fun j =>
        (norm_le_pi_norm _ j).trans ((hR₀ _ hxK).trans (le_max_left _ _))
      have hθ : ‖spanBound M (sym v)‖ ≤ R * ‖spanBound M (sym v) c₀‖ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_
        have := hb (some c)
        simp only [elimSpanBound, Option.elim, matrixIdentity_3, norm_div] at this
        rwa [div_le_iff₀ (norm_pos_iff.2 h0)] at this
      have hSpanBoundEqBy : ‖spanBound M (sym v) c₀‖ ^ 4 ^ g ≤ R * ‖aevalIdentity_3 M T (sym v)‖ := by
        have := hb none
        simp only [elimSpanBound, Option.elim, norm_div, norm_pow] at this
        rwa [div_le_iff₀ (norm_pos_iff.2 hχ)] at this
      have hε : (R ^ (4 ^ g + 1))⁻¹ * ‖spanBound M (sym v)‖ ^ 4 ^ g ≤ ‖aevalIdentity_3 M T (sym v)‖ := by
        rw [inv_mul_le_iff₀ (by positivity)]
        calc ‖spanBound M (sym v)‖ ^ 4 ^ g ≤ (R * ‖spanBound M (sym v) c₀‖) ^ 4 ^ g :=
              pow_le_pow_left₀ (norm_nonneg _) hθ _
          _ = R ^ 4 ^ g * ‖spanBound M (sym v) c₀‖ ^ 4 ^ g := mul_pow _ _ _
          _ ≤ R ^ 4 ^ g * (R * ‖aevalIdentity_3 M T (sym v)‖) :=
              mul_le_mul_of_nonneg_left hSpanBoundEqBy (by positivity)
          _ = R ^ (4 ^ g + 1) * ‖aevalIdentity_3 M T (sym v)‖ := by ring
      obtain ⟨γ, hγ, τ', hSym_6, hτ⟩ := hK₀ T hT (sym v) hvH hε
      have hInvPowIdentity := hReps hSym_6
      have hw : sym (isTranscendenceBasisEqTrdeg τ') = τ' := (j2Impl g).1 τ' hInvPowIdentity
      have hwH : isTranscendenceBasisEqTrdeg τ' ∈ submoduleInProof_11 g := by
        show sym (isTranscendenceBasisEqTrdeg τ') ∈ pNeEval g
        rw [hw]
        exact hInvPowIdentity
      have hact : submoduleInProof_13 γ (isTranscendenceBasisEqTrdeg τ') = v := by
        unfold submoduleInProof_13
        rw [hw, ← hτ]
        exact ((j2Impl g).2.1 v).1
      refine ⟨γ⁻¹, inv_mem hγ, ?_⟩
      have hinv : submoduleInProof_13 γ⁻¹ v = isTranscendenceBasisEqTrdeg τ' := by
        rw [← hact, ← ((j2Impl g).2.2.2 γ (isTranscendenceBasisEqTrdeg τ') hwH).2.2.2 γ⁻¹, inv_mul_cancel, (j2Impl g).2.2.1 _ hwH]
      rw [hinv]
      obtain ⟨s, hs, hsvImpl⟩ := ((a2 g M 𝒯 hL).1 γ).1 hγ τ' hInvPowIdentity
      rw [← hτ] at hsvImpl
      have hχs := aevalIdentityEqCard_5 M T _ _ s hsvImpl
      have hs0 : 0 < ‖s‖ := norm_pos_iff.2 hs
      refine ⟨⟨τ', hSym_6, rfl⟩, ?_⟩
      simp only [F, Set.mem_preimage, Set.mem_Ici, le_inf_iff, sub_nonneg]
      rw [hw]
      rw [hsvImpl, norm_smul, Pi.smul_apply, smul_eq_mul, norm_mul] at hθ
      rw [hsvImpl, hχs, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_pow, hcard, mul_pow] at hSpanBoundEqBy
      constructor
      · refine le_of_mul_le_mul_left ?_ hs0
        calc ‖s‖ * ‖spanBound M τ'‖ ≤ R * (‖s‖ * ‖spanBound M τ' c₀‖) := hθ
          _ = ‖s‖ * (R * ‖spanBound M τ' c₀‖) := by ring
      · refine le_of_mul_le_mul_left ?_ (pow_pos hs0 (4 ^ g))
        calc ‖s‖ ^ 4 ^ g * ‖spanBound M τ' c₀‖ ^ 4 ^ g ≤ R * (‖s‖ ^ 4 ^ g * ‖aevalIdentity_3 M T τ'‖) := hSpanBoundEqBy
          _ = ‖s‖ ^ 4 ^ g * (R * ‖aevalIdentity_3 M T τ'‖) := by ring

end SiegelModularVarieties.SequenceOfBlowupsCondition
