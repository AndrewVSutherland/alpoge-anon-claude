import P.SiegelModularVarieties.AnalyticDiscs.SubmoduleCondition
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open MvPolynomial (eval)
variable {g g' : ℕ}

theorem subalgebraSubring_2 {a : AnalyticOnNhdBallMapsToKroneckerData g} (ha : a.subalgebraSubring) {f : submoduleInProof_9 g → submoduleInProof_9 g'} (hf : AnalyticOnNhd ℂ f (submoduleInProof_11 g))
    (hm : Set.MapsTo f (submoduleInProof_11 g) (submoduleInProof_11 g')) : (a.map f).subalgebraSubring :=
  ⟨ha.1, hf.comp ha.2.1 ha.2.2, hm.comp ha.2.2⟩

theorem boundCondition_5 {k : ℕ} {a b : AnalyticOnNhdBallMapsToKroneckerData g} (h : BoundCondition InrInlCondition_2 k a b) {f : submoduleInProof_9 g → submoduleInProof_9 g'} (hf : AnalyticOnNhd ℂ f (submoduleInProof_11 g))
    (hm : Set.MapsTo f (submoduleInProof_11 g) (submoduleInProof_11 g')) : BoundCondition InrInlCondition_2 k (a.map f) (b.map f) := by
  obtain ⟨x, rfl, rfl, hx⟩ := h
  refine ⟨fun i => (x i).map f, rfl, rfl, fun i hi => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx i hi
  exact ⟨subalgebraSubring_2 h1 hf hm, subalgebraSubring_2 h2 hf hm, h3, h4, fun t ht => congrArg f (h5 ht)⟩

theorem monoInterSubsetLeft_2 {a b : AnalyticOnNhdBallMapsToKroneckerData g} (ha : a.subalgebraSubring) (hc : b.c = a.c) (hR : b.R = a.R) (h : Set.EqOn a.β b.β (ball a.c a.R)) :
    InrInlCondition_2 a b := by
  have := ha.1
  refine ⟨ha, ⟨hR ▸ ha.1, ?_, ?_⟩, ?_, ?_, h.mono Set.inter_subset_left⟩
  · rw [hc, hR]
    exact ha.2.1.congr isOpen_ball h
  · rw [hc, hR]
    exact ha.2.2.congr h
  · rw [hc, hR, sub_self, norm_zero, min_self]
    positivity
  · rw [hc, hR, sub_self, sub_self, abs_zero, norm_zero]

theorem subMemSubmodule : MatrixAnalyticOnNhdCondition_2 := by
  intro j2Impl hValuationSubringGtPowerSeries specialisesElim ha2Impl valuationEqOne_5 g k a ha
  obtain ⟨C, -, hE⟩ := valuationEqOne_5 g
  have hs : ∀ b : AnalyticOnNhdBallMapsToKroneckerData g, b.subalgebraSubring → sym (b.β b.c) ∈ pNeEval g := fun b hb => hb.2.2 (mem_ball_self hb.1)
  have two : ∀ b b' : AnalyticOnNhdBallMapsToKroneckerData g, InrInlCondition_2 b b' → Eqv 2 (sym (b.β b.c)) (sym (b'.β b'.c)) := by
    rintro b b' ⟨h1, h2, h3, -, h5⟩
    have hR := h1.1
    have h6Impl : ‖b'.c - b.c‖ ≤ b.R / 10 := by
      rw [norm_sub_rev]
      exact h3.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    have h7 : b'.c ∈ ball b.c b.R := by
      rw [mem_ball, dist_eq_norm]
      linarith
    have h8Impl := ha2Impl g b h1 _ h7
    rw [h5 ⟨h7, mem_ball_self h2.1⟩] at h8Impl
    have h9Impl := norm_nonneg (b'.c - b.c)
    refine (((hE _ (hs b h1)).2.2.2 _ (hs b' h2)).2 _ ?_ h8Impl).2.1 2 ?_
    · rw [le_div_iff₀ (by linarith)]
      linarith
    · rw [div_le_iff₀ (by linarith)]
      linarith
  refine ⟨fun b hb => ?_, fun b => monoInterSubsetLeft_2 ha, fun G _ ρ A m γ hA ⟨L, hL, locInProof_63, hγ⟩ => ?_⟩
  · have key : b.subalgebraSubring ∧ Eqv (2 ^ k) (sym (a.β a.c)) (sym (b.β b.c)) := by
      obtain ⟨x, rfl, rfl, hx⟩ := hb
      induction k with
      | zero => exact ⟨ha, by simpa using (hE _ (hs _ ha)).2.2.1⟩
      | succ k ih =>
        obtain ⟨h1, h2⟩ := ih fun i hi => hx i (by omega)
        have h3 := hx k (by omega)
        refine ⟨h3.2.1, ?_⟩
        rw [pow_succ]
        exact (((hE _ (hs _ ha)).2.2.2 _ (hs _ h1)).2 _ (one_le_pow₀ one_le_two) h2).2.2.1 2 _ zero_le_two
          (two _ _ h3)
    exact ⟨key.1, key.2, fun g' f hf hm => ⟨subalgebraSubring_2 ha hf hm, boundCondition_5 hb hf hm⟩⟩
  have han : ∀ δ : submoduleAddSubmonoid g, AnalyticOnNhd ℂ (submoduleInProof_13 δ) (submoduleInProof_11 g) := fun δ => ((hValuationSubringGtPowerSeries g).2.2 δ).1
  have hmp : ∀ δ : submoduleAddSubmonoid g, Set.MapsTo (submoduleInProof_13 δ) (submoduleInProof_11 g) (submoduleInProof_11 g) := fun δ v hvImpl => ((j2Impl g).2.2.2 δ v hvImpl).2.1
  have one : ∀ b b' : AnalyticOnNhdBallMapsToKroneckerData g, InrInlCondition_2 b b' → BoundCondition InrInlCondition_2 1 b b' := fun b b' => (specialisesElim _ _ InrInlCondition_2 (InrInlCondition_2 (g := g)) 0 0 b b' b).2.2.2.1.1
  have cat : ∀ (i j : ℕ) (b b' b'' : AnalyticOnNhdBallMapsToKroneckerData g), BoundCondition InrInlCondition_2 i b b' → BoundCondition InrInlCondition_2 j b' b'' → BoundCondition InrInlCondition_2 (i + j) b b'' :=
    fun i j b b' b'' => (specialisesElim _ _ InrInlCondition_2 (InrInlCondition_2 (g := g)) i j b b' b'').2.1
  have key : BoundCondition InrInlCondition_2 (L.length * (k + 1) + 1) a (a.map (submoduleInProof_13 (ρ L.prod))) := by
    clear hL hγ
    induction L with
    | nil =>
      simp only [List.length_nil, zero_mul, zero_add, List.prod_nil, map_one]
      exact one _ _ (monoInterSubsetLeft_2 ha rfl rfl fun t ht => ((j2Impl g).2.2.1 _ (ha.2.2 ht)).symm)
    | cons δ L ih =>
      have h1 := boundCondition_5 (ih fun x hx => locInProof_63 x (List.mem_cons_of_mem _ hx)) (han (ρ δ)) (hmp _)
      have h2 : InrInlCondition_2 ((a.map (submoduleInProof_13 (ρ L.prod))).map (submoduleInProof_13 (ρ δ))) (a.map (submoduleInProof_13 (ρ δ * ρ L.prod))) :=
        monoInterSubsetLeft_2 (subalgebraSubring_2 (subalgebraSubring_2 ha (han _) (hmp _)) (han _) (hmp _)) rfl rfl fun t ht =>
          (((j2Impl g).2.2.2 _ _ (ha.2.2 ht)).2.2.2 _).symm
      have h3 := cat _ _ _ _ _ (cat _ _ _ _ _ (hA δ (locInProof_63 δ List.mem_cons_self)) h1) (one _ _ h2)
      rw [List.prod_cons, map_mul, List.length_cons]
      convert h3 using 1
      ring
  subst hγ
  exact (specialisesElim _ _ InrInlCondition_2 (InrInlCondition_2 (g := g)) _ _ a _ a).1 (by gcongr)
    (monoInterSubsetLeft_2 (subalgebraSubring_2 ha (han _) (hmp _)) rfl rfl fun _ _ => rfl) key

end SiegelModularVarieties.GaloisOrbitLemmas
