import P.MilnorWoodMethod.RootMonodromy.BirationalData

noncomputable section

open Set Filter Topology Metric Polynomial

namespace Arithmetic.MilnorWood.RootMonodromy

variable {k d : ℕ}

private lemma coeffIdentity_47 (b : Fin d → ℂ) (n : ℕ) :
    (orderEqLeadingCoeff b).coeff n = if h : n < d then b ⟨n, h⟩ else if n = d then 1 else 0 := by
  simp only [orderEqLeadingCoeff, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases h : n < d
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp [h, h.ne]
    · intro i _ hi
      simp only [ite_eq_right_iff]
      intro hn
      exact absurd (Fin.ext hn.symm) hi
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro i _
      simp only [ite_eq_right_iff]
      intro hn
      exact absurd (hn ▸ i.2) h

private lemma natDegreeEqD (b : Fin d → ℂ) : (orderEqLeadingCoeff b).natDegree = d := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    have h1 : ¬N < d := by omega
    have h2 : N ≠ d := by omega
    simp [coeffIdentity_47, h1, h2]
  · apply le_natDegree_of_ne_zero
    simp [coeffIdentity_47]

private lemma evalIffEqScaleRoots_2 (κ : ℂ) (u : ComputableIrreducibleCondition k d) :
    orderEqLeadingCoeff (ComputableIrreducibleCondition.evalIff κ u).2 = (orderEqLeadingCoeff u.2).scaleRoots (κ ^ k) := by
  ext n
  rw [coeff_scaleRoots, natDegreeEqD, coeffIdentity_47, coeffIdentity_47]
  split_ifs with h h'
  · simp only [ComputableIrreducibleCondition.evalIff]
    rw [← pow_mul]
    ring
  · simp [h']
  · simp

private lemma natDegreeEqK (u : ComputableIrreducibleCondition k d) (T : ℂ) : (u.F T).natDegree = k := by
  have hle : (u.F T).natDegree ≤ k := by
    unfold ComputableIrreducibleCondition.F
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le (natDegree_X_pow_le _) (by simp))) ?_)
    exact natDegree_sum_le_of_forall_le _ _ fun p _ =>
      (natDegree_C_mul_X_pow_le _ _).trans p.1.2.is_lt.le
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · omega
  · refine le_antisymm hle (le_natDegree_of_ne_zero ?_)
    simp only [ComputableIrreducibleCondition.F, coeff_add, coeff_sub, coeff_X_pow_self, coeff_C, finsetSum_coeff,
      coeff_C_mul_X_pow]
    rw [Finset.sum_eq_zero fun p _ => by simp [p.1.2.is_lt.ne']]
    simp [hk.ne']

private lemma evalIffEqPolynomial (κ x T Z : ℂ) {a b e : ℕ} (h : e + (a * k + b * (k + 1)) = k * (k + 1)) :
    κ ^ e * x * (κ ^ k * T) ^ a * (κ ^ (k + 1) * Z) ^ b = (κ ^ (k + 1)) ^ k * (x * T ^ a * Z ^ b) := by
  rw [← pow_mul, mul_comm (k + 1) k, ← h]
  ring

private lemma evalIdentity_216 (κ T Z : ℂ) (u : ComputableIrreducibleCondition k d) :
    eval (κ ^ (k + 1) * Z) ((ComputableIrreducibleCondition.evalIff κ u).F (κ ^ k * T)) = (κ ^ (k + 1)) ^ k * eval Z (u.F T) := by
  simp only [ComputableIrreducibleCondition.F, ComputableIrreducibleCondition.evalIff, eval_add, eval_sub, eval_pow, eval_X, eval_C,
    eval_finsetSum, eval_mul]
  rw [mul_add ((κ ^ (k + 1)) ^ k), Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun p _ => evalIffEqPolynomial _ _ _ _ (Nat.sub_add_cancel p.2.le)

private lemma evalIffEqScaleRoots {κ : ℂ} (hκ : κ ≠ 0) (u : ComputableIrreducibleCondition k d) (T : ℂ) :
    (ComputableIrreducibleCondition.evalIff κ u).F (κ ^ k * T) = (u.F T).scaleRoots (κ ^ (k + 1)) := by
  refine Polynomial.funext fun W => ?_
  obtain ⟨Z, rfl⟩ : ∃ Z, W = κ ^ (k + 1) * Z := ⟨W / κ ^ (k + 1), by field_simp⟩
  rw [evalIdentity_216, scaleRoots_eval_mul, natDegreeEqK]

private lemma scaleRootsIffSeparable {p : ℂ[X]} {s : ℂ} (hs : s ≠ 0) :
    (p.scaleRoots s).Separable ↔ p.Separable := by
  by_cases hp : p = 0
  · subst hp
    simp
  have hq : p.scaleRoots s ≠ 0 := scaleRoots_ne_zero hp s
  rw [← nodup_roots_iff_of_splits hq (IsAlgClosed.splits _),
    ← nodup_roots_iff_of_splits hp (IsAlgClosed.splits _), roots_scaleRoots _ (IsUnit.mk0 _ hs)]
  exact Multiset.nodup_map_iff_of_injective (mul_right_injective₀ hs)

private lemma scaleRootsIffIsRoot {p : ℂ[X]} {s : ℂ} (hs : s ≠ 0) (Y : ℂ) :
    (p.scaleRoots s).IsRoot (s * Y) ↔ p.IsRoot Y := by
  simp [IsRoot, scaleRoots_eval_mul, hs]

private def homeomorphMulLeft (k : ℕ) {κ : ℂ} (hκ : κ ≠ 0) : ℂ × ℂ ≃ₜ ℂ × ℂ :=
  (Homeomorph.mulLeft₀ (κ ^ k) (pow_ne_zero _ hκ)).prodCongr
    (Homeomorph.mulLeft₀ (κ ^ (k + 1)) (pow_ne_zero _ hκ))

private lemma powIdentity_299 {κ : ℂ} (hκ : κ ≠ 0) (z : ℂ × ℂ) :
    homeomorphMulLeft k hκ z = (κ ^ k * z.1, κ ^ (k + 1) * z.2) := rfl

private lemma evalIffIffUniv {κ : ℂ} (hκ : κ ≠ 0) (u : ComputableIrreducibleCondition k d) (O : Set ℂ) (z : ℂ × ℂ) :
    homeomorphMulLeft k hκ z ∈ (ComputableIrreducibleCondition.evalIff κ u).aevalEqAlgebraMap O ↔ z ∈ u.aevalEqAlgebraMap ((κ ^ k * ·) ⁻¹' O) := by
  obtain ⟨T, Y⟩ := z
  simp only [powIdentity_299, ComputableIrreducibleCondition.aevalEqAlgebraMap, Set.mem_ofPred_eq, mem_preimage]
  rw [evalIffEqScaleRoots hκ, scaleRootsIffSeparable (pow_ne_zero _ hκ), scaleRootsIffIsRoot (pow_ne_zero _ hκ)]

private lemma evalIffEqPow {κ : ℂ} (hκ : κ ≠ 0) (u : ComputableIrreducibleCondition k d) (O : Set ℂ) :
    (ComputableIrreducibleCondition.evalIff κ u).aevalEqAlgebraMap O = homeomorphMulLeft k hκ '' u.aevalEqAlgebraMap ((κ ^ k * ·) ⁻¹' O) := by
  ext w
  constructor
  · intro hw
    refine ⟨(homeomorphMulLeft k hκ).symm w, ?_, (homeomorphMulLeft k hκ).apply_symm_apply w⟩
    rw [← evalIffIffUniv hκ, Homeomorph.apply_symm_apply]
    exact hw
  · rintro ⟨z, hz, rfl⟩
    exact (evalIffIffUniv hκ u O z).2 hz

private lemma ballIdentity_2 {a : ℂ} (ha : a ≠ 0) (β : ℂ) (r : ℝ) :
    (a * ·) ⁻¹' (ball (a * β) r \ {a * β}) = ball β (r / ‖a‖) \ {β} := by
  ext T
  have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
  simp only [mem_preimage, Set.mem_sdiff, mem_ball, dist_eq_norm, mem_singleton_iff, ← mul_sub, norm_mul,
    mul_right_inj' ha, lt_div_iff₀ ha', mul_comm ‖a‖]

private lemma cardIdentity_97 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) : Nat.card (ConnectedComponents X) = Nat.card (ConnectedComponents Y) := by
  refine Nat.card_congr ⟨h.continuous.connectedComponentsMap, h.symm.continuous.connectedComponentsMap,
    fun x => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk, h.symm_apply_apply]
  · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe y
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk, h.apply_symm_apply]

private lemma cardIdentity_109 (e : ℂ × ℂ ≃ₜ ℂ × ℂ) (A : Set (ℂ × ℂ)) :
    Nat.card (ConnectedComponents (e '' A)) = Nat.card (ConnectedComponents A) :=
  (cardIdentity_97 (e.image A)).symm

private lemma iffTendstoTendstoNhdsWithinIff {c : ℝ} (hc : 0 < c) (P : ℝ → Prop) :
    (∀ᶠ r in 𝓝[>] (0 : ℝ), P (r / c)) ↔ ∀ᶠ r in 𝓝[>] (0 : ℝ), P r := by
  have hdivImpl : Tendsto (· / c) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun r hr => div_pos hr hc⟩
    exact ((continuous_id.div_const c).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (· * c) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun r hr => mul_pos hr hc⟩
    exact ((continuous_id.mul_const c).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  constructor
  · intro h
    filter_upwards [hmul.eventually h] with r hr
    simpa [mul_div_cancel_right₀ r hc.ne'] using hr
  · intro h
    exact hdivImpl.eventually h

private lemma evalIffIff_3 {κ : ℂ} (hκ : κ ≠ 0) (u : ComputableIrreducibleCondition k d) (β : ℂ) (n : ℕ) :
    (ComputableIrreducibleCondition.evalIff κ u).CardConnectedComponentsCondition (κ ^ k * β) n ↔ u.CardConnectedComponentsCondition β n := by
  have ha : κ ^ k ≠ 0 := pow_ne_zero _ hκ
  have hcard : ∀ r : ℝ, Nat.card (ConnectedComponents ((ComputableIrreducibleCondition.evalIff κ u).aevalEqAlgebraMap (ball (κ ^ k * β) r \ {κ ^ k * β}))) =
      Nat.card (ConnectedComponents (u.aevalEqAlgebraMap (ball β (r / ‖κ ^ k‖) \ {β}))) := by
    intro r
    rw [evalIffEqPow hκ, ballIdentity_2 ha, cardIdentity_109]
  unfold ComputableIrreducibleCondition.CardConnectedComponentsCondition
  simp only [hcard]
  exact iffTendstoTendstoNhdsWithinIff (norm_pos_iff.mpr ha) fun r =>
    Nat.card (ConnectedComponents (u.aevalEqAlgebraMap (ball β r \ {β}))) = n

private lemma evalIffEqRootMultiplicity {κ : ℂ} (hκ : κ ≠ 0) (u : ComputableIrreducibleCondition k d) (β : ℂ) :
    (orderEqLeadingCoeff (ComputableIrreducibleCondition.evalIff κ u).2).rootMultiplicity (κ ^ k * β) = (orderEqLeadingCoeff u.2).rootMultiplicity β := by
  rw [evalIffEqScaleRoots_2, Polynomial.rootMultiplicity_scaleRoots]
  exact IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (pow_ne_zero k hκ)

private lemma evalIffIff {κ : ℂ} (hκ : κ ≠ 0) (u : ComputableIrreducibleCondition k d) (β : ℂ) :
    (ComputableIrreducibleCondition.evalIff κ u).InlLeadCondition (κ ^ k * β) ↔ u.InlLeadCondition β := by
  simp only [ComputableIrreducibleCondition.InlLeadCondition, evalIffIff_3 hκ, evalIffEqRootMultiplicity hκ]

private lemma evalIffIff_5 {κ : ℂ} (hκ : κ ≠ 0) (u : ComputableIrreducibleCondition k d) :
    (ComputableIrreducibleCondition.evalIff κ u).SubMatrixLowRelEqCases ↔ u.SubMatrixLowRelEqCases := by
  have ha : κ ^ k ≠ 0 := pow_ne_zero _ hκ
  constructor
  · intro h β
    exact (evalIffIff hκ u β).1 (h _)
  · intro h β
    have := (evalIffIff hκ u (β / κ ^ k)).2 (h _)
    rwa [mul_div_cancel₀ _ ha] at this

private lemma evalIffIffValuationCondition {κ : ℂ} (hκ : κ ≠ 0) (u : ComputableIrreducibleCondition k d) :
    (ComputableIrreducibleCondition.evalIff κ u).ValuationCondition ↔ u.ValuationCondition := by
  unfold ComputableIrreducibleCondition.ValuationCondition
  rw [evalIffIff_5 hκ, evalIffEqScaleRoots_2, scaleRootsIffSeparable (pow_ne_zero _ hκ)]

private lemma powIdentity_621 {κ : ℂ} (hκ : κ ≠ 0) (z : ℂ × ℂ) :
    (homeomorphMulLeft k hκ).symm z = ((κ ^ k)⁻¹ * z.1, (κ ^ (k + 1))⁻¹ * z.2) := rfl

private lemma ballIdentity_8 {a : ℂ} (ha : ‖a‖ = 1) (β : ℂ) (r : ℝ) :
    (a * ·) ⁻¹' ball (a * β) r = ball β r := by
  ext T
  simp only [mem_preimage, mem_ball, dist_eq_norm, ← mul_sub, norm_mul, ha, one_mul]

private lemma evalIffGt {κ : ℂ} (hκ : ‖κ‖ = 1) {v : ℂ → ComputableIrreducibleCondition k d} {β : ℂ}
    {b : ℂ × ℂ × ℂ → Fin k → ℂ} (hb : ComputableIrreducibleCondition.OrthonormalCondition v β b) :
    ComputableIrreducibleCondition.OrthonormalCondition (fun s => ComputableIrreducibleCondition.evalIff κ (v s)) (κ ^ k * β)
      (fun w => b (w.1, (homeomorphMulLeft k (norm_ne_zero_iff.mp (hκ ▸ one_ne_zero))).symm w.2)) := by
  have hValueNonneg_22 : κ ≠ 0 := norm_ne_zero_iff.mp (hκ ▸ one_ne_zero)
  have ha : κ ^ k ≠ 0 := pow_ne_zero _ hValueNonneg_22
  have hb' : κ ^ (k + 1) ≠ 0 := pow_ne_zero _ hValueNonneg_22
  have hna : ‖κ ^ k‖ = 1 := by rw [norm_pow, hκ, one_pow]
  obtain ⟨χ, hasCompactSupportInProof_8, hValueEqZero_20, logHeightLeFinrank⟩ := hb
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_pow_nat_eq ((κ ^ k) ^ d)⁻¹ two_pos
  have hValueNeZero_18 : ω ≠ 0 := by
    rintro rfl
    exact inv_ne_zero (pow_ne_zero d ha) (by simpa using hω.symm)
  have hβ : κ ^ k * β / κ ^ k = β := by field_simp
  refine ⟨fun w => ω * χ (w.1, w.2 / κ ^ k), ?_, ?_, ?_⟩
  · have hinImpl : ContinuousAt (fun w : ℂ × ℂ => (w.1, w.2 / κ ^ k)) (0, κ ^ k * β) := by fun_prop
    exact continuousAt_const.mul (hasCompactSupportInProof_8.comp_of_eq hinImpl (by simp only [hβ]))
  · simpa only [hβ] using mul_ne_zero hValueNeZero_18 hValueEqZero_20
  · filter_upwards [logHeightLeFinrank] with s ⟨han, ⟨M, hM⟩, hdetImpl⟩
    refine ⟨?_, ⟨M, ?_⟩, ?_⟩
    · intro z hz
      have hz' : (homeomorphMulLeft k hValueNonneg_22).symm z ∈ (v s).aevalEqAlgebraMap univ := by
        have := (evalIffIffUniv hValueNonneg_22 (v s) univ ((homeomorphMulLeft k hValueNonneg_22).symm z)).mp
          (by rwa [Homeomorph.apply_symm_apply])
        rwa [preimage_univ] at this
      have hinImpl : AnalyticAt ℂ (fun w : ℂ × ℂ × ℂ => (w.1, (homeomorphMulLeft k hValueNonneg_22).symm w.2)) (s, z) := by
        simp only [powIdentity_621]
        exact analyticAt_fst.prod ((analyticAt_const.mul (analyticAt_fst.comp analyticAt_snd)).prod
          (analyticAt_const.mul (analyticAt_snd.comp analyticAt_snd)))
      exact AnalyticAt.comp (g := b) (f := fun w : ℂ × ℂ × ℂ => (w.1, (homeomorphMulLeft k hValueNonneg_22).symm w.2))
        (han _ hz') hinImpl
    · intro z hz
      have hz' : (homeomorphMulLeft k hValueNonneg_22).symm z ∈ (v s).aevalEqAlgebraMap (ball β 1) := by
        have := (evalIffIffUniv hValueNonneg_22 (v s) (ball (κ ^ k * β) 1) ((homeomorphMulLeft k hValueNonneg_22).symm z)).mp
          (by rwa [Homeomorph.apply_symm_apply])
        rwa [ballIdentity_8 hna] at this
      exact hM _ hz'
    · intro T hT
      obtain ⟨T₀, rfl⟩ : ∃ T₀, T = κ ^ k * T₀ := ⟨T / κ ^ k, by field_simp⟩
      have hF := evalIffEqScaleRoots hValueNonneg_22 (v s) T₀
      have hsep : ((v s).F T₀).Separable := by
        rwa [hF, scaleRootsIffSeparable hb'] at hT
      have hsum : ∀ a a' : Fin k,
          ((((ComputableIrreducibleCondition.evalIff κ (v s)).F (κ ^ k * T₀)).roots.map fun Y =>
            b (s, (homeomorphMulLeft k hValueNonneg_22).symm (κ ^ k * T₀, Y)) a *
              b (s, (homeomorphMulLeft k hValueNonneg_22).symm (κ ^ k * T₀, Y)) a').sum) =
          ((((v s).F T₀).roots.map fun Y => b (s, T₀, Y) a * b (s, T₀, Y) a').sum) := by
        intro a a'
        rw [hF, roots_scaleRoots _ (isUnit_iff_ne_zero.mpr hb'), Multiset.map_map]
        congr 2
        ext Y
        simp only [Function.comp_apply, powIdentity_621, inv_mul_cancel_left₀ ha,
          inv_mul_cancel_left₀ hb']
      have hmat : (Matrix.of fun a a' : Fin k =>
          ((((ComputableIrreducibleCondition.evalIff κ (v s)).F (κ ^ k * T₀)).roots.map fun Y =>
            b (s, (homeomorphMulLeft k hValueNonneg_22).symm (κ ^ k * T₀, Y)) a *
              b (s, (homeomorphMulLeft k hValueNonneg_22).symm (κ ^ k * T₀, Y)) a').sum)) =
          Matrix.of fun a a' : Fin k => ((((v s).F T₀).roots.map fun Y => b (s, T₀, Y) a * b (s, T₀, Y) a').sum) := by
        ext a a'
        exact hsum a a'
      show (Matrix.of fun a a' : Fin k =>
          ((((ComputableIrreducibleCondition.evalIff κ (v s)).F (κ ^ k * T₀)).roots.map fun Y =>
            b (s, (homeomorphMulLeft k hValueNonneg_22).symm (κ ^ k * T₀, Y)) a *
              b (s, (homeomorphMulLeft k hValueNonneg_22).symm (κ ^ k * T₀, Y)) a').sum)).det =
        (orderEqLeadingCoeff (ComputableIrreducibleCondition.evalIff κ (v s)).2).eval (κ ^ k * T₀) * (ω * χ (s, κ ^ k * T₀ / κ ^ k)) ^ 2
      rw [hmat, hdetImpl T₀ hsep, evalIffEqScaleRoots_2, scaleRoots_eval_mul, natDegreeEqD,
        mul_div_cancel_left₀ _ ha, mul_pow, hω]
      field_simp

private lemma normNeZeroIffOneNeZero_2 {κ : ℂ} (hκ : ‖κ‖ = 1) {v : ℂ → ComputableIrreducibleCondition k d}
    (h : ComputableIrreducibleCondition.TopologicalSpaceCondition fun s => ComputableIrreducibleCondition.evalIff κ (v s)) : ComputableIrreducibleCondition.TopologicalSpaceCondition v := by
  have hValueNonneg_22 : κ ≠ 0 := norm_ne_zero_iff.mp (hκ ▸ one_ne_zero)
  have ha : κ ^ k ≠ 0 := pow_ne_zero _ hValueNonneg_22
  have hna : ‖κ ^ k‖ = 1 := by rw [norm_pow, hκ, one_pow]
  obtain ⟨β, n, hnorm, hbrImpl, hmult, hsep⟩ := h
  obtain ⟨β₀, rfl⟩ : ∃ β₀, β = κ ^ k * β₀ := ⟨β / κ ^ k, by field_simp⟩
  refine ⟨β₀, n, fun β' hβ' => ?_, (evalIffIff_3 hValueNonneg_22 _ _ _).mp hbrImpl, ?_, fun b hb => ?_⟩
  · exact (evalIffIff hValueNonneg_22 _ _).mp (hnorm _ fun h => hβ' (mul_left_cancel₀ ha h))
  · rwa [evalIffEqRootMultiplicity hValueNonneg_22] at hmult
  · obtain ⟨c, hc, hr⟩ := hsep _ (evalIffGt hκ hb)
    refine ⟨c, hc, ?_⟩
    filter_upwards [hr] with r hr z hz z' hz' hzzImpl hnot
    set e := homeomorphMulLeft k hValueNonneg_22 with he
    have hS : (ComputableIrreducibleCondition.evalIff κ (v 0)).aevalEqAlgebraMap (ball (κ ^ k * β₀) r \ {κ ^ k * β₀}) =
        e '' (v 0).aevalEqAlgebraMap (ball β₀ r \ {β₀}) := by
      rw [evalIffEqPow hValueNonneg_22, ballIdentity_2 ha, hna, div_one]
    have hmem : ∀ w ∈ (v 0).aevalEqAlgebraMap (ball β₀ r \ {β₀}),
        e w ∈ (ComputableIrreducibleCondition.evalIff κ (v 0)).aevalEqAlgebraMap (ball (κ ^ k * β₀) r \ {κ ^ k * β₀}) :=
      fun w hw => hS ▸ mem_image_of_mem e hw
    have hout : e z' ∉ connectedComponentIn ((ComputableIrreducibleCondition.evalIff κ (v 0)).aevalEqAlgebraMap
        (ball (κ ^ k * β₀) r \ {κ ^ k * β₀})) (e z) := by
      rw [hS, ← Homeomorph.image_connectedComponentIn e hz]
      rintro ⟨w, hw, hwe⟩
      exact hnot (e.injective hwe ▸ hw)
    have key := hr (e z) (hmem z hz) (e z') (hmem z' hz')
      (by simp only [he, powIdentity_299, hzzImpl]) hout
    simpa only [Homeomorph.symm_apply_apply] using key

private lemma analyticOnNhdGtEvalIff :
    AnalyticOnNhd ℂ (fun w : ℂ × ComputableIrreducibleCondition k d => ComputableIrreducibleCondition.evalIff w.1 w.2) univ := by
  intro w _
  simp only [ComputableIrreducibleCondition.evalIff]
  refine AnalyticAt.prod ?_ ?_
  · rw [analyticAt_pi_iff]
    intro p
    exact (analyticAt_fst.pow _).mul (((ContinuousLinearMap.proj p).comp
      ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt w)
  · rw [analyticAt_pi_iff]
    intro i
    exact (analyticAt_fst.pow _).mul (((ContinuousLinearMap.proj i).comp
      ((ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt w)

private lemma evalIffEqX (u : ComputableIrreducibleCondition k d) : ComputableIrreducibleCondition.evalIff 1 u = u := by
  exact Prod.ext (funext fun p => by simp [ComputableIrreducibleCondition.evalIff]) (funext fun i => by simp [ComputableIrreducibleCondition.evalIff])

private lemma evalIffIdentity_2 (κ κ' : ℂ) (u : ComputableIrreducibleCondition k d) :
    ComputableIrreducibleCondition.evalIff (κ' * κ) u = ComputableIrreducibleCondition.evalIff κ' (ComputableIrreducibleCondition.evalIff κ u) := by
  exact Prod.ext (funext fun p => by simp only [ComputableIrreducibleCondition.evalIff]; ring)
    (funext fun i => by simp only [ComputableIrreducibleCondition.evalIff]; ring)

private lemma scaleRootsIdentity {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (r : ℂ) :
    (∏ i ∈ s, f i).scaleRoots r = ∏ i ∈ s, (f i).scaleRoots r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [one_scaleRoots]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_scaleRoots_of_noZeroDivisors, ih]

private lemma evalIffEqProd (κ : ℂ) (u : ComputableIrreducibleCondition k d) (y : Fin d → ℂ)
    (hy : orderEqLeadingCoeff u.2 = ∏ i, (X - C (y i))) : orderEqLeadingCoeff (ComputableIrreducibleCondition.evalIff κ u).2 = ∏ i, (X - C (κ ^ k * y i)) := by
  rw [evalIffEqScaleRoots_2, hy, scaleRootsIdentity]
  exact Finset.prod_congr rfl fun i _ => by rw [X_sub_C_scaleRoots, mul_comm]

theorem charZeroRingHom : ArithmeticGenusCondition_5 := fun _ k d =>
  ⟨analyticOnNhdGtEvalIff, fun u κ => ⟨evalIffEqX u, fun κ' => evalIffIdentity_2 κ κ' u,
    fun y hy => evalIffEqProd κ u y hy,
    fun hκ => ⟨fun T => by rw [evalIffEqScaleRoots hκ, scaleRootsIffSeparable (pow_ne_zero _ hκ)],
      evalIffIff_5 hκ u, evalIffIffValuationCondition hκ u⟩,
    fun hκ _ h => normNeZeroIffOneNeZero_2 hκ h⟩⟩

end Arithmetic.MilnorWood.RootMonodromy
