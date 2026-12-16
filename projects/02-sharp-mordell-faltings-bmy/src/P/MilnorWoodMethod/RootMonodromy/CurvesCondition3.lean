import P.MilnorWoodMethod.RootMonodromy.Curves

noncomputable section

open Set Filter Topology Metric Polynomial

namespace Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition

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

private lemma analyticOnNhdGtEvalIff_2 (hS : RootMonodromy.ScaleAlgebraMapCondition) (k d n : ℕ) :
    AnalyticOnNhd ℂ (fun w : ℂ × TopologicalSpaceCarrier k d n => w.2.evalIff w.1) univ := by
  intro w _
  simp only [TopologicalSpaceCarrier.evalIff]
  refine AnalyticAt.prod ?_ ?_
  · exact AnalyticAt.comp (g := fun p : ℂ × ComputableIrreducibleCondition k d => ComputableIrreducibleCondition.evalIff p.1 p.2)
      (f := fun w : ℂ × TopologicalSpaceCarrier k d n => (w.1, w.2.1)) ((hS k d).1 _ (mem_univ _))
      (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))
  · rw [analyticAt_pi_iff]
    intro i
    have hi : AnalyticAt ℂ (fun w : ℂ × TopologicalSpaceCarrier k d n => w.2.2 i) w :=
      analyticAt_pi_iff.mp (analyticAt_snd.comp analyticAt_snd) i
    exact ((analyticAt_fst.pow _).mul (analyticAt_fst.comp hi)).prod ((analyticAt_fst.pow _).mul (analyticAt_snd.comp hi))

theorem curvesCondition_27 : CurvesCondition_10 := fun C k d n => by
  have hS := C.nestedInProof_4
  refine ⟨analyticOnNhdGtEvalIff_2 hS k d n, fun u κ => ⟨?_, fun κ' => ?_, fun hκ => ?_, fun hκ v hvImpl => ?_⟩⟩
  · exact Prod.ext ((hS k d).2 u.1 1).1 (funext fun i => by simp [TopologicalSpaceCarrier.evalIff])
  · exact Prod.ext (((hS k d).2 u.1 κ).2.1 κ')
      (funext fun i => Prod.ext (by simp only [TopologicalSpaceCarrier.evalIff]; ring) (by simp only [TopologicalSpaceCarrier.evalIff]; ring))
  · have hframesInProof := ((hS k d).2 u.1 κ).2.2.2.1 hκ
    refine ⟨and_congr hframesInProof.2.1 ((homeomorphMulLeft k hκ).injective.of_comp_iff u.2),
      and_congr hframesInProof.2.2 (and_congr (forall_congr' fun i => ?_)
        ((mul_right_injective₀ (pow_ne_zero k hκ)).of_comp_iff fun i => (u.2 i).1)),
      imp_congr hframesInProof.2.1 (forall_congr' fun i => hframesInProof.1 (u.2 i).1)⟩
    have h := evalIffIffUniv hκ u.1 univ (u.2 i)
    rwa [preimage_univ] at h
  · have hValueNonneg_22 : κ ≠ 0 := norm_ne_zero_iff.mp (hκ ▸ one_ne_zero)
    exact ⟨((hS k d).2 u.1 κ).2.2.2.2 hκ (fun s => (v s).1) hvImpl.1,
      fun i h => hvImpl.2 i ((evalIffIff hValueNonneg_22 _ _).2 h)⟩

end Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition
