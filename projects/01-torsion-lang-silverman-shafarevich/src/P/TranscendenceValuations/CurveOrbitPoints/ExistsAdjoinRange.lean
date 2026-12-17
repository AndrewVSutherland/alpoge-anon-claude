import P.TranscendenceValuations.CurveOrbitPoints.PermVecMulVecMul
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace ProjectiveDynamics.FramePlaceDimDimData
open MvPolynomial hiding funext
open IntermediateField Matrix ValuationHeightToolkit
noncomputable section

variable {k τ Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {v : τ → Ω}
theorem xMemSpan {T : Type} (m : T → Ω) (m0 : ∀ t, m t ≠ 0) (h : ∃ g : T →₀ k, g ≠ 0 ∧ ∑ t ∈ g.support, g t • m t = 0) :
    ∃ a b, a ≠ b ∧ ∀ (ξ : Ω →+ Ω) (w : T → k), (∀ (c : k) t, ξ (c • m t) = (c * w t) • m t) → w a = w b := by
  classical
  obtain ⟨g, ⟨g0Impl, g1⟩, g2⟩ := (InvImage.wf (fun g : T →₀ k => g.support) wellFounded_lt).has_min
    {g | g ≠ 0 ∧ ∑ t ∈ g.support, g t • m t = 0} h
  obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.2 g0Impl
  obtain ⟨b, hb, differentiableOnIdentity⟩ : ∃ b ∈ g.support, b ≠ a := by
    by_contra! c
    rw [Finset.sum_eq_single_of_mem a ha fun b x y => (y (c b x)).elim] at g1
    exact smul_ne_zero (Finsupp.mem_support_iff.1 ha) (m0 a) g1
  refine ⟨b, a, differentiableOnIdentity, fun ξ w hw => by_contra fun n => ?_⟩
  let g' : T →₀ k := Finsupp.onFinset g.support (fun t => g t * w t - w a * g t) fun t z =>
    Finsupp.mem_support_iff.2 fun e => z (by simp [e])
  refine g2 g' ⟨fun z => mul_ne_zero (Finsupp.mem_support_iff.1 hb) (sub_ne_zero.2 n) ?_, ?_⟩
    ((Finset.ssubset_iff_of_subset Finsupp.support_onFinset_subset).2 ⟨a, ha, by simp [g', mul_comm]⟩)
  · have : g b * w b - w a * g b = 0 := DFunLike.congr_fun z b
    linear_combination this
  · rw [Finset.sum_subset Finsupp.support_onFinset_subset fun t _ z => by rw [Finsupp.notMem_support_iff.1 z, zero_smul]]
    simp only [g', Finsupp.onFinset_apply, sub_smul, Finset.sum_sub_distrib, ← hw, mul_smul (w a), ← Finset.smul_sum,
      ← map_sum, g1, map_zero, smul_zero, sub_zero]
theorem existsAdjoinRange_2 [IsAlgClosed k] [CharZero k] (ht : algebraicIndependentEqZero k (Set.range v) ≤ 2) (s : Fin 3 → τ) (s0 : ∀ i, v (s i) ≠ 0)
    (hs : ∀ (n : Fin 3 → ℤ) (c : k), ∏ i, v (s i) ^ n i = algebraMap k Ω c → n = 0) (ξ : KillKillData Ω)
    (x1 : ∀ c, ξ (algebraMap k Ω c) = 0) (x2Impl : ∀ i, ∃ c : k, ξ (v i) = c • v i) (i₀ : τ) (powBoundInProof_2 : ξ (v i₀) ≠ 0) :
    ∃ u ∈ adjoin k (Set.range v), Transcendental k u ∧ ∀ (ψ : Ω ≃+* Ω) (matrixInProof_953 : k ≃+* k),
      (∀ c, ψ (algebraMap k Ω c) = algebraMap k Ω (matrixInProof_953 c)) → DifferentiableOnIccCondition k v ψ → IsAlgebraic k⟮u⟯ (ψ u) := by
  haveI := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have three : ∀ {T : Type} [Fintype T] (y : T → Ω), Fintype.card T = 3 → (∀ t, y t ∈ adjoin k (Set.range v)) →
      ¬ AlgebraicIndependent k y := fun y a b z => by
    have := (cardinalLeTrdeg _ y z fun t => isAlgebraic_algebraMap (⟨_, b t⟩ : adjoin k (Set.range v))).trans ht
    rw [Cardinal.mk_fintype, a] at this
    norm_cast at this
  have mem : ∀ i, v i ∈ adjoin k (Set.range v) := fun i => subset_adjoin _ _ ⟨i, rfl⟩
  have m0 : ∀ α : Fin 3 →₀ ℕ, ∏ i, v (s i) ^ α i ≠ 0 := fun α => Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (s0 i)
  obtain ⟨α, β, ne, hw⟩ := xMemSpan (k := k) _ m0 (by
    obtain ⟨P, p1, p2⟩ : ∃ P : MvPolynomial (Fin 3) k, aeval (fun i => v (s i)) P = 0 ∧ P ≠ 0 := by
      by_contra! z
      exact three _ (by simp) (fun i => mem (s i)) (algebraicIndependent_iff.2 z)
    refine ⟨P.coeff, fun z => p2 (MvPolynomial.ext _ _ (DFunLike.congr_fun z)), ?_⟩
    rw [aeval_def, eval₂_eq'] at p1
    simp only [Algebra.smul_def]
    exact p1)
  obtain ⟨u, hu⟩ : ∃ u, u = (∏ i, v (s i) ^ α i) / ∏ i, v (s i) ^ β i := ⟨_, rfl⟩
  have isUnitDet_3 : ∀ ξ : KillKillData Ω, (∀ c, ξ (algebraMap k Ω c) = 0) → (∀ i, ∃ c : k, ξ (v i) = c • v i) → ξ u = 0 := fun ξ a b => by
    choose w e using fun γ : Fin 3 →₀ ℕ => prod_mem (S := (⟨⟨{z | ∃ c : k, ξ z = c • z}, fun ⟨c, p⟩ ⟨c', q⟩ => ⟨c' + c, by
      rw [ξ.leibniz, p, q, add_smul]; simp [mul_comm]⟩⟩, 0, by simp⟩ : Submonoid Ω)) (t := Finset.univ)
      fun i _ => pow_mem (b (s i)) (γ i)
    rw [hu, ξ.leibniz_div, e, e, hw ξ.toLinearMap.toAddMonoidHom w fun c t => by
      simp [Algebra.smul_def, a, e, mul_assoc]]
    simp [mul_comm]
  have mulNotMemNonunits : ∀ ψ : Ω →+* Ω, DifferentiableOnIccCondition k v ψ → ψ u ∈ adjoin k (Set.range v) := fun ψ a => by
    have : ∀ i, ψ (v i) ∈ adjoin k (Set.range v) := fun i => (a i).elim fun j ⟨c, e⟩ => e ▸ IntermediateField.smul_mem _ (mem j)
    simp only [hu, map_div₀, map_prod, map_pow]
    exact div_mem (prod_mem fun i _ => pow_mem (this _) _) (prod_mem fun i _ => pow_mem (this _) _)
  have u1 := mulNotMemNonunits (RingHom.id Ω) fun i => ⟨i, 1, (one_smul _ _).symm⟩
  have primrecGtUnpair : Transcendental k u := fun z => by
    obtain ⟨c, e⟩ := integralElemMemRangeOfAlgClosed (algebraMap k Ω) z.isIntegral
    have := hs (fun i => α i - β i) c (by
      simp only [e, hu, zpow_sub₀ (s0 _), zpow_natCast, Finset.prod_div_distrib])
    exact ne (Finsupp.ext fun i => Int.natCast_inj.1 (sub_eq_zero.1 (congrFun this i)))
  have wittVector : ∀ (ψ : Ω ≃+* Ω) (matrixInProof_953 : k ≃+* k), (∀ c, ψ (algebraMap k Ω c) = algebraMap k Ω (matrixInProof_953 c)) → DifferentiableOnIccCondition k v ψ →
      IsAlgebraic k⟮u⟯ (ψ u) := fun ψ matrixInProof_953 a b => by_contra fun n => by
    have z : ξ (ψ u) = 0 := (map_eq_zero ψ.symm).1 (isUnitDet_3 (cjImpl ψ ξ) (fun c => (map_eq_zero ψ.symm).2 (by rw [a, x1])) fun i => by
      obtain ⟨j, c, e⟩ := b i
      obtain ⟨c', e'⟩ := x2Impl j
      refine ⟨matrixInProof_953.symm c', ψ.symm_apply_eq.2 ?_⟩
      rw [Algebra.smul_def, map_mul, a, matrixInProof_953.apply_symm_apply, e]
      simp [Algebra.smul_def, x1, e', mul_left_comm])
    refine three _ (by simp) ?_ (opt (opt (y := fun _ : Unit => u) ((algebraicIndependent_singleton_iff ()).2 primrecGtUnpair)
      (by rwa [Set.range_const])) fun q => powBoundInProof_2 (aevalElim ξ x1 (by rintro _ ⟨_ | _, rfl⟩; exacts [z, isUnitDet_3 ξ x1 x2Impl]) q))
    rintro (_ | _ | _)
    exacts [mem i₀, mulNotMemNonunits ψ b, u1]
  exact ⟨u, u1, primrecGtUnpair, wittVector⟩

end
end ProjectiveDynamics.FramePlaceDimDimData
