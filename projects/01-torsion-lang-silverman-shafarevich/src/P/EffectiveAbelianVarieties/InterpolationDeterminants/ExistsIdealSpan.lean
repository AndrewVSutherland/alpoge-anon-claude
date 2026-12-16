import P.EffectiveAbelianVarieties.InterpolationDeterminants.AckAddSubgroup
import P.EffectiveAbelianVarieties.InterpolationDeterminants.DiagonalApplyNeSingleDotProduct
set_option autoImplicit false

noncomputable section
open Matrix
open Fintype (card)

theorem CanonicalHeights.P.existsIdealSpan (canonicalHeights_6 : CanonicalHeights.FactorialAckCondition) (hk : CanonicalHeights.YPairCondition) (ql : CanonicalHeights.IsOfFinAddOrderSubmoduleCondition) (lin : CanonicalHeights.CardCondition_2) (mod : CanonicalHeights.CharZeroCardCondition) (canonicalHeights_12 : CanonicalHeights.SubringMonomialFinrankCondition) (canonicalHeights_14 : CanonicalHeights.SubmoduleCardCondition_9) (proveClosedDistanceConstraints : CanonicalHeights.ValuationSubringCondition_2) :
    CanonicalHeights.SubringAddSubgroupCondition := by
  intro ι T D _ _ _ k R β x ξ τ m S t U smImpl den
  classical
  obtain ⟨L, G, eq, starIdentitySubEqAddNeg, -⟩ := mod ι T D k R β x ξ τ m
  have inlEqX := (canonicalHeights_12 ι T D k R β x ξ τ m L G eq).1.2
  have ne : Nonempty ι := Fintype.card_pos_iff.1 (lt_of_lt_of_le two_pos m.le.2.2)
  have pMemIdeal : ∀ a ∈ AddSubgroup.closure S, subringMvPolynomial_3 k (x a) := fun a h => by
    have c := (proveClosedDistanceConstraints ι T x L eq.expIdentity).2 k eq.subalgebraInProof_26
    induction h using AddSubgroup.closure_induction with
    | mem a h => exact (smImpl.2.2.1 a h).1
    | zero => exact starIdentitySubEqAddNeg
    | add a b _ _ ha hb => exact (c a b ha hb).1
    | neg a _ ha => exact zero_sub a ▸ (c 0 a starIdentitySubEqAddNeg ha).2
  obtain ⟨N, hN⟩ : ∃ N, N = (2 * card ι + 1) ^ card ι := ⟨_, rfl⟩
  have wd : ∀ a ∈ submoduleInProof_6 S N, a ∈ AddSubgroup.closure S := by
    rintro _ ⟨l, -, h, rfl⟩
    exact list_sum_mem fun b c => (h b c).elim (fun d => AddSubgroup.subset_closure d) fun d =>
      neg_mem_iff.1 (AddSubgroup.subset_closure d)
  obtain ⟨γ, w, b, g₀, u₀, hw, bindEqAdd⟩ := MulApplyIsUnitNonsingInvDetTheory.fieldIdentity (fun a : submoduleInProof_6 S N => x a) fun l analyticAtInProof => by
    obtain ⟨a, ha⟩ := MulApplyIsUnitNonsingInvDetTheory.gen x (AevalNormCondition x) (fun _ => Iff.rfl) m.mNePolynomial.vanishingIdealEqIdeal m.mNePolynomial.lin (l ∘ (Fintype.equivFin ι).symm) fun _ => analyticAtInProof _
    by_contra! n
    have e : ∀ (p : subringInProof_4 (card ι) ι) (z : ι → Q), (fun q : (Fin (card ι) → ι) × (Fin 0 → ι) => p q.1) ⬝ᵥ evalEqSum (optionEquivLeftEqZero _ z) (optionEquivLeftEqZero 0 z) = p ⬝ᵥ optionEquivLeftEqZero _ z :=
      fun p z => by simp [dotProduct, Fintype.sum_prod_type, evalEqSum, optionEquivLeftEqZero]
    refine ha ((MulApplyIsUnitNonsingInvDetTheory.prodIdentity_2 _ _).symm.trans (den a _ _ fun a' h' => (e _ _).symm.trans
      (canonicalHeights_14 ι ι T x x L L (card ι) 0 _ S eq.expIdentity eq.expIdentity (fun a'' h'' => ?_) a' h')))
    rw [mul_zero, zero_add, one_pow, mul_one, ← hN] at h''
    obtain ⟨j, hj⟩ := n ⟨a'', h''⟩
    exact (e _ _).trans ((MulApplyIsUnitNonsingInvDetTheory.prodIdentity_2 _ _).trans (Finset.prod_eq_zero (Finset.mem_univ (Fintype.equivFin ι j))
      (by rw [Function.comp_apply, Equiv.symm_apply_apply]; exact hj)))
  obtain ⟨F, f1, f2, f3Impl⟩ := lin γ (ι × ι) k (fun q => evalEqSum (w q) (x (b q))) fun s q => by
    obtain ⟨y, y1Impl, c, c0, e⟩ := pMemIdeal _ (wd _ (b q).2)
    refine ⟨q, s c / c, div_ne_zero ((map_ne_zero s).2 c0) c0, funext fun p => ?_⟩
    have a1 : s (y p.2) = y p.2 := s.commutes ⟨_, y1Impl p.2⟩
    have a2 : s (w q p.1) = w q p.1 := by rcases hw q p.1 with a | a | a <;> simp [a]
    simp only [Function.comp_apply, evalEqSum, e, Pi.smul_apply, smul_eq_mul, map_mul, a1, a2]
    field_simp
  have dt : ∀ (P : ι × ι → Q) q, P ⬝ᵥ evalEqSum (w q) (x (b q)) = w q ⬝ᵥ (of fun i j => P (i, j)) *ᵥ x (b q) := fun P q => MulApplyIsUnitNonsingInvDetTheory.inlIdentity_2 P _ _
  obtain ⟨r, hr⟩ : ∃ r, F r ≠ 0 := by
    by_contra! n
    have a := (f2 fun p => g₀ p.1 p.2).1 fun q => (dt _ q).trans ((bindEqAdd g₀).2 ⟨1, (one_smul _ _).symm⟩ q)
    rw [Submodule.span_eq_bot.2 (Set.forall_mem_range.2 n), Submodule.mem_bot] at a
    exact u₀.ne_zero (Matrix.ext fun i j => congrFun a (i, j))
  obtain ⟨g, hg⟩ : ∃ g : Matrix ι ι Q, g = of fun i j => F r (i, j) := ⟨_, rfl⟩
  have s0 : ∀ q, w q ⬝ᵥ g *ᵥ x (b q) = 0 := fun q => by
    rw [hg, ← dt]
    exact (f2 _).2 (Submodule.subset_span ⟨r, rfl⟩) q
  obtain ⟨c, hc⟩ := (bindEqAdd g).1 s0
  have c0 : c ≠ 0 := by
    rintro rfl
    exact hr (funext fun p => congrFun (congrFun (hg.symm.trans (hc.trans (zero_smul _ _))) p.1) p.2)
  have u : IsUnit g.det := by
    rw [hc, det_smul]
    exact (pow_ne_zero _ c0).isUnit.mul ((isUnit_iff_isUnit_det _).1 u₀)
  obtain ⟨E, hE⟩ : ∃ E : (ι → Q) ≃ₗ[Q] ι → Q, ∀ y, E y = g *ᵥ y := ⟨g.toLinearEquiv' (invertibleOfIsUnitDet g u), fun _ => rfl⟩
  refine ⟨E, fun y => ?_, ⟨ht (fun p : ι × ι => g⁻¹ p.1 p.2) + Real.log (card ι), fun y => ?_⟩, fun k₁ h₁ a ha => ?_⟩
  · have a1 := (hk ι ι y y).2.2.2.2.2.2.2 g
    have a2 : ht (fun p : ι × ι => g p.1 p.2) ≤ ht (ackMembership (F r)) := (hk _ _ _ _).2.2.2.2.2.1 fun p =>
      .inr ⟨some p, 1, IsOfFinOrder.one, by rw [hg, one_mul]; rfl⟩
    have a3 := f3Impl (N ^ 2 * t + U) (add_nonneg (mul_nonneg (sq_nonneg _) smImpl.1) (zero_le_one.trans smImpl.2.1)) (fun q => le_trans
      ((hk _ _ (x (b q)) _).2.2.2.2.2.1 fun p => ?_) ((smImpl.2.2.2 _).trans (add_le_add_left
        ((ql T _ inlEqX).2.2 S N t smImpl.1 (fun a h => (smImpl.2.2.1 a h).2) _ (b q).2) _))) r
    · have a4Impl := MulApplyIsUnitNonsingInvDetTheory.ackBound (n := card ι) (by have := m.le.1; omega) (canonicalHeights_6.2.2.1 0 R (R + 65536) (canonicalHeights_6.2.1 0 R)) smImpl.1 smImpl.2.1
      rw [← hN, zero_add] at a4Impl
      rw [Fintype.card_prod] at a3
      rw [hE]
      generalize mapDomainEqDegree 1 R = W at a4Impl ⊢
      linarith
    · rcases hw q p.1 with a | a | a
      · exact .inl (by rw [evalEqSum, a, zero_mul])
      · exact .inr ⟨p.2, 1, IsOfFinOrder.one, by rw [evalEqSum, a]⟩
      · exact .inr ⟨p.2, -1, isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, neg_one_sq⟩, by rw [evalEqSum, a]⟩
  · have a1 := (hk ι ι (g *ᵥ y) y).2.2.2.2.2.2.2 g⁻¹
    rw [mulVec_mulVec, nonsing_inv_mul g u, one_mulVec] at a1
    rw [hE]
    linarith
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 ((map_ne_zero_iff E E.injective).2 (eq.expIdentity.ne a))
    rw [hE] at hj ⊢
    refine ⟨fun i => (g *ᵥ x a) i / (g *ᵥ x a) j, fun i => h₁ _ ?_ ?_, _, hj, funext fun i => (mul_div_cancel₀ _ hj).symm⟩
    · obtain ⟨y, y1Impl, d, d0, e⟩ := pMemIdeal a ha
      have a1 : ∀ i, (g *ᵥ y) i ∈ k := fun i => sum_mem fun l _ => mul_mem (by rw [hg]; exact f1 r (i, l)) (y1Impl l)
      show (g *ᵥ x a) i / (g *ᵥ x a) j ∈ k
      rw [e, mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ d0]
      exact div_mem (a1 i) (a1 j)
    · rintro s ⟨M, hM⟩
      refine MulApplyIsUnitNonsingInvDetTheory.overSpec s hw s0 (fun g' h' => ?_) (fun q => hM _ (wd _ (b q).2)) (hM a ha) i j
      obtain ⟨c', e⟩ := (bindEqAdd g').1 h'
      exact ⟨c' / c, by rw [e, hc, smul_smul, div_mul_cancel₀ _ c0]⟩
