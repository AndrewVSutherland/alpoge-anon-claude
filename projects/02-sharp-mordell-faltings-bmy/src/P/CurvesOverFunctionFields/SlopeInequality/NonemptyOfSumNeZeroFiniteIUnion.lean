import P.CurvesOverFunctionFields.SlopeInequality.Inter
import P.CurvesOverFunctionFields.SlopeInequality.AddMonoidHomMk

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal Classical

theorem nonemptyOfSumNeZeroFiniteIUnion : ArithmeticValuationCondition_17 := by
  intro cl hK hN hI hF k F _ _ _ _ X hg E E' i s hs hs0
  obtain ⟨hloc, evalEqPow⟩ := hK k F X
  obtain ⟨r, u, q, hu, hq, algebraMapRatFunc_6, hCoeffEqPolynomial, rfl⟩ := hN k F F _ _ s hs.1
  have := cl.ratFunc_8 k F
  obtain ⟨l₀, -⟩ := Finset.nonempty_of_sum_ne_zero hs0
  obtain ⟨Q, hQ⟩ := (Set.finite_iUnion fun l => cl.ratFunc_4 k F _ (hq.ne_zero l)).exists_notMem
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_not] at hQ
  have hg0 : ∑ l, Q.val (q l) • u l ≠ 0 := fun h =>
    (Q.valuationIdentityIff_2 cl (hq.ne_zero l₀) (Or.inr (hQ l₀).ge)).2 (hQ l₀) (Fintype.linearIndependent_iff.1 hu _ h l₀)
  obtain ⟨P, hP⟩ := (((Set.finite_iUnion fun l => cl.ratFunc_4 k F _ (hu.ne_zero l)).union
    (cl.ratFunc_4 k F _ hg0)).insert Q).exists_notMem
  simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists, not_not] at hP
  obtain ⟨σ, hσ, T, hT, hfix⟩ := hI k F X hg P Q hP.1
  have submoduleGt_4 : Algebra.TensorProduct.productMap (AlgHom.id k F) (σ : F →ₐ[k] F) (∑ l, u l ⊗ₜ[k] q l) =
      ∑ l, u l * σ (q l) := by simp
  have h0 : ∑ l, u l * σ (q l) ≠ 0 := fun h => by
    have : P.oneLeFinrank 1 (∑ l, u l * σ (q l) - ∑ l, Q.val (q l) • u l) := by
      rw [← Finset.sum_sub_distrib]
      refine P.sumMembership cl.addValuationWithTop _ _ _ fun l _ => ?_
      have h1 : P.oneLeFinrank 1 (σ (q l - algebraMap k F (Q.val (q l)))) :=
        (Q.algebraMapInProof_11 cl (Or.inr (hQ l).ge)).imp (fun h => by rw [h, map_zero]) fun h => by rwa [hσ]
      have h2 := P.algebraMapInProof_3 cl.unfoldVAdd (Or.inr (hP.2.1 l).ge) h1
      rwa [zero_add, map_sub, σ.commutes, mul_sub, mul_comm _ (algebraMap k F _), ← Algebra.smul_def] at h2
    rw [h, zero_sub, P.valuationIdentityIff (neg_ne_zero.2 hg0), P.valuationIdentityIdentity_6 cl.unfoldVAdd, hP.2.2] at this
    omega
  let φ : CommAlgebraMapNeTopData k F F := ⟨σ.toRingEquiv, .refl k, σ.commutes⟩
  let τ := Equiv.ofBijective _ (PlaceImpl.bijectivePlace φ)
  have tr : ∀ R f, (τ R).valuationIdentity (σ f) = R.valuationIdentity f := fun R f => (cl.ratFunc_12 k F F φ R f).1
  have mem : ∑ l, u l * σ (q l) ∈ pImpl k (E + E'.equivMapDomain τ) := sum_mem fun l _ =>
    (evalEqPow E).2.1 _ _ (algebraMapRatFunc_6 l) _ ((cl.placeCondition k F _ _).2 fun R => by
      obtain ⟨R, rfl⟩ := τ.surjective R
      rw [Finsupp.equivMapDomain_apply, τ.symm_apply_apply]
      exact Or.inr (tr R _ ▸ (R.valuationIdentityIff (hq.ne_zero l)).1 ((cl.placeCondition k F _ _).1 (hCoeffEqPolynomial l) R)))
  have bound := (evalEqPow _).2.2.2.2.2.1 _ mem h0 T
  have deg : EqnLocallyOpensToBaseData.asIdealEqP (E'.equivMapDomain τ) = E'.asIdealEqP := Finsupp.sum_equivMapDomain _ _ _
  rw [mLeAdd, deg] at bound
  refine le_trans ?_ ((Finset.card_nsmul_le_sum T _ (i : ℤ) fun R hR => ?_).trans bound)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (by positivity)
  · have e : τ R = R := pEqQ_2 (by
      ext f
      obtain ⟨f, rfl⟩ := σ.surjective f
      rw [cl.placeCondition_2, cl.placeCondition_2, PlaceImpl.oneLeFinrank, PlaceImpl.oneLeFinrank, tr, hfix R hR])
    have := hF k F X σ R (-E R) (-E' R) i (hfix R hR) _ ⟨boxInclusion
      (fun f hf => (hloc _ _ _).2 ((cl.placeCondition k F _ _).1 hf R))
      (fun f hf => (hloc _ _ _).2 ((cl.placeCondition k F _ _).1 hf R)) hs.1, hs.2⟩
    rw [submoduleGt_4, R.valuationIdentityIff h0] at this
    rw [Finsupp.add_apply, Finsupp.equivMapDomain_apply, τ.symm_apply_eq.2 e.symm]
    omega

end Arithmetic.FunctionFieldCurves.SlopeInequality
