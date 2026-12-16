import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech
import P.PointedCurveHeights.SmoothPlaneCurves.ValueEqZero
import P.PointedCurveHeights.SmoothPlaneCurves.Specialize
import P.PointedCurveHeights.SmoothPlaneCurves.EvalIdentity2

noncomputable section

open MvPolynomial

namespace Arithmetic.MilnorWood.PlaneCurves

open NsmulZeroSumXMulPderivTheory SumEqAddSumComplMemSpanInsertTheory SpaceContDiffAtFderivMemLpData

theorem gIdentityValue : SubmoduleConditionDetCondition := by
  intro δ Δ hδ hΔ R _ G x i I hG hx evalPderiv_4
  obtain ⟨a, b, hD, hb⟩ := valueEqEval_5 hδ hΔ i
  have hmapImpl : map (specialize G x) (finsuppAntidiagUniv_2 δ) = G := gIdentity_28 x hG
  have hvalImpl : valueImpl Δ G = (specialize G x) (valueImpl Δ (finsuppAntidiagUniv_2 δ)) := by rw [← valueEqAlgebraMap, hmapImpl]
  have hz0Impl : (specialize G x) (eval (denInProof i) (finsuppAntidiagUniv_2 δ)) = eval x G := by
    rw [evalIdentity_212 G hx, hmapImpl]
  have hz : ∀ j, (specialize G x) (eval (denInProof i) (pderiv j (finsuppAntidiagUniv_2 δ))) = evalLeUniv G x j := by
    intro j
    rw [evalIdentity_212 G hx, ← pderiv_map, hmapImpl]
    simp [evalLeUniv]
  have hh : ∀ m j, (specialize G x) (eval (denInProof i) (pderiv m (pderiv j (finsuppAntidiagUniv_2 δ)))) =
      eval x (pderiv m (pderiv j G)) := by
    intro m j
    rw [evalIdentity_212 G hx, ← pderiv_map, ← pderiv_map, hmapImpl]
  have hI : eval x G ∈ I → ∀ p ∈ idealMvPolynomial_22 i δ, (specialize G x) p ∈ I := by
    intro h0 p hp
    have hle : idealMvPolynomial_22 i δ ≤ I.comap (specialize G x) := by
      refine Ideal.span_le.2 ?_
      rintro _ (rfl | ⟨j, rfl⟩)
      · simpa [hz0Impl] using h0
      · simpa [hz j] using evalPderiv_4 j
    exact hle hp
  have hsq : eval x G * (specialize G x) a ∈ I ^ 2 → valueImpl Δ G ∈ I ^ 2 := by
    intro h0
    rw [hvalImpl, hD, map_add, map_mul, hz0Impl, map_sum]
    refine Ideal.add_mem _ h0 (Ideal.sum_mem _ fun j _ => ?_)
    rw [map_sum]
    refine Ideal.sum_mem _ fun k _ => ?_
    rw [map_mul, map_mul, hz j, hz k, pow_two]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul (evalPderiv_4 j) (evalPderiv_4 k))
  refine ⟨fun h0 => hsq (by rw [h0, zero_mul]; exact Ideal.zero_mem _), ?_⟩
  intro y k h0 hyi hyk hhyp
  by_cases hki : k = i
  · subst hki
    have h10Impl : (1 : R) = 0 := hyk.symm.trans hyi
    have hallImpl : ∀ r : R, r ∈ I ^ 2 := fun r => by
      rw [← mul_one r, h10Impl, mul_zero]; exact Ideal.zero_mem _
    exact hallImpl _
  have hRangeEqMemRange : k ∈ ({i}ᶜ : Finset (Fin 3)) := by simpa using hki
  set c : Fin 3 → R := fun j => (specialize G x) (b k j + b j k) with hc
  set e : Fin 3 → Fin 3 → R := fun m j => eval x (pderiv m (pderiv j G)) with he
  have hT : ∀ m ∈ ({i}ᶜ : Finset (Fin 3)),
      (if k = m then (specialize G x) a else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * e m j ∈ I := by
    intro m hm
    have h1 := hI h0 _ (hb k hRangeEqMemRange m hm)
    rw [map_add, map_sum, apply_ite (specialize G x), map_zero] at h1
    simpa only [map_mul, hh, hc, he] using h1
  have hsum : ∑ m ∈ ({i}ᶜ : Finset (Fin 3)), y m *
      ((if k = m then (specialize G x) a else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * e m j) ∈ I :=
    Ideal.sum_mem _ fun m hm => Ideal.mul_mem_left _ _ (hT m hm)
  have hrestImpl : ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * ∑ m, e m j * y m ∈ I :=
    Ideal.sum_mem _ fun j hj => Ideal.mul_mem_left _ _ (hhyp j (by simpa using hj))
  have he2Impl : ∀ j, ∑ m, e m j * y m = ∑ m ∈ ({i}ᶜ : Finset (Fin 3)), e m j * y m := by
    intro j
    rw [← Finset.sum_add_sum_compl {i}, Finset.sum_singleton, hyi, mul_zero, zero_add]
  have he1 : ∑ m ∈ ({i}ᶜ : Finset (Fin 3)), y m *
      ((if k = m then (specialize G x) a else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * e m j) =
      (specialize G x) a + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * ∑ m, e m j * y m := by
    simp only [he2Impl, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mul_sum]
    simp only [hRangeEqMemRange, ↓reduceIte]
    rw [hyk, one_mul, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  have ha : (specialize G x) a ∈ I := by
    have := I.sub_mem hsum hrestImpl
    rwa [he1, add_sub_cancel_right] at this
  exact hsq (by rw [pow_two]; exact Ideal.mul_mem_mul h0 ha)

end Arithmetic.MilnorWood.PlaneCurves
