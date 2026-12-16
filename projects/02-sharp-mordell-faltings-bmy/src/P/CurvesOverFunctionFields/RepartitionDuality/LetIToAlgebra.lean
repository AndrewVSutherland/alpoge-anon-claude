import P.CurvesOverFunctionFields.RepartitionDuality.ArithmeticPointsCondition
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.FunctionFieldCurves.PointsImpl

open Module IntermediateField
open scoped Classical

theorem letIToAlgebra_8 : CombConditionCondition_4 := by
  intro evalEqPow k F E _ _ _ _ _ _ _ j t ht
  have hC := evalEqPow.aevalEqAlgebraMap
  letI : Algebra F E := (j : F →+* E).toAlgebra
  have : IsScalarTower k F E := IsScalarTower.of_algebraMap_eq (fun c => (j.commutes c).symm)
  have onePointData : FiniteDimensional F E := by
    let L : IntermediateField k E := j.fieldRange
    have hL : L ≠ ⊥ := by
      intro hbot
      obtain ⟨x1, hx1, -⟩ := IrreducibleSubmoduleCondition.heightOneSpectrumEqAsIdeal (k := k) (F := F)
      have hm : j x1 ∈ L := ⟨x1, rfl⟩
      rw [hbot] at hm
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hm
      have h1 : j x1 = j (algebraMap k F c) := by rw [j.commutes, hc]
      have h2 : x1 = algebraMap k F c := (RingHom.injective (j : F →+* E)) h1
      exact hx1 (h2 ▸ isAlgebraic_algebraMap c)
    obtain ⟨-, hfin⟩ := hC.ratFunc_19 k E L hL
    let e : F ≃ₐ[k] L := AlgEquiv.ofInjectiveField j
    letI : Algebra F L := ((e : F ≃+* L) : F →+* L).toAlgebra
    have : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq (fun f => rfl)
    have : Module.Finite F L := Module.Finite.of_surjective (Algebra.linearMap F L) e.surjective
    exact Module.Finite.trans L E
  have hM := hC.unfoldVAdd
  have hA := hC.addValuationWithTop
  have hK0 := hC.ratFunc
  have hZImpl := hC.ratFunc_4
  have hV := hC.ratFunc_2
  have ht0Impl : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have hTNeAlgebraMap : ∀ c : k, t ≠ algebraMap k E c := fun c h => ht (h ▸ isAlgebraic_algebraMap c)
  have := hC.ratFunc_8 k F
  obtain ⟨P0, hP0⟩ := Infinite.exists_notMem_finset
    (((hZImpl k E t ht0Impl).toFinset).image (fun Q : PlaceImpl k E => Q.finitePlaceEqFinrank F))
  have hreg : ∀ Q : PlaceImpl k E, Q.finitePlaceEqFinrank F = P0 → Q.oneLeFinrank 0 t := by
    intro Q hQ
    have h1 : Q.valuationIdentity t = 0 := by
      by_contra h2
      exact hP0 (Finset.mem_image.2 ⟨Q, (Set.Finite.mem_toFinset _).2 h2, hQ⟩)
    exact Or.inr h1.symm.le
  obtain ⟨S0, hS0, hsum⟩ := hC.ratFunc_26 k F E P0
  have hNeInProof : ∑ Q ∈ S0, Q.hasDerivAtEqEta F ≠ 0 := by rw [hsum]; exact Module.finrank_pos.ne'
  obtain ⟨LatticeSubmoduleCondition, hAevalGtElim⟩ := Finset.nonempty_of_sum_ne_zero hNeInProof
  have hHdisj : LatticeSubmoduleCondition.finitePlaceEqFinrank F = P0 := (hS0 LatticeSubmoduleCondition).2 hAevalGtElim
  set c := LatticeSubmoduleCondition.val t with hCEqAdd
  set t' := t - algebraMap k E c with hboundInProof_2
  have hMulNeZeroDistinct_3 : t' ≠ 0 := fun h => hTNeAlgebraMap c (sub_eq_zero.1 h)
  have hAlgebraMapDistinct_38 : ∀ c' : k, t' ≠ algebraMap k E c' := by
    intro c' h
    apply hTNeAlgebraMap (c' + c)
    rw [map_add, ← h, sub_add_cancel]
  have hPlace : ∀ Q : PlaceImpl k E, Q.finitePlaceEqFinrank F = P0 → Q.oneLeFinrank 0 t' :=
    fun Q hQ => Q.subEqAddNeg hM hA (hreg Q hQ) (Q.algebraMapInProof_4 hK0 c)
  have hAlgebraMapIdentity_162 : LatticeSubmoduleCondition.oneLeFinrank 1 t' := LatticeSubmoduleCondition.algebraMapInProof_8 hV (hreg LatticeSubmoduleCondition hHdisj)
  set x := Algebra.norm F t' with hxdef
  have hx0 : x ≠ 0 := Algebra.norm_ne_zero_iff.2 hMulNeZeroDistinct_3
  choose S hS hordImpl using fun P : PlaceImpl k F => hC.ratFunc_42 k F E P t' hMulNeZeroDistinct_3
  have hpos : 1 ≤ P0.valuationIdentity x := by
    rw [hordImpl P0]
    have hnn : ∀ Q ∈ S P0, 0 ≤ Q.valuationIdentity t' :=
      fun Q hQ => (Q.valuationIdentityIff hMulNeZeroDistinct_3).1 (hPlace Q ((hS P0 Q).2 hQ))
    have hHdisj_2 : LatticeSubmoduleCondition ∈ S P0 := (hS P0 LatticeSubmoduleCondition).1 hHdisj
    calc (1 : ℤ) ≤ LatticeSubmoduleCondition.valuationIdentity t' := (LatticeSubmoduleCondition.valuationIdentityIff hMulNeZeroDistinct_3).1 hAlgebraMapIdentity_162
      _ ≤ ∑ Q ∈ S P0, Q.valuationIdentity t' := Finset.single_le_sum hnn hHdisj_2
  have hAlgebraMapEqBy_24 : ∀ c' : k, x ≠ algebraMap k F c' := by
    intro c' h
    by_cases hc' : c' = 0
    · exact hx0 (by rw [h, hc', map_zero])
    · have h1 := hK0 k F P0 c' hc'
      rw [← h] at h1
      omega
  obtain ⟨D, hD⟩ := hC.frameCondition k F x hAlgebraMapEqBy_24
  refine ⟨⟨x, D, hD⟩, ?_⟩
  show finrank k⟮x⟯ F ≤ finrank k⟮t⟯ E
  obtain ⟨-, hpx⟩ := hC.sumMax k F x hAlgebraMapEqBy_24
  obtain ⟨-, hptImpl⟩ := hC.sumMax k E t' hAlgebraMapDistinct_38
  have hadj : (k⟮t'⟯ : IntermediateField k E) = k⟮t⟯ := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]
      exact sub_mem (mem_adjoin_simple_self k t) (IntermediateField.algebraMap_mem _ c)
    · rw [adjoin_simple_le_iff]
      have h1 := add_mem (mem_adjoin_simple_self k t') (IntermediateField.algebraMap_mem k⟮t'⟯ c)
      rwa [hboundInProof_2, sub_add_cancel] at h1
  have key : (evalLePow k x).sumMax ≤ (evalLePow k t').sumMax := by
    simp only [EqnLocallyOpensToBaseData.sumMax, Finsupp.sum]
    have step1Impl : ∑ P ∈ (evalLePow k x).support, max 0 (-(evalLePow k x P)) ≤
        ∑ P ∈ (evalLePow k x).support, ∑ Q ∈ S P, max 0 (-Q.valuationIdentity t') := by
      apply Finset.sum_le_sum
      intro P _
      rw [valuationIdentityIdentity_4 hZImpl hx0 P, hordImpl P]
      apply max_le
      · exact Finset.sum_nonneg (fun Q _ => le_max_left _ _)
      · rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum (fun Q _ => le_max_right _ _)
    have hdisj : ((evalLePow k x).support : Set (PlaceImpl k F)).PairwiseDisjoint S := by
      intro P _ P' _ hNeInProof
      rw [Function.onFun, Finset.disjoint_left]
      intro Q hQ hQ'
      exact hNeInProof (((hS P Q).2 hQ).symm.trans ((hS P' Q).2 hQ'))
    rw [← Finset.sum_biUnion hdisj] at step1Impl
    refine step1Impl.trans ?_
    have hfil := Finset.sum_filter_of_ne (s := (evalLePow k x).support.biUnion S)
      (f := fun Q => max 0 (-Q.valuationIdentity t')) (p := fun Q => Q ∈ (evalLePow k t').support) (by
        intro Q _ hQ
        rw [Finsupp.mem_support_iff, valuationIdentityIdentity_4 hZImpl hMulNeZeroDistinct_3 Q]
        intro h0
        rw [h0] at hQ
        simp at hQ)
    rw [← hfil]
    calc _ ≤ ∑ Q ∈ (evalLePow k t').support, max 0 (-Q.valuationIdentity t') :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun Q hQ => (Finset.mem_filter.1 hQ).2)
            (fun Q _ _ => le_max_left _ _)
      _ = ∑ Q ∈ (evalLePow k t').support, max 0 (-(evalLePow k t' Q)) :=
          Finset.sum_congr rfl (fun Q _ => by rw [valuationIdentityIdentity_4 hZImpl hMulNeZeroDistinct_3 Q])
  rw [← hadj]
  have h := key
  rw [hpx, hptImpl] at h
  exact_mod_cast h

end Arithmetic.FunctionFieldCurves.PointsImpl
