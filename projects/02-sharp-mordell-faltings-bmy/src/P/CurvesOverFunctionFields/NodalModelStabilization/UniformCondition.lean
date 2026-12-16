import P.CurvesOverFunctionFields.NodalModelStabilization.Count
import P.CurvesOverFunctionFields.PluriformReduction.OneSigmaMkInjective

noncomputable section

namespace Arithmetic.FunctionFieldCurves.SkelParTheory

open Module
open scoped NNReal Classical

theorem uniformCondition : UniformCondition := by
  intro hC L K _ _ _ hK T hT
  have notBallCountable : ∀ f : K, IntermediateField.adjoin L {f} = ⊤ → ∀ c, f ≠ algebraMap L K c := by
    rintro _ h c rfl
    obtain ⟨x, hx, -⟩ := hK.heightOneSpectrumEqAsIdeal
    rw [IntermediateField.adjoin_simple_eq_bot_iff.mpr (IntermediateField.algebraMap_mem _ c)] at h
    obtain ⟨d, rfl⟩ := IntermediateField.mem_bot.mp (h ▸ IntermediateField.mem_top (x := x))
    exact hx (isAlgebraic_algebraMap d)
  have one : ∀ f : K, IntermediateField.adjoin L {f} = ⊤ →
      ∃ P : PlaceImpl L K, P.valuationIdentity f = -1 ∧ ∀ Q, Q ≠ P → 0 ≤ Q.valuationIdentity f := by
    intro f hf
    have pairIdentity : f ≠ 0 := fun h => notBallCountable f hf 0 (by rw [h, map_zero])
    have h := (hC.sumMax L K f (notBallCountable f hf)).2
    rw [hf, IntermediateField.finrank_top, EqnLocallyOpensToBaseData.sumMax, Finsupp.sum, Nat.cast_one] at h
    simp only [valuationIdentityIdentity_4 hC.ratFunc_4 pairIdentity] at h
    obtain ⟨P, hP, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
    rw [← Finset.add_sum_erase _ _ hP] at h
    have h2 := Finset.sum_nonneg (s := (evalLePow L f).support.erase P) fun Q _ => le_max_left 0 (-Q.valuationIdentity f)
    refine ⟨P, by omega, fun Q hQ => not_lt.mp fun h3 => ?_⟩
    have h4 := Finset.single_le_sum (s := (evalLePow L f).support.erase P) (fun Q _ => le_max_left 0 (-Q.valuationIdentity f))
      (Finset.mem_erase.mpr ⟨hQ, Finsupp.mem_support_iff.mpr (valuationIdentityIdentity_4 hC.ratFunc_4 pairIdentity Q ▸ h3.ne)⟩)
    omega
  have z : ∀ c, T - algebraMap L K c ≠ 0 := fun c => sub_ne_zero.mpr (notBallCountable T hT c)
  have powerSeries : T ≠ 0 := by simpa using z 0
  obtain ⟨I, i1Impl, i2Impl⟩ := one T hT
  choose P p1 p2 using fun c => one (T - algebraMap L K c)⁻¹ (by
    rw [eq_top_iff, ← hT, IntermediateField.adjoin_simple_le_iff]
    simpa using add_mem (inv_mem (IntermediateField.mem_adjoin_simple_self L (T - algebraMap L K c)⁻¹))
      (IntermediateField.algebraMap_mem _ c))
  simp only [PlaceImpl.orderIdentity _ hC.unfoldVAdd (z _), neg_inj, neg_nonneg] at p1 p2
  have inf : ∀ c, I.valuationIdentity (T - algebraMap L K c) = -1 := fun c => by
    rcases eq_or_ne c 0 with rfl | hc
    · simpa using i1Impl
    · rw [sub_eq_add_neg, I.valuationIdentityIdentity_9 hC powerSeries, i1Impl]
      rw [I.valuationIdentityIdentity_6 hC.unfoldVAdd, hC.ratFunc _ _ I c hc, i1Impl]
      norm_num
  have fin : ∀ l c, (P l).valuationIdentity (T - algebraMap L K c) = if l = c then 1 else 0 := fun l c => by
    split_ifs with h
    · exact h ▸ p1 l
    · have h1 := hC.ratFunc _ _ (P l) _ (sub_ne_zero.mpr h)
      rw [show T - algebraMap L K c = algebraMap L K (l - c) + (T - algebraMap L K l) by rw [map_sub]; ring,
        (P l).valuationIdentityIdentity_9 hC ((map_ne_zero _).mpr (sub_ne_zero.mpr h)) (by rw [h1, p1]; norm_num), h1]
  have all : ∀ Q, Q ≠ I → ∃ l, Q = P l := fun Q hQ => ⟨Q.val T, not_not.mp fun h => by
    have h1 := (Q.algebraMapInProof_11 hC (.inr (i2Impl Q hQ))).resolve_left (z _)
    have h2 := p2 _ Q h
    omega⟩
  refine ⟨fun o => o.elim I P, ⟨?_, fun Q => ?_⟩, inf, fin, ?_⟩
  · rintro (_ | l) (_ | l') h
    · rfl
    · exact absurd ((inf l').symm.trans ((congrArg (PlaceImpl.valuationIdentity · _) h).trans (p1 l'))) (by norm_num)
    · exact absurd ((inf l).symm.trans ((congrArg (PlaceImpl.valuationIdentity · _) h.symm).trans (p1 l))) (by norm_num)
    · simpa using (fin l l').symm.trans ((congrArg (PlaceImpl.valuationIdentity · _) h).trans (p1 l'))
  · rcases eq_or_ne Q I with rfl | h
    · exact ⟨none, rfl⟩
    · obtain ⟨l, rfl⟩ := all Q h
      exact ⟨some l, rfl⟩
  · obtain ⟨D, hD⟩ := hC.frameCondition L K T (notBallCountable T hT)
    have h := hC.ratFunc_7 L K ⟨T, D, hD⟩
    rw [show Frame.K ⟨T, D, hD⟩ = Finsupp.single I (-2) from Finsupp.ext fun Q => ?_, EqnLocallyOpensToBaseData.asIdealEqP,
      Finsupp.sum_single_index rfl] at h
    · omega
    rcases eq_or_ne Q I with rfl | h
    · rw [hC.ratFunc_9 _ _ _ Q T⁻¹ (by rw [Q.orderIdentity hC.unfoldVAdd powerSeries, i1Impl, neg_neg]), Finsupp.single_eq_same]
      simp [D.leibniz_inv, hD, Q.valuationIdentityIdentity_6 hC.unfoldVAdd, Q.orderIdentity hC.unfoldVAdd (pow_ne_zero 2 powerSeries), Q.orderIdentity_3 hC.unfoldVAdd powerSeries, i1Impl]
    · obtain ⟨l, rfl⟩ := all Q h
      rw [hC.ratFunc_9 _ _ _ _ _ (p1 l), Finsupp.single_eq_of_ne h]
      simp [hD, PlaceImpl.valuationIdentityIffExp _ hC.unfoldVAdd]

end Arithmetic.FunctionFieldCurves.SkelParTheory
