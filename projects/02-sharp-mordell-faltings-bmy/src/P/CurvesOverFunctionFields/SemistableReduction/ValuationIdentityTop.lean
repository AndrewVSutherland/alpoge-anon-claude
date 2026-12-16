import P.CurvesOverFunctionFields.SemistableReduction.Subring
import P.CurvesOverFunctionFields.SemistableReduction.AlgebraMapIff
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem valuationIdentityTop : ArithmeticCondition_220 := by
  intro hC hK L Ω F _ _ _ _ _ _ b S V hb hV β hβ C t g g' ht
  have k := hK L Ω F b S V hb hV
  have t0 : t ≠ 0 := by rintro rfl; exact ht.2 (by simp)
  obtain ⟨u, u0, hu, u1, primrecGtUnpair⟩ : ∃ u : F, u ≠ 0 ∧ (∀ x, C x → x.valuationIdentity u = 0) ∧ V.v β.1 u = 1 ∧ V.v (S.topInProof β).1 u < 1 := by
    obtain ⟨c, hc⟩ := k.scale β.1 t t0
    have c0 : c ≠ 0 := by rintro rfl; simp at hc
    have h0 : c • t ≠ 0 := smul_ne_zero c0 t0
    have h1 : ∀ x, C x → x.valuationIdentity (c • t) = 0 := fun x hx => by
      rw [Algebra.smul_def, x.valuationIdentityIdentity_7 hC.unfoldVAdd hC.ratFunc c0, ht.1 x hx]
    have h2 : V.v (S.topInProof β).1 (c • t) ≠ 1 := fun h => ht.2 (by
      rw [← hc, k.smul, k.smul] at h
      exact (mul_left_cancel₀ (by simpa using c0) h).symm)
    rcases h2.lt_or_gt with h | h
    · exact ⟨_, h0, h1, hc, h⟩
    · exact ⟨_, inv_ne_zero h0, fun x hx => by rw [x.orderIdentity hC.unfoldVAdd h0, h1 x hx, neg_zero], by simp [hc],
        by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h⟩
  have valuationBound_4 : ∀ a ∈ V.Loc β C, V.v (S.topInProof β).1 a < 1 → V.AevalNormCondition β a := fun a ha h =>
    (aevalIff_9 hC).2 ⟨ha.2.1, (g.value a ha).1, by
      rw [topIdentity_37 hb g g' ha]; exact ((aevalIff_9 hC).1 (inlInProof_25 hV h)).2.2⟩
  have tendstoGtAtTop := (hV.redIff u1.le).1 u1
  have he := (β.2.valuationIdentityIff tendstoGtAtTop).1 (valuationBound_4 u ⟨fun x hx => Or.inr (hu x hx).ge, u1.le, primrecGtUnpair.le⟩ primrecGtUnpair).2
  have p2 : 0 < V.v (S.topInProof β).1 u := by simpa [pos_iff_ne_zero] using u0
  refine ⟨_, p2, fun a ha h1 => not_lt.1 fun h => ?_⟩
  obtain ⟨e, heImpl⟩ := Int.eq_ofNat_of_zero_le (zero_le_one.trans he)
  have aevalMemSubmodule : V.red β.1 a ≠ 0 := fun h0 => by
    rw [h0, PlaceImpl.valuationEqWithZero] at h1
    exact zero_ne_one h1
  have hp : V.v β.1 (a ^ e) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le ha.2.1
  have h2 : V.v (S.topInProof β).1 (a ^ e / u) < 1 := by
    rw [map_div₀, div_lt_one₀ p2, map_pow]
    exact (pow_le_of_le_one zero_le ha.2.2 (by omega)).trans_lt h
  have h3 := (valuationBound_4 (a ^ e / u) ⟨fun x hx => ?_, by rwa [map_div₀, u1, div_one], h2.le⟩ h2).2
  · rw [hV.redIdentity_3 hp u1, hV.redIdentity_4 ha.2.1, β.2.valuationIdentityIff (div_ne_zero (pow_ne_zero _ aevalMemSubmodule) tendstoGtAtTop),
      β.2.valuationIdentityIdentity_2 hC.unfoldVAdd (pow_ne_zero _ aevalMemSubmodule) tendstoGtAtTop, β.2.orderIdentity_3 hC.unfoldVAdd aevalMemSubmodule, h1, heImpl] at h3
    omega
  · simpa [div_eq_mul_inv] using x.algebraMapInProof_3 hC.unfoldVAdd (x.powMem hC (ha.1 x hx) e) (x.inrOrderIdentity hC u0 (hu x hx))

end Arithmetic.FunctionFieldCurves.NodalReduction
