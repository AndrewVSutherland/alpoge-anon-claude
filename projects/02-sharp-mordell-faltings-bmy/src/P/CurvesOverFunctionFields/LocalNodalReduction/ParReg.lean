import P.CurvesOverFunctionFields.LocalNodalReduction.Ground
import P.CurvesOverFunctionFields.LocalNodalReduction.RedHa
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.FunctionFieldCurves.LocalImpl

open Module
open scoped NNReal Classical

theorem zMod_87 : GroundAvoidsCentersCondition_8 := by
  intro G L Ω F _ _ _ _ _ _ t hB X b S M hM
  have hC := G.aevalEqAlgebraMap
  have hR := G.spanRange_3.mean L Ω t hB
  have hV := hM.toValuationAlgebraMapInjRedData
  have nz : ∀ {i a}, M.v i a = 1 → a ≠ 0 := fun h e => by simp [e] at h
  have v1 : ∀ β, M.v β.1 (M.par β) = 1 := fun β => (hV.redIff (hM.par β).1.2.1).mpr fun h => by
    have := (hM.par β).2.1
    rw [h, PlaceImpl.valuationEqWithZero] at this
    exact zero_ne_one this
  have v2 : ∀ β c, M.par β * M.par (S.topInProof β) = algebraMap Ω F c → M.v (S.topInProof β).1 (M.par β) = b.1 c := by
    intro β c h
    rw [← hV.ext (S.topInProof β).1, ← h, map_mul, v1, mul_one]
  have reg : ∀ β ξ x, M.Over x β → x.oneLeFinrank 0 (M.par β - algebraMap Ω F ξ) := fun β ξ x hx =>
    x.subEqAddNeg hC.unfoldVAdd hC.addValuationWithTop ((hM.par β).1.1 x hx) (x.algebraMapInProof_4 hC.ratFunc _)
  have factorialBound : ∀ (γ : S.endInProof) (a : F) (ξ : Ω), ξ ≠ 0 → M.v γ.1 (ξ⁻¹ • a) ≤ 1 → γ.2.oneLeFinrank 1 (M.red γ.1 (ξ⁻¹ • a)) →
      M.v γ.1 ((-ξ⁻¹) • (a - algebraMap Ω F ξ)) = 1 ∧
        γ.2.valuationIdentity (M.red γ.1 ((-ξ⁻¹) • (a - algebraMap Ω F ξ))) = 0 := by
    intro γ a ξ h0 h1 h2
    have e : (-ξ⁻¹) • (a - algebraMap Ω F ξ) = 1 - ξ⁻¹ • a := by
      rw [neg_smul, smul_sub, neg_sub, Algebra.smul_def ξ⁻¹ (algebraMap Ω F ξ), ← map_mul, inv_mul_cancel₀ h0, map_one]
    have h3 : γ.2.oneLeFinrank 1 (M.red γ.1 (1 - ξ⁻¹ • a) - 1) := by
      rw [hV.redIdentity (map_one _).le h1, hV.redEqOne, sub_sub_cancel_left]
      exact γ.2.unfoldMapNeg hC.unfoldVAdd h2
    rw [e]
    exact ⟨(hV.redIff (hV.subLeOne (map_one _).le h1)).mpr (γ.2.aNeZero_3 hC h3),
      γ.2.valuationIdentityEqZero_2 hC h3⟩
  have logLeFinrank : ∀ β ξ (c : Ω), (β ∈ S.rangeBound → M.v (S.topInProof β).1 (M.par β) < b.1 ξ) →
      M.v β.1 (c • (M.par β - algebraMap Ω F ξ)) = 1 →
      M.logLeFinrank β (M.par β - algebraMap Ω F ξ) = β.2.valuationIdentity (M.red β.1 (c • (M.par β - algebraMap Ω F ξ))) := by
    intro β ξ c h hc
    by_cases hβ : β ∈ S.rangeBound
    · have hp : 0 < b.1 ξ := zero_le.trans_lt (h hβ)
      have h1 : M.v (S.topInProof β).1 (ξ⁻¹ • M.par β) < 1 := by
        rw [hV.mulIdentity_27, map_inv₀, inv_mul_lt_one₀ hp]
        exact h hβ
      obtain ⟨h2, h3⟩ := factorialBound (S.topInProof β) (M.par β) ξ ((map_ne_zero _).mp hp.ne') h1.le
        (.inl ((hV.polynomialIdentityEqZero _ _ h1.le).mpr h1))
      have := hM.slope β _ c _ hc h2
      rwa [h3, ite_self, add_zero] at this
    · have := hM.slope β _ c c hc (by rwa [S.rangeBoundIffTop.mp hβ])
      rwa [if_neg hβ, add_zero] at this
  have small : ∀ β x, M.Over x β → b.1 (x.val (M.par β)) < 1 := by
    intro β x hx
    by_contra h
    rw [not_lt] at h
    have hp := zero_lt_one.trans_le h
    have h0 : b.1 (x.val (M.par β))⁻¹ ≤ 1 := by rwa [map_inv₀, inv_le_one₀ hp]
    obtain ⟨l, hl⟩ := hR.residue b _ h0
    obtain ⟨h2, h3⟩ := factorialBound β (M.par β) _ ((map_ne_zero _).mp hp.ne') (by rwa [hV.mulIdentity_27, v1, mul_one]) (by
      rw [Algebra.smul_def, hV.polynomialIdentityIdentity _ _ _ ((hV.ext _ _).le.trans h0) (v1 β).le,
        hV.redEqAlgebraMap (b.algebraMapLeOne_2 l) hl]
      exact zero_add (1 : ℤ) ▸ β.2.algebraMapInProof_3 hC.unfoldVAdd (β.2.algebraMapInProof_4 hC.ratFunc l) (.inr (hM.par β).2.1.ge))
    have h4 := logLeFinrank β _ _ (fun hβ => by
      obtain ⟨c, -, hc, hxy⟩ := (hM.par β).2.2 hβ
      exact (v2 β c hxy).trans_lt (hc.trans_le h)) h2
    have a0 := right_ne_zero_of_smul (nz h2)
    have h5 := M.valuationIdentityBound hC a0 (reg β _) hx
    have h6Impl := (x.algebraMapInProof_11 hC ((hM.par β).1.1 x hx)).resolve_left a0
    omega
  intro β
  have one : ∀ ξ, M.SubmoduleSubmoduleConditionCondition b.1 β ξ → M.par β - algebraMap Ω F ξ ≠ 0 ∧ M.logLeFinrank β (M.par β - algebraMap Ω F ξ) = 1 := by
    intro ξ h
    have h1 : M.v β.1 (algebraMap Ω F ξ) < 1 := (hV.ext _ _).trans_lt h.1
    have h2 : M.red β.1 (M.par β - algebraMap Ω F ξ) = M.red β.1 (M.par β) := by
      rw [hV.redIdentity (v1 β).le h1.le, (hV.polynomialIdentityEqZero _ _ h1.le).mpr h1, sub_zero]
    have h3 := (hV.redIff (hV.subLeOne (v1 β).le h1.le)).mpr (h2 ▸ (hV.redIff (v1 β).le).mp (v1 β))
    exact ⟨nz h3, by rw [logLeFinrank β ξ 1 h.2 (by rwa [one_smul]), one_smul, h2, (hM.par β).2.1]⟩
  have first : ∀ x, M.Over x β → M.SubmoduleSubmoduleConditionCondition b.1 β (x.val (M.par β)) ∧
      x.valuationIdentity (M.par β - algebraMap Ω F (x.val (M.par β))) = 1 := by
    intro x hx
    have hm : M.SubmoduleSubmoduleConditionCondition b.1 β (x.val (M.par β)) := ⟨small β x hx, fun hβ => by
      obtain ⟨c, hc0, -, hxy⟩ := (hM.par β).2.2 hβ
      have hx' := M.overIff.mpr hx
      have h1 := x.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 ((hM.par β).1.1 x hx) ((hM.par _).1.1 x hx')
      rw [hxy, x.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2] at h1
      rw [v2 β c hxy, h1, map_mul]
      exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr (left_ne_zero_of_mul (h1 ▸ hc0))))
        (small _ x hx')⟩
    obtain ⟨a0, a1⟩ := one _ hm
    exact ⟨hm, le_antisymm (a1 ▸ M.valuationIdentityBound hC a0 (reg β _) hx)
      ((x.algebraMapInProof_11 hC ((hM.par β).1.1 x hx)).resolve_left a0)⟩
  refine ⟨first, fun ξ hξ => ?_, v1 β, fun hβ => ?_⟩
  · obtain ⟨a0, a1⟩ := one ξ hξ
    obtain ⟨y, hy, hy0⟩ : ∃ y, M.Over y β ∧ y.valuationIdentity (M.par β - algebraMap Ω F ξ) ≠ 0 := by
      by_contra h
      have := (M.valuationIdentityEqZero_10 hC a0 (reg β ξ)).mpr fun x hx => not_not.mp fun h' => h ⟨x, hx, h'⟩
      omega
    have y1Impl := (reg β ξ y hy).resolve_left a0
    refine ⟨y, ⟨hy, y.aevalEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (.inr (by omega))⟩, ?_⟩
    rintro x ⟨hx, rfl⟩
    by_contra hNeInProof
    have x1 := (first x hx).2
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (s := {x, y}) (t := (hC.ratFunc_4 Ω F _ a0).toFinset)
      (f := fun z => if M.Over z β then z.valuationIdentity (M.par β - algebraMap Ω F (x.val (M.par β))) else 0)
      (by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · simp [x1]
        · simpa [Finset.mem_singleton.mp hz] using hy0)
      fun z _ _ => M.overNonneg (reg β _) a0 z
    rw [← M.toFinsetIdentity hC β a0, Finset.sum_pair hNeInProof, if_pos hx, if_pos hy] at hs
    omega
  · obtain ⟨c, hc0, hc, hxy⟩ := (hM.par β).2.2 hβ
    have h1 := v2 (S.topInProof β) c (by rwa [S.hTopIdentity, mul_comm])
    unfold EtaleCoordinates.lengthInProof
    rw [h1, v2 β c hxy]
    exact ⟨(iffUnfoldNegPos ((map_ne_zero _).mpr hc0)).mpr hc, rfl⟩

end Arithmetic.FunctionFieldCurves.LocalImpl
