module
public import P.VarietiesOverNumberFields.LocalHeightSums.SupportIdentityDistinct

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.ArithmeticCondition_57
open NumberField Module TopologicalSpace Variety

theorem hrestLogDiscr (hW : NumberFieldPointCondition_4) (hU : ClosedsSupportIdentityCondition) (hS : NumberFieldBelowCondition)
    (h : NumberFieldClosedsCondition) : NumberFieldClosedsCondition_3 := by
  intro k _ _ V K D A hK hD hA r ε hε
  obtain ⟨Z₀, dependsOnInProof_13, hrestImpl⟩ := h k V K A 1 (fun _ => D) hK hA (fun _ => hD) r ε hε
  obtain ⟨Z, hZImpl, hIteFalse_3, extInProof_22⟩ := supportIdentityDistinct hU D Z₀ dependsOnInProof_13
  refine ⟨Z, hZImpl, fun S hXIdentity_3 logDiscr submoduleSubfield_3 hValueNonneg_38 hOneLeLogDiscr hlAImpl => ?_⟩
  obtain ⟨C₀, hC₀⟩ := hrestImpl hXIdentity_3 submoduleSubfield_3 (fun _ => logDiscr) hValueNonneg_38 hlAImpl (fun _ => hOneLeLogDiscr)
  obtain ⟨C, hC⟩ := hS k S
  refine ⟨C₀ + max C 0, fun F _ _ _ hF P hP => ?_⟩
  have hdInProof : P.pt ∉ D.supportIdentity_2 := fun hx => hP (extInProof_22 hx)
  obtain ⟨T, hTS, hT⟩ := sumIdentity_308 (hW k V D logDiscr hOneLeLogDiscr F P hdInProof)
    (fun w : Place F => ∃ v ∈ S, w.LiesOver v)
  have key := hC₀ F hF P (fun hx => hP (hIteFalse_3 hx)) T (fun _ => 0)
  beta_reduce at key
  rw [Finset.sum_coe_sort T (fun w => logDiscr F P w - w.logNorm), Finset.sum_sub_distrib, sub_div] at key
  have hN : (∑ w ∈ T, w.logNorm) / finrank k F ≤ max C 0 := by
    rcases (Nat.cast_nonneg (finrank k F) : (0 : ℝ) ≤ _).eq_or_lt with h0 | h0
    · rw [← h0, div_zero]
      exact le_max_right _ _
    · rw [div_le_iff₀ h0]
      exact (hC F T hTS).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0.le)
  have hAddBound_28 : logDiscr.placeFinrank P S = (∑ w ∈ T, logDiscr F P w) / finrank k F := by
    rw [LocalHeight.placeFinrank, hT]
  rw [hAddBound_28]
  linarith

end Arithmetic.CompleteVarieties.ArithmeticCondition_57
