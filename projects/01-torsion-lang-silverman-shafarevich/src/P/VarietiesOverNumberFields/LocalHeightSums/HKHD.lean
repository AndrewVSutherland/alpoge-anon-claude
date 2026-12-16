module
public import P.VarietiesOverNumberFields.RegularFunctions.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.ArithmeticCondition_57
open NumberField Module TopologicalSpace Variety

theorem hKHD (h : NumberFieldClosedsCondition_4) : NumberFieldClosedsCondition_5 := by
  intro k _ _ V K D A hK hD hA ε hε
  obtain ⟨Z, hZImpl, H⟩ := h k V K A 1 (fun _ => D) hK hA (fun _ => hD) ε hε
  refine ⟨Z, hZImpl, fun F _ _ _ S hXIdentity_3 logDiscr submoduleSubfield_3 hK' hD' hA' => ?_⟩
  obtain ⟨C, hC⟩ := H hXIdentity_3 submoduleSubfield_3 (fun _ => logDiscr) hK' hA' (fun _ => hD') (finrank k F)
  refine ⟨C * (1 + Real.log |(discr F : ℝ)|) + (∑ w ∈ S, w.logNorm) / finrank k F,
    fun P hP => ?_⟩
  have key := hC F le_rfl P hP S (fun _ => 0)
  beta_reduce at key
  rw [Finset.sum_coe_sort S (fun w => logDiscr F P w - Place.logNorm w), Finset.sum_sub_distrib,
    sub_div] at key
  linarith

end Arithmetic.CompleteVarieties.ArithmeticCondition_57
