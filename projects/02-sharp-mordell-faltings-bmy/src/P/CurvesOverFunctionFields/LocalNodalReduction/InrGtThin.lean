import P.CurvesOverFunctionFields.LocalNodalReduction.Ground
import P.CurvesOverFunctionFields.LocalNodalReduction.RedHa

noncomputable section

namespace Arithmetic.FunctionFieldCurves.LocalImpl

open Module
open scoped NNReal Classical

theorem inrGtThin : AvoidsCentersCondition := by
  intro G hAnalyticAtLeMax L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hC := G.aevalEqAlgebraMap
  have hV := hM.toValuationAlgebraMapInjRedData
  obtain ⟨coeffEqConstantCoeff_2, powBoundInProof_41, hPar, -⟩ := hAnalyticAtLeMax L Ω F t hB X b S M hM β
  have A : ∀ ξ, M.SubmoduleSubmoduleConditionCondition b.1 β ξ → M.v β.1 (M.par β - algebraMap Ω F ξ) = 1 := fun ξ h => by
    rw [Valuation.map_sub_eq_of_lt_left _ (by rw [hV.ext, hPar]; exact h.1), hPar]
  refine ⟨fun ξ h => ⟨A ξ h, (hV.polynomialIdentityIffCoeff (A ξ h).le hPar.le).mpr ?_, fun hβ => ?_⟩, fun hβ x hx => ?_, fun a ha => ?_⟩
  · rw [sub_sub_cancel_left, Valuation.map_neg, hV.ext]
    exact h.1
  · rw [Valuation.map_sub_eq_of_lt_right _ (by rw [hV.ext]; exact h.2 hβ), hV.ext]
  · refine (x.valuationIdentityIff_2 hC (fun h => by simp [h] at hPar) ((hM.par β).1.1 x hx)).mp fun h => ?_
    simpa [h] using (coeffEqConstantCoeff_2 x hx).1.2 hβ
  let Z := (hC.ratFunc_4 Ω F a ha).toFinset.filter (M.Over · β)
  let m : Ω →₀ ℤ := ∑ y ∈ Z, Finsupp.single (y.val (M.par β)) (y.valuationIdentity a)
  have m1 : ∀ ξ ∈ m.support, M.SubmoduleSubmoduleConditionCondition b.1 β ξ := fun ξ hξ => by
    obtain ⟨y, hy, h⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hξ)
    exact Finset.mem_singleton.mp (Finsupp.support_single_subset h) ▸ (coeffEqConstantCoeff_2 y (Finset.mem_filter.mp hy).2).1
  refine ⟨m, m1, fun x hx => ?_⟩
  have prodEqMul : x.valuationIdentity a = m (x.val (M.par β)) := by
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single x, Finsupp.single_eq_same]
    · exact fun y hy hNeInProof => Finsupp.single_eq_of_ne fun h =>
        hNeInProof ((powBoundInProof_41 _ (coeffEqConstantCoeff_2 x hx).1).unique ⟨(Finset.mem_filter.mp hy).2, h.symm⟩ ⟨hx, rfl⟩)
    · intro h
      rw [Finsupp.single_eq_same]
      simpa [Z, hx] using h
  have B : ∀ s ⊆ m.support, x.valuationIdentity (∏ ξ ∈ s, (M.par β - algebraMap Ω F ξ) ^ m ξ) =
      ∑ ξ ∈ s, if x.val (M.par β) = ξ then m ξ else 0 := by
    have d0 : ∀ ξ ∈ m.support, M.par β - algebraMap Ω F ξ ≠ 0 := fun ξ hξ h => by simpa [h] using A ξ (m1 ξ hξ)
    intro s hs
    induction s using Finset.induction_on with
    | empty => simpa using x.valuationIdentityIffExp hC.unfoldVAdd
    | insert ξ s hξ ih =>
      have hs' := (Finset.subset_insert ξ s).trans hs
      have d1 := d0 ξ (hs (Finset.mem_insert_self ξ s))
      rw [Finset.prod_insert hξ, Finset.sum_insert hξ, hC.unfoldVAdd _ _ x _ _ (zpow_ne_zero _ d1)
        (Finset.prod_ne_zero_iff.mpr fun η hη => zpow_ne_zero _ (d0 η (hs' hη))), ih hs', x.valuationIdentityIdentity hC.unfoldVAdd d1]
      congr 1
      split_ifs with h
      · rw [← h, (coeffEqConstantCoeff_2 x hx).2, mul_one]
      · have r1 := (hM.par β).1.1 x hx
        have r2 := x.algebraMapInProof_4 hC.ratFunc ξ
        rw [(x.valuationIdentityIff_2 hC d1 (x.subEqAddNeg hC.unfoldVAdd hC.addValuationWithTop r1 r2)).mp, mul_zero]
        rwa [x.valuationBound_11 hC r1 r2, x.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2, sub_ne_zero]
  refine ⟨prodEqMul, (B _ subset_rfl).trans ?_⟩
  rw [Finset.sum_ite_eq, prodEqMul]
  split_ifs with h
  exacts [rfl, (Finsupp.notMem_support_iff.mp h).symm]

end Arithmetic.FunctionFieldCurves.LocalImpl
