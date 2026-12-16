import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.AlternantForms.IsIntegralCoeGen

set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField

namespace ProjectiveVarieties.E

theorem projectiveVarietiesMap_15 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → InjectiveRangeCondition_5 → CoeffFinrankCondition_2 → CoeffFinrankCondition_4 := by
  rintro o _ fs ⟨c, hc, h⟩
  refine ⟨c, hc, fun σ s N n d a b K _ _ F h1 h2 h3 H hH hF => ?_⟩
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨D, k, e', G, γ, Z, d0, d1, hN, hG, hg, hα, hZImpl, traceEqZero, pc⟩ := h σ s N n d a b K F h1 h2 h3 φ H hH hF
  refine ⟨D, d0, d1, fun L _ _ _ O hO => ?_⟩
  obtain ⟨j, ι, hι, e1, e2, e3Impl⟩ := AlgebraMapEqOfIntegralValuationLeTheory.ring φ O D hO
  obtain ⟨p1, p2⟩ := fs N n d a b k e' O ℂ _ ι Z (toAffinePoint j G) hι (fun t ht => e3Impl t (hZImpl t ht)) fun i => (hG i).map j
  rw [AlgebraMapEqOfIntegralValuationLeTheory.bbImpl, e1] at p1 p2
  obtain ⟨p3Impl, γ₀, -, primrecGtPair⟩ := p2 γ hN traceEqZero
  exact ⟨AlgebraMapEqOfIntegralValuationLeTheory.monicEqAlgebraMap _ O F D (fun α => (hF α).1) hα hO, gen (toAffinePoint j G), AlgebraMapEqOfIntegralValuationLeTheory.vEqLinearMap o.valueEqZero_11 O _ _ j e2 G F hg,
    o.globalInProof_15 N _ O _ _ p3Impl (p1 pc), e', γ₀, primrecGtPair⟩

end ProjectiveVarieties.E
