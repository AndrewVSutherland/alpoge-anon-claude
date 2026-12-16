import P.PointedCurveHeights.DiscFormComparison.FactorialConditionMonicCondition
import P.PointedCurveHeights.CurvesDiscsAndForms.Lift

namespace Arithmetic.SmoothCurve.FamilyHeightBounds
open MilnorWood Module MarkedCurves.ValuationSubringSubfieldDerivation

theorem existsIsRelPrimePderiv : NumberFieldSubalgebraCondition_18 :=
  have pull := DiscFormComparison.cellsHCring GenusImpl.NormalForms.framePre
  filterInProof_2.convergentInProof_4 DiscFormComparison.projectiveVarietiesMap
    (filterInProof_2.convergentInProof_2 pull DiscFormComparison.localSubringOfPrime filterInProof_2.convergentInProof_3 filterInProof_2.clear)
    (filterInProof_2.convergentInProof_5 pull DiscFormComparison.subalgebraHopen DiscFormComparison.memBallZeroIffHs DiscFormComparison.arithmeticInProof_97 filterInProof_2.clear)

theorem topFilterCells (hG : NodalFamilyLemmas.PowersChainRestrictData) (hE : OrderAlgebraMapCondition) : NumberFieldSubalgebraCondition_11 := by
  intro g n d ε B hg h F E _ _ _ _ _ P σ S hd hgen hS m hm
  obtain ⟨j, hj⟩ := (hG.dimensionInProof_6 F P.C).1 P.x
  obtain ⟨hA, I, hI, h0, -, -⟩ := hG.topFilter_2 F P j hj
  have := MarkedCurves.EqnLocallyOpensToBaseData.algebraMapXSubCNeZero hG.cells F _ _ I hA h0
  obtain ⟨i, j', L, χ, -, hvImpl, hk⟩ := injectiveEqZero hG hE σ hj hI
  have hMatrixBound : DiscFormComparison.OrderEncardCondition g (regularOff j') := by
    rw [L.ring, ← hgen]
    exact (filterInProof_2.convergentInProof hG.cells DiscFormComparison.projectiveVarietiesMap F E _ 0 _ Fin.elim0 hA.2).1
  have key := existsIsRelPrimePderiv E g n m _ χ _ hg hm hMatrixBound (finrankInProof_7 DiscFormComparison.projectiveVarietiesMap L.ring hA.2.1 hk
    (h F P j I S hd hgen ((cellsInProof_13 hG hE F P E).1 n σ).symm hj hI hS))
  rw [σ.divisor, hG.arithmeticSmoothCurve_3 E σ.C σ.x j' n m σ.y χ _ L.above hm hvImpl]
  refine fun η θ hη hθ hfin => (key η θ hη hθ hfin).trans ?_
  have hr : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have htower : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have h1 : 0 ≤ (m : ℝ) * finrank F E := by positivity
  rw [htower, bound, bound]
  nlinarith [mul_le_mul_of_nonneg_left hr h1]

theorem birationalData : BranchData → NodalFamilyLemmas.PowersChainRestrictData → NodalFamilyLemmas.BirationalData → NumberFieldSubalgebraCondition_11 := fun s hG _ =>
  topFilterCells hG (s.branchInProof_5 hG.toDomIntegralIdentityFinFaceData (s.branchInProof_3 hG.toDomIntegralIdentityFinFaceData))

end Arithmetic.SmoothCurve.FamilyHeightBounds
