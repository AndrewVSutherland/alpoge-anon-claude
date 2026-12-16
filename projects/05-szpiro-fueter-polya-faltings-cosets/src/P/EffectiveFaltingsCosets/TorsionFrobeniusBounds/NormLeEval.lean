module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.CoeToRingHomAeval
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace PointConditionCondition_2
open MvPolynomial Arithmetic.V.EffectiveForm

theorem normLeEval {G G' : ℕ → ℕ} (h : ClosedConditionDimCondition 1 G G') (g : ℕ) :
    g ≤ G g ∧ G (G g) ≤ totalDegreeNatDegree G g ∧ 1 ≤ totalDegreeNatDegree G g ∧ g ≤ resultantIffRoots G g * g + totalDegreeNatDegree G g ∧
      G (G g) ≤ resultantIffRoots G g * g + totalDegreeNatDegree G g ∧ resultantIffRoots G g * g + totalDegreeNatDegree G g ≤ arithmeticAllDegreesForm_5 G g ∧
      arithmeticAllDegreesForm_5 G g ≤ coeToRingHomInProof G g ∧ resultantIffRoots G g ≤ cardInProof_41 G g ∧ 2 * coeToRingHomInProof G g ≤ cardInProof_41 G g ∧
      G (G g) ≤ cardInProof_41 G g ∧ cardInProof_29 G g ≤ G' g ∧ 2 * cardInProof_41 G g ≤ G' g ∧
      (resultantIffRoots G g + 1) ^ g * (2 * cardInProof_41 G g + 1) ^ g + 1 ≤ G' g := by
  have hG := h.1
  have hL : Lift G G' := ClosedConditionDimCondition.lift (i := 0) h
  have k : 1000 ≤ G^[2] g := hG.powBoundInProof_7 g
  have c : ∀ {n i : ℕ}, n ≤ 1000 → 2 ≤ i → n ≤ G^[i] g := fun hn hi =>
    (hn.trans k).trans (hG.powLeSize hi le_rfl)
  have l1 : g < G g := hG.valuationStrictBound_2 g
  have l2Impl : G g < G (G g) := hG.valuationStrictBound_2 _
  have expLeNorm : G (G g) < totalDegreeNatDegree G g := hG.valuationStrictBound_2 _
  have logLeMul : resultantIffRoots G g * g + totalDegreeNatDegree G g < arithmeticAllDegreesForm_5 G g := hG.valuationStrictBound_2 _
  have addBound_3 : arithmeticAllDegreesForm_5 G g < coeToRingHomInProof G g := hG.valuationStrictBound_2 _
  have addLePow_2 : 2 * coeToRingHomInProof G g + 1 ≤ (2 * coeToRingHomInProof G g + 1) ^ (coeToRingHomInProof G g + 1) :=
    Nat.le_self_pow (by omega) _
  have powerSeriesCardLe : (2 * coeToRingHomInProof G g + 1) ^ (coeToRingHomInProof G g + 1) < cardInProof_41 G g := by
    unfold cardInProof_41 factorialInProof_17
    exact lt_of_le_of_lt (Nat.le_add_left _ _) (hG.valuationStrictBound_2 _)
  have argumentInProof_5 : resultantIffRoots G g ≤ resultantIffRoots G g * g + totalDegreeNatDegree G g := by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp only [resultantIffRoots, pow_zero, mul_zero, zero_add]
      omega
    · have := Nat.le_mul_of_pos_right (resultantIffRoots G g) hg
      omega
  have d3 : totalDegreeNatDegree G g ≤ G^[3] g := le_rfl
  have s4Impl : resultantIffRoots G g ≤ G^[4] g := hG.derivIdealSheafIterate_pow_le d3 (hG.bLePow 3 g)
  have cardGt : resultantIffRoots G g * g ≤ G^[5] g := hG.mulLeMax s4Impl (hG.bLePow 4 g)
  have synthInstanceCheckSynthOrder : resultantIffRoots G g * g + totalDegreeNatDegree G g ≤ G^[6] g := hG.add_memInProof cardGt (hG.up d3 (by norm_num))
  have valueEqZero_24 : arithmeticAllDegreesForm_5 G g ≤ G^[7] g := hG.powBoundInProof_4 synthInstanceCheckSynthOrder
  have modelInProof_4 : coeToRingHomInProof G g ≤ G^[8] g := hG.powBoundInProof_4 valueEqZero_24
  have valuationBoundContainsSpecialLe : 2 * coeToRingHomInProof G g ≤ G^[9] g := hG.mulLeMax (c (n := 2) (i := 8) (by norm_num) (by norm_num)) modelInProof_4
  have hMulLeMulOfNonnegLeftIdentity_4 : 2 * coeToRingHomInProof G g + 1 ≤ G^[10] g := hG.add_memInProof valuationBoundContainsSpecialLe (c (n := 1) (i := 9) (by norm_num) (by norm_num))
  have hMulEqMulLeMul_2 : coeToRingHomInProof G g + 1 ≤ G^[10] g :=
    hG.up (hG.add_memInProof modelInProof_4 (c (n := 1) (i := 8) (by norm_num) (by norm_num))) (by norm_num)
  have p11 : (2 * coeToRingHomInProof G g + 1) ^ (coeToRingHomInProof G g + 1) ≤ G^[11] g := hG.derivIdealSheafIterate_pow_le hMulLeMulOfNonnegLeftIdentity_4 hMulEqMulLeMul_2
  have hLeTransIdentity_58 : 2 * (2 * coeToRingHomInProof G g + 1) ^ (coeToRingHomInProof G g + 1) ≤ G^[12] g :=
    hG.mulLeMax (c (n := 2) (i := 11) (by norm_num) (by norm_num)) p11
  have hPowIdentity_46 : 2 * (2 * coeToRingHomInProof G g + 1) ^ (coeToRingHomInProof G g + 1) + 2 ≤ G^[13] g :=
    hG.add_memInProof hLeTransIdentity_58 (c (n := 2) (i := 12) (by norm_num) (by norm_num))
  have hLift : G (2 * (2 * coeToRingHomInProof G g + 1) ^ (coeToRingHomInProof G g + 1) + 2) +
      (2 * coeToRingHomInProof G g + 1) ^ (coeToRingHomInProof G g + 1) ≤ G^[15] g :=
    hG.add_memInProof (hG.powBoundInProof_4 hPowIdentity_46) (hG.up p11 (by norm_num))
  have hCardEqPowBound_2 : cardInProof_41 G g ≤ G^[16] g := hG.powBoundInProof_4 hLift
  have hCardEqAddMem : cardInProof_41 G g + 2 ≤ G^[17] g := hG.add_memInProof hCardEqPowBound_2 (c (n := 2) (i := 16) (by norm_num) (by norm_num))
  have hCardEqAddMem_3 : cardInProof_41 G g + 4 ≤ G^[17] g := hG.add_memInProof hCardEqPowBound_2 (c (n := 4) (i := 16) (by norm_num) (by norm_num))
  have hCardEqPowBound : cardInProof_29 G g ≤ G^[19] g := hG.powBoundInProof_4 (hG.derivIdealSheafIterate_pow_le hCardEqAddMem hCardEqAddMem_3)
  have hPowEqPowPos_8 : 2 * cardInProof_41 G g ≤ G^[17] g := hG.mulLeMax (c (n := 2) (i := 16) (by norm_num) (by norm_num)) hCardEqPowBound_2
  have hCardEqAddMem_2 : 2 * cardInProof_41 G g + 1 ≤ G^[18] g := hG.add_memInProof hPowEqPowPos_8 (c (n := 1) (i := 17) (by norm_num) (by norm_num))
  have hPowIdentity_406 : resultantIffRoots G g + 1 ≤ G^[17] g :=
    hG.up (hG.add_memInProof s4Impl (c (n := 1) (i := 4) (by norm_num) (by norm_num))) (by norm_num)
  have hPowEqDerivIdealSheafIteratePowLe : (resultantIffRoots G g + 1) ^ g ≤ G^[19] g := hG.up (hG.derivIdealSheafIterate_pow_le hPowIdentity_406 (hG.bLePow 17 g)) (by norm_num)
  have hCardEqDerivIdealSheafIteratePowLe : (2 * cardInProof_41 G g + 1) ^ g ≤ G^[19] g := hG.derivIdealSheafIterate_pow_le hCardEqAddMem_2 (hG.bLePow 18 g)
  have hCardIdentity_87 : (resultantIffRoots G g + 1) ^ g * (2 * cardInProof_41 G g + 1) ^ g + 1 ≤ G^[21] g :=
    hG.add_memInProof (hG.mulLeMax hPowEqDerivIdealSheafIteratePowLe hCardEqDerivIdealSheafIteratePowLe) (c (n := 1) (i := 20) (by norm_num) (by norm_num))
  refine ⟨l1.le, expLeNorm.le, by omega, by omega, by omega, logLeMul.le, addBound_3.le, by omega, by omega, by omega,
    hL.le hCardEqPowBound (by norm_num), hL.le hPowEqPowPos_8 (by norm_num), hL.le hCardIdentity_87 (by norm_num)⟩

end PointConditionCondition_2
end Corollaries.LogCotangent
