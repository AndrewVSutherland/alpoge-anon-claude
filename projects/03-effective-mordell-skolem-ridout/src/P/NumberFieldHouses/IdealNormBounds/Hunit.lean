import P.NumberFieldHouses.IdealNormBounds.FinrankIdeal
import P.NumberFieldHouses.IdealNormBounds.PolyCanonicalEmbedding

namespace Arithmetic.F
open NumberField Module Arithmetic.modularFormCard

theorem arithmeticOneBound : NumberFieldLogDiscrCondition := fun F _ _ => Arithmetic.modularFormCard.oneBound_5 F

theorem oneLePowSuccPosLe_2 (d r : ℕ) : (5 : ℝ) ≤ arithmeticInProof_18 d r := by
  have h1 : 1 ≤ (d + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos d)
  have h : 5 ≤ arithmeticInProof_18 d r := by
    simp only [arithmeticInProof_18, arithmeticAbelianHeights_7]
    nlinarith [h1, Nat.zero_le ((d + 1) * r ^ 4)]
  exact_mod_cast h

theorem hderivLiftFinrank (hderivLift : NumberFieldLogDiscrCondition) (hBd : BoundedDegreeImpl) (hunitInProof_10 : RedData) : NumberFieldLmulCharpolyCondition arithmeticInProof_18 := by
  intro F _ _ d r hd hr δ x hValueNonneg hδ1 _ _ hMatrixBound hbig
  subst hd
  have hl : 1 ≤ logDiscr F := hderivLift F
  have h5 : (5 : ℝ) ≤ arithmeticInProof_18 (finrank ℚ F) r * logDiscr F :=
    le_trans (oneLePowSuccPosLe_2 _ r) (le_mul_of_one_le_right (by positivity) hl)
  obtain ⟨X, hClosedBallMembership, hX1, hInrMvPolynomial, hAddLeX, hGDivisibility⟩ := hBd F x δ hValueNonneg.le hδ1 hMatrixBound (le_trans h5 hbig)
  obtain ⟨z, hz⟩ := hunitInProof_10 F r hr (δ / 2 ^ (finrank ℚ F + 2)) X hClosedBallMembership hX1 hInrMvPolynomial hGDivisibility (le_trans hbig hAddLeX)
  exact ⟨AbcStatement.ht X, z, hAddLeX, hz⟩

theorem hunitInProof_3 (arithmeticAllDegreesForm : NumberFieldMvPolynomialCondition_46) (hU : NumberFieldFinrankCondition_237) (hL : NumberFieldAbcStatementCondition_5) : NumberFieldAbcStatementCondition_6 := by
  intro F _ _ r hr δ X R hAlgebraMapMemO hg hbig
  obtain ⟨hallImpl, hHunit_5, hunit, finsuppSingle_53⟩ := hU F r hr X R hAlgebraMapMemO hbig
  obtain ⟨hc, hm, hnc, hlo, hhi⟩ := hL F r hr δ X R hAlgebraMapMemO hg hbig
  exact ⟨arithmeticAllDegreesForm F r R, ⟨hc, hm⟩, hallImpl, hHunit_5, hunit, finsuppSingle_53, hnc, hlo, hhi⟩

theorem arithmeticInProof_326 (hR : NumberFieldMvPolynomialCondition_82) (hS : NumberFieldAbcStatementCondition_6) : RedData := by
  intro F _ _ r hr δ X hClosedBallMembership hX1 hInrMvPolynomial hg hbig
  obtain ⟨R, hAlgebraMapMemO⟩ := hR F r hr X hClosedBallMembership hX1 hInrMvPolynomial
  exact ⟨totalDegreeMul R, hS F r hr δ X R hAlgebraMapMemO hg hbig⟩

theorem hunitInProof (hunitInProof_8 : MaxDerivationCondition) (hMk : NumberFieldIdealCondition_8) (hunitInProof_7 : NumberFieldFinrankCondition_62) (hunitInProof_6 : CastRingHomSeparableCondition_2)
    (hSo : PairwiseCoprimeCondition) (hunitInProof_5 : NumberFieldLogCondition_8) (hHL : NumberFieldAlgebraMapCondition) (hPN : NumberFieldAbcStatementCondition_3) (hPCImpl : ArithmeticCondition_161) (arithmeticAllDegreesForm : NumberFieldMvPolynomialCondition_46)
    (coeffInProof_61 : BoundedDegreeCondition_14) (hBd : BoundedDegreeCondition_4) (hunitInProof_4 : ArithmeticConditionCondition_43) (hSp : ArithmeticConditionCondition_4) (hNUImpl : ArithmeticCondition_272)
    (hunitInProof_9 : ArithmeticConditionCondition_31) (hSU : FinrankCondition_9) (hSLImpl : FinrankCondition_11) : NumberFieldLmulCharpolyCondition arithmeticInProof_18 :=
  hderivLiftFinrank arithmeticOneBound (hBd (coeffInProof_61 hHL) hPN hPCImpl)
    (arithmeticInProof_326 (hunitInProof_9 (hunitInProof_4 hMk hunitInProof_7 hunitInProof_8) hunitInProof_6 (hSp hSo hMk hunitInProof_8) (hNUImpl hMk hunitInProof_8) hunitInProof_5) (hunitInProof_3 arithmeticAllDegreesForm (hSU hunitInProof_8) (hSLImpl hunitInProof_8)))

end Arithmetic.F
