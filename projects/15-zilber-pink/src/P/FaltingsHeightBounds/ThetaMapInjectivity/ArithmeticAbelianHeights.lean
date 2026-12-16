module
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition2

@[expose] public section

namespace Arithmetic.AbelianHeights

theorem eqZeroOrPosLeOfDvd (hAn : MatrixSiegelCondition) (reflInProof_12 : AnalyticOnNhdUnivCondition)
    (leOfDvd_3 : ArithmeticAbelianHeightsCondition_186) (leOfDvd_6 : ArithmeticAbelianHeightsCondition_204)
    (hQP : MatrixIsSymmCondition) (reflInProof_13 : MatrixSiegelCondition_7) (frameInProof_98 : MatrixSiegelCondition_25)
    (ihxInProof_3 : NumberFieldIdealCondition_13) (hEqImpl : IdealMvPolynomialCondition_29) (leOfDvd_7 : ArithmeticAbelianHeightsCondition_184)
    (leOfDvd_2 : ArithmeticAbelianHeightsCondition_121) (g M : ℕ) (hM : 0 < M) (h2 : 2 ∣ M) :
    MatrixSiegelCondition_123 g M hM := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact leOfDvd_2 M hM
  · exact leOfDvd_7 hAn reflInProof_12 (leOfDvd_3 hAn) (leOfDvd_6 hAn hQP reflInProof_13 frameInProof_98) ihxInProof_3 hEqImpl g M hM hg
      (Nat.le_of_dvd hM h2) h2

theorem twoPos_4 (hAn : MatrixSiegelCondition) (reflInProof_12 : AnalyticOnNhdUnivCondition)
    (leOfDvd_3 : ArithmeticAbelianHeightsCondition_186) (leOfDvd_6 : ArithmeticAbelianHeightsCondition_204)
    (hQP : MatrixIsSymmCondition) (reflInProof_13 : MatrixSiegelCondition_7) (frameInProof_98 : MatrixSiegelCondition_25)
    (ihxInProof_3 : NumberFieldIdealCondition_13) (hEqImpl : IdealMvPolynomialCondition_29) (leOfDvd_7 : ArithmeticAbelianHeightsCondition_184)
    (leOfDvd_2 : ArithmeticAbelianHeightsCondition_121) (hRI : ArithmeticAbelianHeightsCondition_154)
    (coreInProof_100 : ArithmeticAbelianHeightsCondition_17) : MatrixSiegelCondition_31 :=
  hRI (fun _ => ⟨2, two_pos, fun M hM hdivImpl =>
    eqZeroOrPosLeOfDvd hAn reflInProof_12 leOfDvd_3 leOfDvd_6 hQP reflInProof_13 frameInProof_98 ihxInProof_3 hEqImpl leOfDvd_7 leOfDvd_2
      _ M hM hdivImpl⟩) coreInProof_100

theorem arithmeticAbelianHeights_164 (hAn : MatrixSiegelCondition) (reflInProof_12 : AnalyticOnNhdUnivCondition)
    (leOfDvd_3 : ArithmeticAbelianHeightsCondition_186) (leOfDvd_6 : ArithmeticAbelianHeightsCondition_204)
    (hQP : MatrixIsSymmCondition) (reflInProof_13 : MatrixSiegelCondition_7) (frameInProof_98 : MatrixSiegelCondition_25)
    (ihxInProof_3 : NumberFieldIdealCondition_13) (hEqImpl : IdealMvPolynomialCondition_29) (leOfDvd_7 : ArithmeticAbelianHeightsCondition_184)
    (leOfDvd_2 : ArithmeticAbelianHeightsCondition_121) (leOfDvd_4 : ArithmeticAbelianHeightsCondition_129)
    (leOfDvd_5 : ArithmeticAbelianHeightsCondition_176) (g M : ℕ) (hM : 0 < M) (h2 : 2 ∣ M) :
    MatrixSiegelCondition_10 g M hM :=
  leOfDvd_4 hAn reflInProof_12 g M hM
    (eqZeroOrPosLeOfDvd hAn reflInProof_12 leOfDvd_3 leOfDvd_6 hQP reflInProof_13 frameInProof_98 ihxInProof_3 hEqImpl leOfDvd_7 leOfDvd_2
      g M hM h2)
    (leOfDvd_5 (leOfDvd_3 hAn) g M hM)

end Arithmetic.AbelianHeights
