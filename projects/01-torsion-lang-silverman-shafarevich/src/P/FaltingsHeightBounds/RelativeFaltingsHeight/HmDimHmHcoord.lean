module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.DvdDvd
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.HmDim
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.HgoodHcoord
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.HchartMeasurableSet
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.AevalAevalIdentity
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.AlgebraMapToAlgebra
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.Hconj
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.HcompAlgebraMap
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.MeasurableSetMeasurableSet
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.HnHsmul
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.AlgebraMapCoeff
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ToAlgebraAlgebraMap
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.HconeRingHom
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.RingHomMemKer2
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ArithmeticAbelianHeights
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.HshiftHimage
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.HshiftHgood
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.IsCompactIcc
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.IsUnitDet
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.MulPosHprop
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.OnePosENNReal
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.HmHcoord
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.HclosureHcomp
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.TopFormModel2
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.HformHgood
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.Hcone
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ExistsBasisCoord
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.NormZeroISupConstZero
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.HclosedHcone
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ExpExpNeZero
public import P.FaltingsHeightBounds.TopFormNormBounds.IsFractionRingEqOrNe
public import P.FaltingsHeightBounds.TopFormNormBounds.HformDifferentiable
public import P.FaltingsHeightBounds.HeightConjectureDefs.IntermediateFieldDifferentiable
public import P.FaltingsHeightBounds.TopFormNormBounds.MvPolynomialAlgebraMap
public import P.FaltingsHeightBounds.TopFormNormBounds.HquotCIdentity
public import P.FaltingsHeightBounds.TopFormNormBounds.CharZeroIntermediateField
public import P.FaltingsHeightBounds.TopFormNormBounds.HagreeEqOn
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.HcoordHcoeff
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.AlgebraMapCoord
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ArithmeticAbelianHeights2
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.HemptyEval
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.RingHomMemKer
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.EqZeroOrPosIsEmpty
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ERealNeTopOfLeNeTop
public import P.FaltingsHeightBounds.HeightBaseChange.AlgebraMapToAlgebra
public import P.FaltingsHeightBounds.HeightBaseChange.SumFiberwiseUniv
public import P.FaltingsHeightBounds.HeightBaseChange.HcoordHcoeff3
public import P.FaltingsHeightBounds.HeightBaseChange.HfHeightOneSpectrum
public import P.FaltingsHeightBounds.GaussValuationResidues.ToOverSpec
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.CoprimeIdentityMapOfInjective
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.CardinalMkComplex
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.EquivOfBijective
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.CIdentityOneIdentity
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.EquivReflApply

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

theorem hgoodHcoordHshiftHgood : MvPolynomialMatrixCondition_13 :=
  hgoodHcoord_2 isCompactIcc measurableSetMeasurableSet
    (hshiftHgood isUnitDet_13 expExpNeZero)
    aevalAevalIdentity_14 (hcoordHcoeff_4 hemptyEval)

theorem hquotCIdentity_3 : NumberFieldMvPolynomialCondition_63 :=
  hquotCIdentity hagreeEqOn intermediateFieldDifferentiable

theorem dvdDvdHclosedHcone_2
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → MatrixSiegelCondition_23 g M hM)
    (evalEvalInProof_14 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → CoprimeExpCondition g M hM)
    (hIn : ArithmeticAbelianHeightsCondition_22) (hClosureMembership : MatrixSiegelCondition_15) : MatrixSiegelCondition_72 :=
  dvdDvd_4 hNF evalEvalInProof_14 hIn hClosureMembership eqZeroOrPosIsEmpty
    ringHomMemKer coprimeIdentityMapOfInjective cardinalMkComplex equivOfBijective_4
    cIdentityOneIdentity isFractionRingEqOrNe isCompactIcc
    ringHomMemKer_2 hclosedHcone
    normZeroISupConstZero aevalAevalIdentity_14
    (arithmeticAbelianHeights_211 isCompactIcc measurableSetMeasurableSet
      isUnitDet_13 expExpNeZero hshiftHimage
      hchartMeasurableSet)
    onePosENNReal

theorem dvdDvd_2
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → MatrixSiegelCondition_23 g M hM)
    (evalEvalInProof_14 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → CoprimeExpCondition g M hM)
    (hIn : ArithmeticAbelianHeightsCondition_22) (hClosureMembership : MatrixSiegelCondition_15) (hNB : MatrixSiegelCondition_57)
    (evenIffTwoDvd_2 : MatrixSiegelCondition_40) : MatrixSiegelCondition_38 :=
  dvdDvd_9 (dvdDvdHclosedHcone_2 hNF evalEvalInProof_14 hIn hClosureMembership)
    (dvdDvd_7 hNB evenIffTwoDvd_2 eRealNeTopOfLeNeTop)

theorem dvdDvdHclosedHcone
    (evalEvalInProof_14 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → CoprimeExpCondition g M hM)
    (hIn : ArithmeticAbelianHeightsCondition_22) (hClosureMembership : MatrixSiegelCondition_15) : MatrixSiegelCondition_124 :=
  dvdDvd_6 evalEvalInProof_14 hIn hClosureMembership
    (hconeRingHom_2 eqZeroOrPosIsEmpty ringHomMemKer)
    coprimeIdentityMapOfInjective cardinalMkComplex equivOfBijective_4 cIdentityOneIdentity
    ringHomMemKer_2 hclosedHcone

theorem hformDifferentiableHquotCIdentity
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → MatrixSiegelCondition_23 g M hM)
    (hIn : ArithmeticAbelianHeightsCondition_22) : MatrixSiegelCondition_71 :=
  mulPosHprop (charZeroIntermediateField hformDifferentiable
    hquotCIdentity_3) hNF hIn cIdentityOneIdentity equivReflApply

theorem hconeHformDifferentiable
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → MatrixSiegelCondition_23 g M hM)
    (evalEvalInProof_14 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → CoprimeExpCondition g M hM)
    (hIn : ArithmeticAbelianHeightsCondition_22) (hClosureMembership : MatrixSiegelCondition_15) (hNB : MatrixSiegelCondition_57)
    (evenIffTwoDvd_2 : MatrixSiegelCondition_40) (flatAlgebraMap : NumberFieldTopFormModelCondition_7) : MatrixSiegelCondition_137 :=
  topFormModel_4 (hformDifferentiableHquotCIdentity hNF hIn) hNB evenIffTwoDvd_2 flatAlgebraMap
    (hconeInProof (dvdDvdHclosedHcone evalEvalInProof_14 hIn hClosureMembership) hformDifferentiable
      mvPolynomialAlgebraMap hquotCIdentity_3 ringHomMemKer
      hgoodHcoordHshiftHgood)
    algebraMapCoeff_3 arithmeticAbelianHeights_137 algebraMapCoord

theorem dimPositiviDvdDvd
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → MatrixSiegelCondition_23 g M hM)
    (evalEvalInProof_14 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → CoprimeExpCondition g M hM)
    (hIn : ArithmeticAbelianHeightsCondition_22) (hClosureMembership : MatrixSiegelCondition_15) (hNB : MatrixSiegelCondition_57)
    (evenIffTwoDvd_2 : MatrixSiegelCondition_40) (flatAlgebraMap : NumberFieldTopFormModelCondition_7) (hLF : IntermediateFieldAlgebraicClosure_3)
    (eReal_10 : IntermediateFieldAlgebraicClosure_4) (hMem_2 : IntermediateFieldAlgebraicClosure_5) :
    IntermediateFieldAlgebraicClosure_7 :=
  dimPositivi hLF eReal_10 hMem_2 (dvdDvd_2 hNF evalEvalInProof_14 hIn hClosureMembership hNB evenIffTwoDvd_2)
    (hconeHformDifferentiable hNF evalEvalInProof_14 hIn hClosureMembership hNB evenIffTwoDvd_2 flatAlgebraMap) (hformDifferentiableHquotCIdentity hNF hIn)
    (hformHgood_2 (dvdDvdHclosedHcone evalEvalInProof_14 hIn hClosureMembership)
      hformDifferentiable mvPolynomialAlgebraMap hquotCIdentity_3
      ringHomMemKer hgoodHcoordHshiftHgood)
    (hclosureHcomp algebraMapToAlgebra
      (hconjInProof algebraMapToAlgebra_3 hcompAlgebraMap)
      arithmeticAbelianHeights_129 existsBasisCoord_2 hnHsmul)
    toAlgebraAlgebraMap_3
    (hmHcoord hcoordHcoeff
      hfHeightOneSpectrum sumFiberwiseUniv)
    toOverSpec

theorem hmDimHmHcoord
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → MatrixSiegelCondition_23 g M hM)
    (evalEvalInProof_14 : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → CoprimeExpCondition g M hM)
    (hIn : ArithmeticAbelianHeightsCondition_22) (hClosureMembership : MatrixSiegelCondition_15) (hNB : MatrixSiegelCondition_57)
    (evenIffTwoDvd_2 : MatrixSiegelCondition_40) (flatAlgebraMap : NumberFieldTopFormModelCondition_7) (hLF : IntermediateFieldAlgebraicClosure_3)
    (eReal_10 : IntermediateFieldAlgebraicClosure_4) (hMem_2 : IntermediateFieldAlgebraicClosure_5) :
    IntermediateFieldAlgebraicClosure_6 :=
  hmDim hLF eReal_10 hMem_2 (hconeHformDifferentiable hNF evalEvalInProof_14 hIn hClosureMembership hNB evenIffTwoDvd_2 flatAlgebraMap)
    algebraMapToAlgebra
    (hmHcoord hcoordHcoeff
      hfHeightOneSpectrum sumFiberwiseUniv)
    toOverSpec

end Arithmetic.AbelianHeights
