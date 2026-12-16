module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.HdescHtwist
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition5
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition4
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeights5
public import P.FaltingsHeightBounds.SiegelReduction.MaxDvdTrans2
public import P.FaltingsHeightBounds.SiegelReduction.LtOfLtOfLeSuccPos
public import P.FaltingsHeightBounds.SiegelReduction.SumBoundCard2
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeights
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.CastToBlocks
public import P.FaltingsHeightBounds.SiegelReduction.MinLtMin
public import P.FaltingsHeightBounds.SiegelReduction.TupleSortSucc
public import P.FaltingsHeightBounds.SiegelReduction.EqZeroOrPosOneMem
public import P.FaltingsHeightBounds.ThetaMapInjectivity.AnalyticOnNhdConst
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeights2
public import P.FaltingsHeightBounds.ThetaMapInjectivity.HpropExpIdentity
public import P.FaltingsHeightBounds.ThetaMapInjectivity.CexpIdentityTsumMulLeft
public import P.FaltingsHeightBounds.ThetaMapInjectivity.DifferentiableGt
public import P.FaltingsHeightBounds.ThetaMapInjectivity.FderivFderivIdentity
public import P.FaltingsHeightBounds.ThetaMapInjectivity.HpropHM

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

theorem selUnivHprime
    (hdescInProof_13 : ArithmeticAbelianHeightsCondition_64) (hdescInProof_12 : ArithmeticAbelianHeightsCondition_84)
    (hdescInProof_17 : ArithmeticAbelianHeightsCondition_87) (hdescInProof_15 : ArithmeticAbelianHeightsCondition_58)
    (hdescInProof_16 : ArithmeticAbelianHeightsCondition_66) (hdescInProof_11 : ArithmeticAbelianHeightsCondition_76)
    (hdescInProof_10 : ArithmeticAbelianHeightsCondition_77) (hdescInProof_9 : ArithmeticAbelianHeightsCondition_52)
    (hdescInProof_8 : ArithmeticAbelianHeightsCondition_57) (hdescInProof_14 : ArithmeticAbelianHeightsCondition_86)
    (argumentInProof_34 : ArithmeticAbelianHeightsCondition_78) (hBD : MvPolynomialIsWeightedHomogeneous) (distCone : MatrixSiegelCondition_25)
    (argumentInProof_3 : MatrixSiegelCondition_49) (argumentInProof_29 : MatrixSiegelCondition_9) (argumentInProof_30 : MatrixSiegelCondition_13)
    (hdescInProof_2 : MatrixSiegelCondition_3) (argumentInProof_36 : MatrixSiegelCondition_7)
    (argumentInProof_47 : MatrixMvPolynomialCondition_13) (hdescInProof_6 : ArithmeticAbelianHeightsCondition_17)
    (naturalInProof_73 : ArithmeticAbelianHeightsCondition_31) :
    ArithmeticAbelianHeightsCondition_21 := by
  have hdescInProof_7 : ZeroLocusEvalCondition := matrixSiegelHdiffHbound (argumentInProof_34 hBD)
  have hχ : MatrixSiegelCondition_2 := selUniv
  have matrixInProof_959 : MatrixSiegelCondition_16 := arithmeticAbelianHeights_86
  have dependsOnInProof_16 : MatrixSiegelCondition_59 := maxDvdTrans castToBlocks_2
    (minLtMin_2 castToBlocks_2 tupleSortSucc
      eqZeroOrPosOneMem) arithmeticAbelianHeights_17 sumBoundCard
    ltOfLtOfLeSuccPos
  have hprime : MatrixSiegelCondition_19 := analyticOnNhdConst lamLamBound
  have hdescInProof_5 : MatrixSiegelCondition_24 := arithmeticAbelianHeights_36 lamLamBound
    cexpIdentityTsumMulLeft argumentInProof_36 distCone
  have hHpropHMIdentity : MatrixSiegelCondition_18 := hpropHM argumentInProof_29 hdescInProof_2
  have submoduleMatrix_8 : MatrixSiegelCondition_80 := hdescInProof_13 hdescInProof_2
  have hAevalEqDerivation : MatrixSiegelCondition_109 := hdescInProof_12 differentiableGt_2 hdescInProof_2 argumentInProof_29
    cexpIdentityTsumMulLeft fderivFderivIdentity
  have hJ2 : MatrixSiegelCondition_51 := hdescInProof_17 cexpIdentityTsumMulLeft hdescInProof_2 hAevalEqDerivation
  have hE2Impl : MatrixSiegelCondition_145 := hdescInProof_15 argumentInProof_47 hdescInProof_2 argumentInProof_3
  have hN2 : MatrixSiegelCondition_103 := hdescInProof_16 hpropExpIdentity hE2Impl argumentInProof_30 argumentInProof_29 hJ2
  have hValuationIff : MatrixSiegelCondition_39 := hdescInProof_11 hN2 hcongEqZeroOrPos submoduleMatrix_8
  have hU : ∀ g : ℕ, MatrixIsSymmCondition_3 g := hsuppSupport summableMFourier
  obtain ⟨hdesc, htwist⟩ := hcompLt hcompHuniq_2
    hcompHuniq hmonoEvalGt hsuppSupport
    injectiveMapInjective memVanishingIdealIffInsert
    (fun g M => maxUniv (g := g) (M := M)) keyProdGt
    summableMFourier (fun g M => subsetToSubtype (g := g) (M := M))
    submoduleSpanInProof_2 mapDomainEquiv mvPolynomialInductionOn_3
  have hconj : ArithmeticAbelianHeightsCondition_38 := by
    intro g
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · exact ⟨1, one_pos, fun M hM _ => oneIdentityMulOne M hM⟩
    obtain ⟨M₁, hM₁, h₁⟩ := hdescInProof_14 hdescInProof_7 hχ oneIdentityKey hdescInProof_2 hValuationIff
      cIdentityOneIdentity g
    refine ⟨2 * M₁, by positivity, fun M hM hdvd => ?_⟩
    have h2InProof_3 : 2 ∣ M := Dvd.dvd.trans ⟨M₁, rfl⟩ hdvd
    have h2 : 2 ≤ M := Nat.le_of_dvd hM h2InProof_3
    exact hprimeExp expPolynomial hprime hdescInProof_5
      existsOfLtLtOfLeOfNe algebraicIndependentIffAeval g M hM hg h2 h2InProof_3
      (h₁ M hM (Dvd.dvd.trans ⟨2, by ring⟩ hdvd)
        (hspanSubmodule subfieldCondition g M hM (hdesc g M)
          (htwist g M hM)))
  have hHdesc_2 : MatrixSymplecticGroupCondition_2 := hdescInProof_8 hHpropHMIdentity hdescInProof_2
  have hHdesc_4 : MatrixSymplecticGroupCondition_6 := hLHSInProof hHdesc_2
    (hFHcong
      (hVHcong dvdReflTwoPos matrixSiegelMatrix))
  have lcmPos_2 : MatrixSiegelCondition_44 := hdescInProof_10 hN2 hcongEqZeroOrPos submoduleMatrix_8
    hdescInProof_2 hHpropHMIdentity (hLHN hHdesc_2 hHdesc_4)
  have hHdesc_5 : MatrixSiegelCondition_64 := mulPosDvdTrans_2
    continuousOnMatrix
    (dvdTransDvdMulRight continuousOnMatrix
      hcongEqZeroOrPos hdescInProof_2)
    (hdescInProof_9 hN2 hHpropHMIdentity hcongMatrix_2 submoduleMatrix_8)
  have hHdesc_6 : ContinuousOnMatrixSiegelCondition :=
    himageDvdTrans lcmPos_2 sumBoundCard hdescInProof_7 hHdesc_5
  have hHdesc_3 : MatrixSiegelCondition_63 := dvdMulRightMulRight hχ
    matrixSiegel_4 (mulPosDvdMulRight matrixInProof_959 dependsOnInProof_16 sumBoundCard)
    (mulPosDvdTrans hdescInProof_7 hχ hHdesc_5)
    (hcovNhds isPrimeGinj
      coordSep coordEval hpresContinuousOn
      filterUpwardsMvPolynomial
      (hpresInlInr hpresMvPolynomial
        (coordInProof_7 aeIffMeasureMonoNull
          coordFiniteMinimalPrimesOfIs))
      isEmptyOrNonemptyFilter hstrictHasStrictFDerivAt)
  have hHdesc_7 : MatrixSiegelCondition_88 := expIdentityHdesc
    hdescHA lcmLcmPos naturalInProof_73 lcmPos_2 hHdesc_6 hHdesc_3
    (hpresHcont
      (hbaseLogDistinct arithmeticAbelianHeights_30))
    hpresIrreducible matrixSiegel_4 arithmeticAbelianHeights_39
    lamLamBound polynomialClosureMono hχ
    (fun g M => huniqSubfieldHuniq (matrixSupport (g := g) (M := M))
      (subsetOfFinite g M) (hU g))
  have hHdesc : ∀ (g M : ℕ) (hM : 0 < M), CoprimeMvPolynomialCondition_2 g M hM := fun g M hM =>
    mvPolynomialEvalIdentity g M hM
      (huniqMapZero g M hM (matrixSupport (g := g) (M := M))
        (subsetOfFinite g M) (hU g) (matrixSupport_2 g M hM))
  have hN := fIdentityMulPos hHdesc_7 hHdesc
    (aevalIdentityAeval_3 rangeIntermediateField)
    (hcoordHcoeff_2 (notExistsNotNot lamLamBound arithmeticAbelianHeights_11)
      matrixElim_7 lamLamBound)
    (hconeInfinite hdescInProof_5) hdescInProof_6 arithmeticAbelianHeights_39 fieldRangeSubfield
    coprimeIdentityMapOfInjective cardinalMkComplex dependsOnInProof_16 hχ cIdentityOneIdentity
  have hB := hUDvdLt hbaseHform hsmulExteriorPower
    unfoldSmulSum existsBasisCoord arithmeticAbelianHeights_87
    hconeReduceDIte coneDifferentiable differentiableOnUnivDifferentiable_2 hχ
    (valuePos_78 naturalInProof_73)
  exact hconjDvd hreflRingHom coprimeIdentityMapOfInjective
    equivOfBijective_4 cIdentityOneIdentity equivReflApply
    fIdentityHconj cardinalMkComplex hconj hN hB

end Arithmetic.AbelianHeights
