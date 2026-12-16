module
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ExistsMatrixCondition
public import P.FaltingsHeightBounds.ThetaMapInjectivity.NeZeroOfNatCondition
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeights
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition8
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition9
public import P.FaltingsHeightBounds.ThetaAffineCharts.LamLamBound
public import P.FaltingsHeightBounds.ThetaAffineCharts.ArithmeticAbelianHeights
public import P.FaltingsHeightBounds.ThetaMapInjectivity.HcompMvPolynomial
public import P.FaltingsHeightBounds.ThetaMapInjectivity.HpropHcong2
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeights3
public import P.FaltingsHeightBounds.ThetaMapInjectivity.DivSelf2
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ToAlgebraAlgebraMap
public import P.FaltingsHeightBounds.ThetaMapInjectivity.HformHcong
public import P.FaltingsHeightBounds.ThetaMapInjectivity.MatrixCondition
public import P.FaltingsHeightBounds.ThetaMapInjectivity.HspanRingHom
public import P.FaltingsHeightBounds.ThetaMapInjectivity.IsTorsionFreeIsTorsionFreeIff
public import P.FaltingsHeightBounds.ThetaMapInjectivity.FderivFderivIdentity
public import P.FaltingsHeightBounds.ThetaMapInjectivity.TwoPosHc
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ExistsOfLtLtOfLeOfNe
public import P.FaltingsHeightBounds.ThetaMapInjectivity.CastLEModEqOfLt
public import P.FaltingsHeightBounds.ThetaMapInjectivity.HconeRingHom
public import P.FaltingsHeightBounds.ThetaMapInjectivity.IntermediateFieldImp
public import P.FaltingsHeightBounds.ThetaMapInjectivity.MulIdentity
public import P.FaltingsHeightBounds.ThetaMapInjectivity.MatrixToBlocksFromBlocks
public import P.FaltingsHeightBounds.ThetaMapInjectivity.CastToBlocks
public import P.FaltingsHeightBounds.ThetaMapInjectivity.MatrixCast
public import P.FaltingsHeightBounds.ThetaMapInjectivity.SiegelEqZeroOrPos
public import P.FaltingsHeightBounds.ThetaMapInjectivity.LamLamBound
public import P.FaltingsHeightBounds.ThetaMapInjectivity.HpropInlInr
public import P.FaltingsHeightBounds.ThetaMapInjectivity.HprimeHcone
public import P.FaltingsHeightBounds.ThetaMapInjectivity.DifferentiableGt
public import P.FaltingsHeightBounds.ThetaMapInjectivity.CexpIdentityTsumMulLeft
public import P.FaltingsHeightBounds.ThetaMapInjectivity.DvdIntroLeft
public import P.FaltingsHeightBounds.ThetaMapInjectivity.DifferentiableDifferentiableId
public import P.FaltingsHeightBounds.ThetaMapInjectivity.AnalyticOnNhdConst
public import P.FaltingsHeightBounds.ThetaMapInjectivity.HpropInlInr2
public import P.FaltingsHeightBounds.ThetaMapInjectivity.InlInrPosOfNeZero
public import P.FaltingsHeightBounds.ThetaMapInjectivity.HpropExpIdentity
public import P.FaltingsHeightBounds.ThetaMapInjectivity.HdenseHprop
public import P.FaltingsHeightBounds.ThetaAffineCharts.LcmLcmPos
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeights2
public import P.FaltingsHeightBounds.ThetaMapInjectivity.HconeOneIdentity
public import P.FaltingsHeightBounds.ThetaMapInjectivity.MvPolynomialSubmodule

@[expose] public section

namespace Arithmetic.AbelianHeights

open Matrix MvPolynomial

theorem hDense_2
    (dvdTrans_10 : MatrixSymplecticGroupCondition_8) (hMul : MatrixSymplecticGroupCondition_9) (onePointData : MatrixSymplecticGroupCondition_10)
    (matrixCondition_93 : MatrixCondition_36) (isWeightedHomogeneous_33 : MatrixIsSymmCondition_8)
    (leOfDvd_3 : ArithmeticAbelianHeightsCondition_104) (hQP : MatrixIsSymmCondition) (hB : MatrixIsSymmCondition_2)
    (dvdTrans_15 : ArithmeticAbelianHeightsCondition_131) (dvdTrans_8 : ArithmeticAbelianHeightsCondition_313) (dvdTrans_12 : ArithmeticAbelianHeightsCondition_173)
    (haffine : MatrixSiegelCondition_32) (dvdTrans_16 : ArithmeticAbelianHeightsCondition_159)
    (dvdTrans_7 : ArithmeticAbelianHeightsCondition_196) (dvdTrans_3 : MatrixSiegelCondition_122)
    (dvdTrans_9 : MatrixSiegelCondition_99) (dvdTrans_14 : ArithmeticAbelianHeightsCondition_180)
    (dvdTrans_17 : ArithmeticAbelianHeightsCondition_94) (leMaxRight : MatrixSiegelCondition_117) (hOne : MatrixMatrixCondition_10)
    (dvdTrans_13 : NeZeroOfNatCondition) (reflInProof_9 : MatrixSiegelCondition_12) (hInj : MatrixSiegelCondition_17)
    (reflInProof_13 : MatrixSiegelCondition_114) (hDense : MatrixMvPolynomialCondition_36) (argumentInProof_3 : MatrixSiegelCondition_97)
    (dvdTrans_2 : MatrixSymplecticGroupCondition_17) (dvdTrans_11 : IdealMvPolynomialCondition_62)
    (dvdTrans_5 : HaveINeZeroCondition_2) : HaveINeZeroCondition := by
  have hE := dvdTrans_15 hDense reflInProof_9 argumentInProof_3
  have liftInProof_39 := dvdTrans_8 hInj reflInProof_13 reflInProof_9
  have hdescInProof_3 := dvdTrans_12 hQP hInj
  have hJImpl := dvdTrans_16 hQP reflInProof_9 (dvdTrans_7 dvdTrans_3 reflInProof_9 hInj hQP dvdTrans_9)
  have hS := dvdTrans_17 dvdTrans_2 (dvdTrans_14 reflInProof_9)
  have ihxInProof := leOfDvd_3 isWeightedHomogeneous_33
  intro g hg
  obtain ⟨M₁, hM₁, hsep⟩ := existsMatrixIdentityHaffine hB hE liftInProof_39 hdescInProof_3 haffine hInj hJImpl hS g
  obtain ⟨M₂, hM₂, hcong⟩ :=
    existsMatrixCondition_2 hB hE liftInProof_39 hdescInProof_3 haffine hInj hJImpl dvdTrans_10 hMul hOne leMaxRight g
  obtain ⟨M₃, hComputable, h4, circleMapInProof_4⟩ := dvdTrans_5 g hg
  refine ⟨M₁ * M₂ * M₃, by positivity, dvd_mul_of_dvd_right h4 (M₁ * M₂),
    fun M hM hdivImpl => ⟨?_, ?_, ?_⟩⟩
  · exact hsep M hM (dvd_trans ⟨M₂ * M₃, by ring⟩ hdivImpl)
  · exact hcongLeRfl g M hMul onePointData matrixCondition_93
      (hcong M hM (dvd_trans ⟨M₁ * M₃, by ring⟩ hdivImpl))
  · have : NeZero M := ⟨hM.ne'⟩
    have h3 : M₃ ∣ M := dvd_trans ⟨M₁ * M₂, by ring⟩ hdivImpl
    refine ⟨?_, fun s hs => dvdTrans_11 _ (idealMvPolynomial_15 g M) _ (ihxInProof g M) (circleMapInProof_4 M hM h3 s hs)⟩
    choose u hu hnot using dvdTrans_13 g M (dvd_trans h4 h3)
    refine ⟨u, fun v j => hu v j, fun hmem => ?_⟩
    obtain ⟨v, -, hvImpl⟩ := (ihxInProof g M).prod_mem_iff.mp hmem
    exact hnot v hvImpl

theorem hDenseMulIdentity (reflInProof_9 : MatrixSiegelCondition_12) (hInj : MatrixSiegelCondition_17)
    (reflInProof_13 : MatrixSiegelCondition_114) (hDense : MatrixMvPolynomialCondition_36) (argumentInProof_3 : MatrixSiegelCondition_97)
    (dvdTrans_8 : ArithmeticAbelianHeightsCondition_313) (dvdTrans_2 : MatrixSymplecticGroupCondition_17)
    (dvdTrans_11 : IdealMvPolynomialCondition_62) (dvdTrans_5 : HaveINeZeroCondition_2) : HaveINeZeroCondition :=
  hDense_2 castToBlocks_3 mulIdentity_145
    matrixCast_3 matrixCondition_23 lamLamBound_3
    mvPolynomialSubmodule_7 cexpIdentityTsumMulLeft hpropExpIdentity
    hdenseHprop dvdTrans_8 hpropInlInr_2 differentiableDifferentiableId
    hpropHcong_2 hpropInlInr differentiableGt_2
    fderivFderivIdentity inlInrPosOfNeZero hformHcong
    siegelEqZeroOrPos matrixToBlocksFromBlocks castLEModEqOfLt reflInProof_9 hInj reflInProof_13 hDense
    argumentInProof_3 dvdTrans_2 dvdTrans_11 dvdTrans_5

theorem arithmeticAbelianHeights_353 : IsPrimeCondition_5 :=
  mvPolynomialSubmodule_7 lamLamBound_3

theorem arithmeticAbelianHeights_332 : IsDomainIsIntegrallyClosedCondition_5 :=
  hspanRingHom isTorsionFreeIsTorsionFreeIff

theorem arithmeticAbelianHeights_338 (reflInProof_13 : MatrixSiegelCondition_7) (frameInProof_98 : MatrixSiegelCondition_25)
    (g M : ℕ) (hM : 0 < M) (h2 : 2 ∣ M) : MatrixSiegelCondition_123 g M hM :=
  eqZeroOrPosLeOfDvd lamLamBound arithmeticAbelianHeights_11
    analyticOnNhdConst arithmeticAbelianHeights_36 cexpIdentityTsumMulLeft reflInProof_13
    frameInProof_98 hcompMvPolynomial existsOfLtLtOfLeOfNe hconeRingHom
    intermediateFieldImp g M hM h2

theorem hprimeHcone_2 (reflInProof_13 : MatrixSiegelCondition_7) (frameInProof_98 : MatrixSiegelCondition_25)
    (g M : ℕ) (hM : 0 < M) (h2 : 2 ∣ M) : MatrixSiegelCondition_10 g M hM :=
  arithmeticAbelianHeights_164 lamLamBound arithmeticAbelianHeights_11
    analyticOnNhdConst arithmeticAbelianHeights_36 cexpIdentityTsumMulLeft reflInProof_13
    frameInProof_98 hcompMvPolynomial existsOfLtLtOfLeOfNe hconeRingHom
    intermediateFieldImp hconeOneIdentity hprimeHcone
    g M hM h2

theorem factorialUnfold
    (naturalInProof_50 : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → CoprimeExpCondition g M hM)
    (dvdTrans_6 : MatrixSiegelCondition_152) (reflInProof_9 : MatrixSiegelCondition_12) (hInj : MatrixSiegelCondition_17)
    (reflInProof_13 : MatrixSiegelCondition_114) (hDense : MatrixMvPolynomialCondition_36) (argumentInProof_3 : MatrixSiegelCondition_97)
    (dvdTrans_8 : ArithmeticAbelianHeightsCondition_313) (dvdTrans_2 : MatrixSymplecticGroupCondition_17) :
    ArithmeticAbelianHeightsCondition_17 :=
  dvdInProof_2 (twoPosHc (inlInrPosOfNeZero reflInProof_9))
    naturalInProof_50
    (fun g => existsMatrixIdentityHaffine hpropExpIdentity
      (hdenseHprop hDense reflInProof_9 argumentInProof_3) (dvdTrans_8 hInj reflInProof_13 reflInProof_9)
      (hpropInlInr_2 cexpIdentityTsumMulLeft hInj) differentiableDifferentiableId hInj
      (hpropHcong_2 cexpIdentityTsumMulLeft reflInProof_9
        (hpropInlInr differentiableGt_2 reflInProof_9 hInj
          cexpIdentityTsumMulLeft fderivFderivIdentity))
      (hformHcong dvdTrans_2 (inlInrPosOfNeZero reflInProof_9)) g)
    dvdTrans_6 (arithmeticAbelianHeights_215 toAlgebraAlgebraMap_7)

theorem twoPos (reflInProof_13 : MatrixSiegelCondition_7) (frameInProof_98 : MatrixSiegelCondition_25)
    (coreInProof_100 : ArithmeticAbelianHeightsCondition_17) : MatrixSiegelCondition_31 :=
  twoPos_4 lamLamBound arithmeticAbelianHeights_11
    analyticOnNhdConst arithmeticAbelianHeights_36 cexpIdentityTsumMulLeft reflInProof_13
    frameInProof_98 hcompMvPolynomial existsOfLtLtOfLeOfNe hconeRingHom
    intermediateFieldImp lcmLcmPos_5 coreInProof_100

theorem divSelf_2
    (h : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      MatrixSiegelCondition_148 g M hM ∧ MatrixSiegelCondition_159 g M hM) : MatrixSiegelCondition_30 :=
  divSelf h

end Arithmetic.AbelianHeights
