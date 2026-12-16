module
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ResidueField
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ElimGt
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.LocalResolutionDataIdealInclusionLe
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubmoduleBound
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ZModMatrix
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.DistLePow4
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ExpIdentityBound2
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.PowBound4
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ArtinLSeriesLocalResolutionData
public import P.RationalPointApproximation.StepIntegrals.IntegralIdentityEqBoundedDegree
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.MLeNIsGaloisTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem residueFieldLeCommuteIdentity (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, (F.M : ℝ) ≤ E.Z ^ κ → ∀ j : Fin F.M,
      E.S.b (spanUniv_25 F (supportEqAlgebraMap F j)) (E.mLeN_2 (residueFieldInProof F (supportEqAlgebraMap F j))) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.Y (F.commuteIdentity j) := by
  intro κ k
  obtain ⟨cF, hF⟩ := ArtinLSeries.LocalResolutionData.OneLeDivIffIsGaloisTheory.existsLocalResolutionData (L := L)
  obtain ⟨cW, hW⟩ := ArtinLSeries.LocalResolutionData.OneLeDivIffIsGaloisTheory.submoduleBound_49 (L := L)
  obtain ⟨cN, hN⟩ := ArtinLSeries.LocalResolutionData.NeZeroMeasureTheoryTheory.PowLePowIffLeftInvNonnegTheory.powBoundInProof_168 (L := L)
  obtain ⟨subalgebraMatrixOfReal, hOneLeMul_5⟩ := ArtinLSeries.LocalResolutionData.OfPredFalseMeasureRealEmptyTheory.MeasurableSetNNRealTheory.powBoundInProof_97 (L := L) (k + κ + 7)
  refine ⟨max (max (max cF cW) (max cN subalgebraMatrixOfReal)) 1, ?_⟩
  intro E hE F hM j
  obtain ⟨hHts, hMonoInProof_6, hHX_6, hfsImpl, hfc⟩ := hF E (hE.mono (by omega)) F
  have hInrGt_2 := hW E (hE.mono (by omega)) F j
  have hε := hOneLeMul_5 E (hE.mono (by omega))
  have hc1 : 1 ≤ E.matrixInProof_11 := le_trans (by omega) hE.1
  have hLamEqLogBound_2 : lamInProof E.w E.sc E.matrixInProof_11 E.B F.m F.y := ⟨hHts.1, hHts.2.1, E.g, E.logBound, E.hMulLeB, hHts.2.2.2.1⟩
  have hLamEqLogBound : lamInProof E.w E.sc E.matrixInProof_11 E.B F.m F.polynomialMvPolynomial := ⟨hHX_6.1, hHX_6.2.1, E.g, E.logBound, E.hMulLeB, hHX_6.2.2.2.1⟩
  have existsSubalgebraIsAlgebraic : lamInProof E.w E.sc E.matrixInProof_11 E.B F.m F.s := ⟨hfsImpl.1, hfsImpl.2.1, E.g, E.logBound, E.hMulLeB, hfsImpl.2.2.2.1⟩
  have hUX : IsUniformLocal F.X := submoduleSubmoduleHA (E' := fun ω k => F.elimInProof_4 k ω) F.valuationIdentity_2
  have hElimIdentity_32 : IsUniformLocal (fun ω k => F.elimInProof_4 k ω) := submoduleHASubmodule (E := F.X) (E' := fun ω k => F.elimInProof_4 k ω) F.valuationIdentity_2
  have hElimEqBy_5 : ∀ i : Fin F.M, IsUniformLocal (F.elimInProof_4 i) := by
    intro i
    have hs : Function.Surjective (Pi.evalAddMonoidHom (fun _ : Fin F.M => expIdentity E.w.D F.q₁) i) :=
      fun y => ⟨fun _ => y, rfl⟩
    exact IsUniformLocal.comp hElimIdentity_32 (cardEqFintypeCardCardSubtype _ hs)
  have hEvalAddMonoidHomIdentity : IsUniformLocal (pairVariables F.X (F.elimInProof_4 j)) := by
    have hs : Function.Surjective ((AddMonoidHom.fst (expIdentity E.w.D F.q) (Fin F.M → expIdentity E.w.D F.q₁)).prod
        ((Pi.evalAddMonoidHom (fun _ : Fin F.M => expIdentity E.w.D F.q₁) j).comp (AddMonoidHom.snd _ _))) :=
      fun y => ⟨(y.1, fun _ => y.2), rfl⟩
    exact IsUniformLocal.comp F.valuationIdentity_2 (cardEqFintypeCardCardSubtype _ hs)
  have hAlgebraMapIdentity_10 : IsUniformLocal (supportEqAlgebraMap F j) := submoduleSubmoduleHA (E' := fun ω k => F.elimInProof_4 k ω) (elimGt_17 F j)
  have hArtinLSeriesIdentity_12 := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.distLePow_2 E.ℛ (a := F.y) (a' := F.y) hc1 hLamEqLogBound_2 hLamEqLogBound_2 (fun _ _ _ => le_rfl)
    hHts.2.2.2.2 hMonoInProof_6.2.2.2.2 hHts.2.2.2.2 hEvalAddMonoidHomIdentity hAlgebraMapIdentity_10 1 (Or.inl rfl) hInrGt_2
  have hArtinLSeriesIdentity_9 := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.distLePow_2 E.ℛ (a := F.polynomialMvPolynomial) (a' := F.s) hc1 hLamEqLogBound existsSubalgebraIsAlgebraic
    (ArtinLSeries.LocalResolutionData.OneLeDivIffIsGaloisTheory.localResolutionDataIdealInclusionLe F)
    hHX_6.2.2.2.2 hfsImpl.2.2.2.2 hHX_6.2.2.2.2 hEvalAddMonoidHomIdentity hAlgebraMapIdentity_10 1 (Or.inl rfl) hInrGt_2
  have cardInProof_8 := ArtinLSeries.LocalResolutionData.OneLeDivIffIsGaloisTheory.spanEqElim F hHts hMonoInProof_6 F.X F.valuationIdentity_2 j
  have hArtinLSeriesIdentity_23 := ArtinLSeries.LocalResolutionData.OneLeDivIffIsGaloisTheory.spanEqElim F hHts hMonoInProof_6 (supportEqAlgebraMap F j) (elimGt_17 F j) j
  have toLocInProof_2 := ArtinLSeries.LocalResolutionData.OneLeDivIffIsGaloisTheory.spanEqElim F hHX_6 hfsImpl F.X F.valuationIdentity_2 j
  have hArtinLSeriesIdentity_26 := ArtinLSeries.LocalResolutionData.OneLeDivIffIsGaloisTheory.spanEqElim F hHX_6 hfsImpl (supportEqAlgebraMap F j) (elimGt_17 F j) j
  set ε := E.sc.e * E.sc.T ^ 2 with univErase_21
  have detLaw : dist (spanUniv_25 F (supportEqAlgebraMap F j)) F.Y ≤ ε := by
    show dist (E.ℛ.fractionRingAlgebraMap F.y F.q (supportEqAlgebraMap F j) ⊞₂ boxSum Finset.univ (fun k => E.ℛ.fractionRingAlgebraMap F.y F.q₁ (F.elimInProof_4 k)))
      (E.ℛ.fractionRingAlgebraMap F.y F.q F.X ⊞₂ boxSum Finset.univ (fun k => E.ℛ.fractionRingAlgebraMap F.y F.q₁ (F.elimInProof_4 k))) ≤ ε
    rw [hArtinLSeriesIdentity_23, cardInProof_8]
    refine (distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact hArtinLSeriesIdentity_12
  set u' := residueFieldInProof F (supportEqAlgebraMap F j) with hu'
  set u := F.p ⊞₂ F.matrixInProof_23 j with hu
  have derivationSubmodule : dist u' u ≤ ε := by
    show dist ((E.ℛ.fractionRingAlgebraMap F.polynomialMvPolynomial F.q (supportEqAlgebraMap F j) ⊞₂ boxSum Finset.univ (fun k => E.ℛ.fractionRingAlgebraMap F.s F.q₁ (F.elimInProof_4 k))) ⊞₂
        E.ℛ.fractionRingAlgebraMap F.c F.q (supportEqAlgebraMap F j))
      ((E.ℛ.fractionRingAlgebraMap F.polynomialMvPolynomial F.q F.X ⊞₂ boxSum Finset.univ (fun k => E.ℛ.fractionRingAlgebraMap F.s F.q₁ (F.elimInProof_4 k))) ⊞₂
        E.ℛ.fractionRingAlgebraMap F.c F.q (supportEqAlgebraMap F j)) ≤ ε
    refine (distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero, hArtinLSeriesIdentity_26, toLocInProof_2]
    refine (distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact hArtinLSeriesIdentity_9
  have nb : ∀ x y : E.w.W.M.F, radius (x ⊞₂ y) ≤ radius x + radius y := by
    intro x y
    show dist (x ⊞₂ y) 0 ≤ dist x 0 + dist y 0
    calc dist (x ⊞₂ y) 0 = dist (x ⊞₂ y) (0 ⊞₂ 0) := by rw [xIdentity]
      _ ≤ dist x 0 + dist y 0 := distBound _ _ _ _
  have primesInProof_23 : E.SubringLamCondition cN := hE.mono (by omega)
  have sumIdentityLog : ∀ (a : MeasurableBddAboveCarrier L), E.MatrixPosCardBitsData F.m a F.q₁ →
      radius (boxSum Finset.univ fun i => E.ℛ.fractionRingAlgebraMap a F.q₁ (F.elimInProof_4 i)) ≤ F.M * E.Z ^ 2 := by
    intro a ha
    refine (ArtinLSeries.LocalResolutionData.DivMulCancelRightSumProductTheory.spanLeSum _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => hN E primesInProof_23 F.m F.q₁ a (F.elimInProof_4 i) ha (hElimEqBy_5 i)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set N : ℝ := ((F.M : ℝ) + 2) * E.Z ^ 2 with hXIdentity_2
  have hZ2 : 0 ≤ E.Z ^ 2 := sq_nonneg _
  have oneLeMulOfOneLeOfOneLe : radius F.Y ≤ N := by
    refine (nb _ _).trans ?_
    have h1 := hN E primesInProof_23 F.m F.q F.y F.X hHts hUX
    have h2 : radius F.spanUniv_3 ≤ F.M * E.Z ^ 2 := sumIdentityLog F.y hMonoInProof_6
    show radius (E.ℛ.fractionRingAlgebraMap F.y F.q F.X) + radius F.spanUniv_3 ≤ N
    rw [hXIdentity_2]
    nlinarith
  have instIsUltrametricDistMatrix : radius u' ≤ N := by
    refine (nb _ _).trans ?_
    have h1 := hN E primesInProof_23 F.m F.q F.polynomialMvPolynomial (supportEqAlgebraMap F j) hHX_6 hAlgebraMapIdentity_10
    have h2 := sumIdentityLog F.s hfsImpl
    have h3 := hN E primesInProof_23 F.m F.q F.c (supportEqAlgebraMap F j) hfc hAlgebraMapIdentity_10
    have h4 := nb (E.ℛ.fractionRingAlgebraMap F.polynomialMvPolynomial F.q (supportEqAlgebraMap F j)) (spanUniv_13 F)
    show radius (E.ℛ.fractionRingAlgebraMap F.polynomialMvPolynomial F.q (supportEqAlgebraMap F j) ⊞₂ spanUniv_13 F) + radius (E.ℛ.fractionRingAlgebraMap F.c F.q (supportEqAlgebraMap F j)) ≤ N
    have h2' : radius (spanUniv_13 F) ≤ F.M * E.Z ^ 2 := h2
    rw [hXIdentity_2]
    nlinarith
  have hn0Impl : E.S.surjectiveIffValuation.integralIdentity (E.mLeN_2 u') = 0 := ZeroFreeHalfPlane.Field.QuantitativeImpl.LeTopExfalsoTheory.integralIdentityEqZero_2 E.S.surjectiveIffValuation _
  have hCoeffNeMapZero : E.S.surjectiveIffValuation.integralIdentity (E.mLeN_2 u) = 0 := ZeroFreeHalfPlane.Field.QuantitativeImpl.LeTopExfalsoTheory.integralIdentityEqZero_2 E.S.surjectiveIffValuation _
  have hL := E.S.surjectiveIffValuation.distSubSelf (spanUniv_25 F (supportEqAlgebraMap F j)) F.Y hn0Impl
  have hR := E.S.surjectiveIffValuation.distH0 F.Y hn0Impl hCoeffNeMapZero
  have hsMem : dist (E.mLeN_2 u') L2Point.o ≤ E.A * N := by
    refine le_trans (le_of_eq (E.S.surjectiveIffValuation.distIdentity_5 _)) ?_
    refine (L2Filtration.rBound_2 E.S.surjectiveIffValuation.totalRank_eq_one _).trans ?_
    rw [valuationIdentity_3]
    exact mul_le_mul_of_nonneg_left instIsUltrametricDistMatrix (NNReal.coe_nonneg _)
  have hdn : dist (E.mLeN_2 u') (E.mLeN_2 u) ≤ E.A * ε := by
    refine (ZeroFreeHalfPlane.Field.QuantitativeImpl.LeTopExfalsoTheory.distBound_26 E.S.surjectiveIffValuation _ _).trans ?_
    rw [RadialMetricAction.dist_smul_eq_mul]
    exact mul_le_mul_of_nonneg_left derivationSubmodule (NNReal.coe_nonneg _)
  have hε0 : 0 ≤ ε := le_trans dist_nonneg detLaw
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  have filterInProof_54 : 0 < E.g.β := by
    obtain ⟨⟨_, hW'⟩, _⟩ := E.logBound
    obtain ⟨_, _, hPowBound_72, _, _⟩ := hW'
    have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
    linarith [(one_le_pow₀ coefficientNormInProof : (1 : ℝ) ≤ E.sc.T ^ E.matrixInProof_11), hPowBound_72]
  have hA : (E.A : ℝ) ≤ E.g.β * E.Z := by
    show ((E.g.β * E.Z).toNNReal : ℝ) ≤ _
    rw [Real.coe_toNNReal _ (by positivity)]
  have hA0Impl : (0 : ℝ) ≤ E.A := NNReal.coe_nonneg _
  have inlInr : 0 ≤ N := by positivity
  have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.addBound_30
  have hPowBound_4 : N ≤ 3 * E.Z ^ κ * E.Z ^ 2 := by
    rw [hXIdentity_2]
    nlinarith
  have hPowEqLeSelfPow : (12 : ℝ) ≤ E.Z ^ 4 := by
    have : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) this 4]
  have hfin : 4 * E.A * N * ε ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    calc 4 * E.A * N * ε ≤ 4 * (E.g.β * E.Z) * (3 * E.Z ^ κ * E.Z ^ 2) * (E.Z ^ (k + κ + 7))⁻¹ := by
          gcongr
      _ = 12 * E.g.β * (E.Z ^ k * E.Z ^ 4)⁻¹ := by
          field_simp
          ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := by
          have h4 : 12 * (E.Z ^ 4)⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one (by positivity)]
            exact hPowEqLeSelfPow
          rw [mul_inv]
          calc 12 * E.g.β * ((E.Z ^ k)⁻¹ * (E.Z ^ 4)⁻¹) = E.g.β * (E.Z ^ k)⁻¹ * (12 * (E.Z ^ 4)⁻¹) := by ring
            _ ≤ E.g.β * (E.Z ^ k)⁻¹ * 1 :=
                mul_le_mul_of_nonneg_left h4 (mul_nonneg filterInProof_54.le (by positivity))
            _ = E.g.β * (E.Z ^ k)⁻¹ := by ring
  have key : E.S.b (spanUniv_25 F (supportEqAlgebraMap F j)) (E.mLeN_2 u') - E.S.b F.Y (E.mLeN_2 u) ≤ 4 * E.A * N * ε := by
    have e1 : E.S.b (spanUniv_25 F (supportEqAlgebraMap F j)) (E.mLeN_2 u') - E.S.b F.Y (E.mLeN_2 u') ≤
        2 * dist (spanUniv_25 F (supportEqAlgebraMap F j)) F.Y * dist (E.mLeN_2 u') L2Point.o := (abs_le.mp hL).2
    have e2 : E.S.b F.Y (E.mLeN_2 u') - E.S.b F.Y (E.mLeN_2 u) ≤
        2 * radius F.Y * dist (E.mLeN_2 u') (E.mLeN_2 u) := (abs_le.mp hR).2
    have t1 : 2 * dist (spanUniv_25 F (supportEqAlgebraMap F j)) F.Y * dist (E.mLeN_2 u') L2Point.o ≤ 2 * ε * (E.A * N) := by
      gcongr
    have t2 : 2 * radius F.Y * dist (E.mLeN_2 u') (E.mLeN_2 u) ≤ 2 * N * (E.A * ε) := by
      gcongr
    nlinarith
  show E.S.b (spanUniv_25 F (supportEqAlgebraMap F j)) (E.mLeN_2 u') - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.Y (E.mLeN_2 u)
  linarith

end ArtinLSeries.LocalResolutionData.MLeNIsGaloisTheory

end
