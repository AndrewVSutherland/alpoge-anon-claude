import P.AbcPolynomialMethod.NumberFieldAbcTriples.ValuationIdentityShiftCondition

noncomputable section
namespace ExplicitBounds.CurveHeights
open Arithmetic
open NumberField Polynomial _root_.ExplicitBounds.CurvesImpl

theorem lamZeroAdd : NumberFieldFinrankCondition_130 factorialBlockSize := by
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst hbig hJt
  rw [← zero_add Q] at hbig
  obtain ⟨hd1Impl, hX1, hXD, hsmImpl⟩ := numberFieldFinrank a N d F hd G α β lam hD s t hst
  have hc1 := (addBound_208 (CurvesImpl.arithmeticInProof_44
      (CurvesImpl.arithmeticInProof_33 CurvesImpl.factorialInProof_14)
    CurvesImpl.arithmeticInProof_37) (CurvesImpl.arithmeticInProof_26
        (CurvesImpl.arithmeticInProof_38 CurvesImpl.factorialInProof_14) CurvesImpl.arithmeticInProof_31)
    (CurvesImpl.arithmeticAbelianHeights_9 CurvesImpl.factorialInProof_14) a N d 0 Q).2.2.2.1
  have hcR : (CurvesImpl.arithmeticInProof_44 (CurvesImpl.arithmeticInProof_33 CurvesImpl.factorialInProof_14)
      CurvesImpl.arithmeticInProof_37 a N d : ℝ) *
      abcStatementLam G α β lam < AbcStatement.ht t :=
    (mul_lt_mul_of_pos_right (Nat.cast_lt.2 hc1) (by linarith)).trans hbig
  rcases hsmImpl with finsuppSingle_53 | ⟨matrixSubmoduleZMod, α₁, β₁, mvPolynomialInProof_1024, m0, z, hSubMemIdeal, hstrictPullback, rangeConst, hValueEqZero_28, hSumIdentity_3, hclImpl, hcmImpl, hInrIdentity_3, hz,
    hlo, hupImpl, hm0, hz0Impl, h01Impl, hxz⟩
  · linarith
  obtain ⟨E₃, hMap_3, hHstrictPullbackRangeConst, hHstrictPullbackRangeConst_2⟩ := dataNeLog a N d F hd matrixSubmoduleZMod α₁ β₁ mvPolynomialInProof_1024 _
    (by positivity) hSubMemIdeal hstrictPullback h01Impl rangeConst hValueEqZero_28 hSumIdentity_3 hclImpl
  set c1 := CurvesImpl.arithmeticInProof_44 (CurvesImpl.arithmeticInProof_33 CurvesImpl.factorialInProof_14)
      CurvesImpl.arithmeticInProof_37
  have hΛ : 0 ≤ (c1 a N d : ℝ) * abcStatementLam G α β lam := by positivity
  have hLogEqBy_6 : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤
      AbcStatement.ht t + c1 a N d * abcStatementLam G α β lam := by simpa [CurvesImpl.explicitBoundsCurves_3] using hz 0
  have hLogEqBy_12 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤
      AbcStatement.ht t + c1 a N d * abcStatementLam G α β lam := by simpa [CurvesImpl.explicitBoundsCurves_3] using hz 2
  obtain ⟨E, hE0, hRangeConst_3, hLENeZero, hMaxEqBy⟩ := mvPolynomialDistinct_15 a N d F hd matrixSubmoduleZMod m0 z E₃ _ _ hΛ
    (by linarith) hMap_3 hSubMemIdeal rangeConst hcmImpl hLogEqBy_6 hLogEqBy_12 hm0 hz0Impl h01Impl hxz fun q => (hInrIdentity_3 q).2.2
  obtain ⟨hIdealEqBy, -, hQLeX, hQc, inlInProof_57, hMulEqDivMulCancel, hLogIdentity_50, valuationInProof_89, hLogLeLx, hCastNonnegIdentity, hHouse_13⟩ :=
    lxLeMax c1 (CurvesImpl.arithmeticInProof_26 (CurvesImpl.arithmeticInProof_38 CurvesImpl.factorialInProof_14) CurvesImpl.arithmeticInProof_31)
      (CurvesImpl.arithmeticAbelianHeights_9 CurvesImpl.factorialInProof_14) a N d 0 Q hD.a1 hD.N2 hd1Impl _ _ _
          (intLogHeight E) hX1 hbig hlo hupImpl
      (by linarith)
  have hJ0Impl : (J₀ : ℝ) ≤ ((10 * max a d : ℕ) : ℝ) * AbcStatement.ht t :=
    hJt.trans (le_mul_of_one_le_left ((Nat.cast_nonneg J₀).trans hJt)
      (by exact_mod_cast (by omega : 1 ≤ 10 * max a d)))
  generalize ((10 * max a d : ℕ) : ℝ) * AbcStatement.ht t = J at *
  generalize (AbcStatement.ht t + c1 a N d * abcStatementLam G α β lam) / J = τ at *
  refine ⟨J, matrixSubmoduleZMod, m0, z, τ, E, hJ0Impl, (mul_le_mul_of_nonneg_left hXD (Nat.cast_nonneg Q)).trans hQLeX,
    inlInProof_57, fun l => ⟨?_, ?_⟩, fun i => ⟨(hInrIdentity_3 i).1, fun m => ?_, (hInrIdentity_3 i).2.2⟩, hLogLeLx, hCastNonnegIdentity, hE0, hHouse_13,
    fun p _ σ hFinrankEqBy hkp => ?_⟩
  · exact (hz l).trans_eq (by linear_combination (-(CurvesImpl.explicitBoundsCurves_3 a l)) * hMulEqDivMulCancel)
  · fin_cases l <;> simp [CurvesImpl.explicitBoundsCurves_3] <;> linarith
  · exact (mul_le_mul_of_nonneg_left ((hInrIdentity_3 i).2.1 m) (Nat.cast_nonneg Q)).trans hQc
  · obtain ⟨hFinrankBoundEqNormIdentity, hMapDivIdentity, hSubNeSubNeZero_5, hx', hm', hEvalIdentity_2⟩ := hMaxEqBy p σ hFinrankEqBy
    exact ⟨_, _, _, hFinrankBoundEqNormIdentity, hHstrictPullbackRangeConst_2 p σ (fun h => hFinrankEqBy (h.trans hRangeConst_3)) hkp, hMapDivIdentity, hSubNeSubNeZero_5, hx', hm', hEvalIdentity_2⟩

end ExplicitBounds.CurveHeights
