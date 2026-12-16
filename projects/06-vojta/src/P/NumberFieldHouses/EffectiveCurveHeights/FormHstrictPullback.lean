import P.NumberFieldHouses.IntegralPointsAllDegrees.AllDegreesFormRange
import P.NumberFieldHouses.EffectiveCurveHeights.AlgebraMapArithmetic
import P.NumberFieldHouses.EffectiveCurveHeights.Arithmetic2
import P.NumberFieldHouses.EffectiveCurveHeights.NatAdd
import P.NumberFieldHouses.EffectiveCurveHeights.AntidiagonalHouse
import P.NumberFieldHouses.EffectiveCurveHeights.RangeCoeff
import P.NumberFieldHouses.EffectiveCurveHeights.EvalRingHom

namespace Arithmetic.AllDegreesForm
open NumberField Polynomial ArithmeticProofFramework Arithmetic.D modularFormCard
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

private theorem mulLeAdd_62 {F : Type} [Field F] [NumberField F] (x y : 𝓞 F) : varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y := by
  unfold varLocalHeight
  have hx : (1 : ℝ) ≤ max 1 (house (x : F)) := le_max_left _ _
  have hy : (1 : ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le (by nlinarith) ?_)
  push_cast
  calc house ((x : F) * y) ≤ house (x : F) * house (y : F) := house_mul_le _ _
    _ ≤ max 1 (house (x : F)) * max 1 (house (y : F)) :=
      mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity)

private theorem cardGtUnfoldLe {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) : arithmeticInProof_31 a N 1 ≤ arithmeticVariants_9 a N := by
  set s := a + N + 2 with hs
  have cardGt : 5 ≤ s := by omega
  have h1 : N + 1 ≤ s := by omega
  have h2 : a * N + 1 ≤ s ^ 2 := by nlinarith
  have h3 : N - 1 + 1 ≤ s := by omega
  have hR : (3 * N + 1) * (3 * a * N + 1) + arithmeticInProof_61 a N ≤ 14 * s ^ 3 := by
    unfold arithmeticInProof_61; nlinarith [mul_le_mul h3 h2 (by omega) (by omega)]
  have hS : (2 * N + 1) * (2 * a * N + 1) + arithmeticInProof_63 a N ≤ 6 * s ^ 3 := by
    unfold arithmeticInProof_63; nlinarith [mul_le_mul h3 h2 (by omega) (by omega)]
  have hC : arithmeticInProof_36 a N ≤ 64 * s ^ 14 := by
    unfold arithmeticInProof_36
    calc 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4 ≤ 64 * s ^ 6 * (s ^ 2) ^ 4 := by gcongr
      _ = 64 * s ^ 14 := by ring
  have hEquivIdentity : 14 * s ^ 3 + 3 ≤ s ^ 14 := by
    have : 15 * s ^ 3 ≤ s ^ 11 * s ^ 3 := Nat.mul_le_mul_right _ (by
      calc 15 ≤ 5 ^ 11 := by norm_num
        _ ≤ s ^ 11 := Nat.pow_le_pow_left cardGt 11)
    have : 3 ≤ s ^ 3 := by nlinarith [Nat.pow_le_pow_left cardGt 3]
    calc 14 * s ^ 3 + 3 ≤ 15 * s ^ 3 := by omega
      _ ≤ s ^ 11 * s ^ 3 := by assumption
      _ = s ^ 14 := by ring
  have valuationSubringMembership : 1300 ≤ s ^ 7 := (by norm_num : 1300 ≤ 5 ^ 7).trans (Nat.pow_le_pow_left cardGt 7)
  unfold arithmeticInProof_31 arithmeticVariants_9
  rw [← hs]
  calc 1 * ((3 * N + 1) * (3 * a * N + 1) + arithmeticInProof_61 a N) *
          (arithmeticInProof_36 a N + (3 * N + 1) * (3 * a * N + 1) + arithmeticInProof_61 a N + 3) +
        1 * ((2 * N + 1) * (2 * a * N + 1) + arithmeticInProof_63 a N) *
          (arithmeticInProof_36 a N + (2 * N + 1) * (2 * a * N + 1) + arithmeticInProof_63 a N + 3)
      ≤ 1 * (14 * s ^ 3) * (64 * s ^ 14 + 14 * s ^ 3 + 3) + 1 * (6 * s ^ 3) * (64 * s ^ 14 + 6 * s ^ 3 + 3) := by
        have e1 : arithmeticInProof_36 a N + (3 * N + 1) * (3 * a * N + 1) + arithmeticInProof_61 a N + 3 ≤
            64 * s ^ 14 + 14 * s ^ 3 + 3 := by omega
        have e2 : arithmeticInProof_36 a N + (2 * N + 1) * (2 * a * N + 1) + arithmeticInProof_63 a N + 3 ≤
            64 * s ^ 14 + 6 * s ^ 3 + 3 := by omega
        gcongr
    _ ≤ 1 * (14 * s ^ 3) * (65 * s ^ 14) + 1 * (6 * s ^ 3) * (65 * s ^ 14) := by gcongr <;> omega
    _ = 1300 * s ^ 17 := by ring
    _ ≤ s ^ 7 * s ^ 17 := Nat.mul_le_mul_right _ valuationSubringMembership
    _ = s ^ 24 := by ring

private theorem nBound_31 {a N : ℕ} (ha : 1 ≤ a) : N ≤ primeWittVector_2 a N := by
  have h1 : N ≤ N ^ 4 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · exact Nat.le_self_pow (by norm_num) N
  have h2 : N ^ 4 ≤ a ^ 2 * N ^ 4 := Nat.le_mul_of_pos_left _ (by positivity)
  unfold primeWittVector_2
  nlinarith

theorem formHstrictPullback : IrreducibleLamCondition arithmeticVariants_9 := by
  have h0 := algebraMapAlgebraicClosure_2
  have hp := natDegreeNatDegreeMul_2
  intro a N F _ _ matrixSubmoduleZMod α₁ β₁ mvPolynomialInProof_1024 Λ hD
  have hΛ := hD.nonneg
  have hSubMemIdeal := hD.form
  have hstrictPullback := hD.data
  have rangeConst : ∀ i m, Real.log (max 1 (house (((matrixSubmoduleZMod.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ := hD.size
  have hN1 : 1 ≤ N := by have := hstrictPullback.N2; omega
  have hC : 1 ≤ arithmeticInProof_36 a N := Nat.succ_le_of_lt (by unfold arithmeticInProof_36; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (arithmeticInProof_36 a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ arithmeticInProof_36 a N); linarith
  obtain ⟨hRangeConst_2, hRangeConst⟩ := hcoefExp a N F matrixSubmoduleZMod Λ hΛ hSubMemIdeal rangeConst
  obtain ⟨hMatrix_22, hEtaleCoordinatesEqMulNonneg, hMatrix_26, hMatrix_27⟩ := algebraMapArithmetic F _ _ (matrixInProof_257 a N (mvPolynomialAeval_9 matrixSubmoduleZMod)) _ hl hRangeConst_2
  obtain ⟨hFMembershipIdentity, hMatrix_23, hMatrix_25, hMatrix_28⟩ := algebraMapArithmetic F _ _ (matrixInProof_262 a N (mvPolynomialAeval_9 matrixSubmoduleZMod)) _ hl hRangeConst
  have hAlgebraMapIdentity_88 : SubfieldWittVectorCondition a N (subringInProof_40 matrixSubmoduleZMod) := hSubMemIdeal.algebraMapIdentity_11 (algebraMap (𝓞 F) F)
  have errInProof_15 : (mvPolynomialAeval_9 matrixSubmoduleZMod).map (mapRingHom (algebraMap (𝓞 F) F)) = aevalNeZero (subringInProof_40 matrixSubmoduleZMod) := (mvPolynomialEqMapRingHom_3 _ matrixSubmoduleZMod).symm
  obtain ⟨isHomogeneousGt, hAddBound_16, hbF, -⟩ := monicEqSubmodule hAlgebraMapIdentity_88
  have hMvPolynomialIdentity_75 := mvPolynomialInProof_309 (algebraMap F (AlgebraicClosure F)) hAlgebraMapIdentity_88
  have hHstrictPullbackIdentity_3 := irreducibleInProof hMvPolynomialIdentity_75 hstrictPullback.vanishingIdealEqIdeal
  have hMvPolynomialIdentity_77 : aevalNeZero ((subringInProof_40 matrixSubmoduleZMod).map (MvPolynomial.map (algebraMap F (AlgebraicClosure F)))) =
      (aevalNeZero (subringInProof_40 matrixSubmoduleZMod)).map (mapRingHom (algebraMap F (AlgebraicClosure F))) := mvPolynomialEqMapRingHom_3 _ _
  rw [hMvPolynomialIdentity_77] at hHstrictPullbackIdentity_3
  obtain ⟨hSubring_7, hSubring_8⟩ := h0 primePrime F N (aevalNeZero (subringInProof_40 matrixSubmoduleZMod)) isHomogeneousGt hAddBound_16 hN1 hHstrictPullbackIdentity_3
  obtain ⟨hAlgebraMap_2, -, hAlgebraMap_3, -⟩ := finiteDimensionalLinearMap a N (𝓞 F) (mvPolynomialAeval_9 matrixSubmoduleZMod) F (algebraMap (𝓞 F) F) hN1 (by rw [errInProof_15]; exact hbF)
  rw [errInProof_15] at hAlgebraMap_2 hAlgebraMap_3
  have finrankIntermediateField := hAlgebraMap_2 fun u w hu _ hR => hSubring_7 u w hu.1 hR
  have hLtOfLeOfLtIdentity_4 := hAlgebraMap_3 fun x y _ hy hxy => hSubring_8 x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨hMatrix_22 * hFMembershipIdentity, mul_ne_zero hEtaleCoordinatesEqMulNonneg hMatrix_23, ?_, ?_⟩
  · have hAckBound := logLeAdd 1 ((3 * N + 1) * (3 * a * N + 1)) (arithmeticInProof_61 a N) _ Λ hΛ hC
    have matrixOfApply := logLeAdd 1 ((2 * N + 1) * (2 * a * N + 1)) (arithmeticInProof_63 a N) _ Λ hΛ hC
    rw [Nat.cast_one, one_mul] at hAckBound matrixOfApply
    calc varLocalHeight (hMatrix_22 * hFMembershipIdentity) ≤ varLocalHeight hMatrix_22 + varLocalHeight hFMembershipIdentity := mulLeAdd_62 _ _
      _ ≤ _ := add_le_add (hMatrix_26.trans hAckBound) (hMatrix_25.trans matrixOfApply)
      _ = (arithmeticInProof_31 a N 1 : ℝ) * (1 + Λ) := by unfold arithmeticInProof_31; push_cast; ring
      _ ≤ (arithmeticVariants_9 a N : ℝ) * (1 + Λ) := by
        gcongr
        exact cardGtUnfoldLe hstrictPullback.a1 hstrictPullback.N2
  · intro p _ σ hu hkp
    have hBoundedDegreeMemUniv : ∀ E : 𝓞 F, IsUnit (σ E) → (isReducedIdeal.comp σ) E ≠ 0 := fun E hE =>
      (hE.map isReducedIdeal).ne_zero
    have rR := hMatrix_27 (PrimeFieldClosure p) (isReducedIdeal.comp σ) (hBoundedDegreeMemUniv hMatrix_22 (isUnit_of_mul_isUnit_left (by rwa [← map_mul])))
    have dualInProof_5 := hMatrix_28 (PrimeFieldClosure p) (isReducedIdeal.comp σ) (hBoundedDegreeMemUniv hFMembershipIdentity (isUnit_of_mul_isUnit_right (by rwa [← map_mul])))
    have hSubringSubfieldIdentity : SubfieldWittVectorCondition a N (subringSubfield σ matrixSubmoduleZMod) := by rw [mvPolynomialIdentity_42]; exact hSubMemIdeal.algebraMapIdentity_11 _
    have inlInProof_58 : (mvPolynomialAeval_9 matrixSubmoduleZMod).map (mapRingHom (isReducedIdeal.comp σ)) = aevalNeZero (subringSubfield σ matrixSubmoduleZMod) := by
      rw [mvPolynomialIdentity_42]; exact (mvPolynomialEqMapRingHom_3 _ matrixSubmoduleZMod).symm
    obtain ⟨-, hnp, hbpImpl, hwp⟩ := monicEqSubmodule hSubringSubfieldIdentity
    obtain ⟨-, hSubfield_5, -, hSubfield_4⟩ := finiteDimensionalLinearMap a N (𝓞 F) (mvPolynomialAeval_9 matrixSubmoduleZMod) (PrimeFieldClosure p) (isReducedIdeal.comp σ) hN1 (by rw [inlInProof_58]; exact hbpImpl)
    rw [inlInProof_58] at hSubfield_5 hSubfield_4
    have hNLeP : N < p := lt_of_le_of_lt (nBound_31 hstrictPullback.a1) hkp
    by_contra hni
    rw [hSubringSubfieldIdentity.monic.irreducible_iff_natDegree] at hni
    push Not at hni
    obtain ⟨f, g, hf, hg, hfg, rEqZero, hg0⟩ := hni fun h1 => by
      have := hSubringSubfieldIdentity.deg; rw [h1, natDegree_one] at this; omega
    have hfac : aevalNeZero (subringSubfield σ matrixSubmoduleZMod) = aevalNeZero f * aevalNeZero g := by rw [← hfg]; exact Polynomial.map_mul _
    obtain ⟨hDivNeZeroDistinct, hcaseImpl⟩ := hp natDegreeNatDegreeMul (PrimeFieldClosure p) p a N _ (aevalNeZero f) (aevalNeZero g) hfac (hf.map _) (hg.map _)
      (by unfold aevalNeZero; rw [hf.natDegree_map]; omega) (by unfold aevalNeZero; rw [hg.natDegree_map]; omega) hnp hNLeP hwp
    rcases hcaseImpl with ⟨u, w, hu, hw', hR, hNeInProof⟩ | ⟨x, y, hx, hy, hxy, hNeInProof⟩
    · have := hSubfield_5 hDivNeZeroDistinct u w hu hw' hR hNeInProof; omega
    · have := hSubfield_4 x y hx hy hxy hNeInProof; omega

end Arithmetic.AllDegreesForm
