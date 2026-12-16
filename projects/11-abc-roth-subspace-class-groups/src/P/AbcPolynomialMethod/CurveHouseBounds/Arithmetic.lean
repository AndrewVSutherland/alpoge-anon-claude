import P.AbcPolynomialMethod.CurveHouseBounds.Arithmetic3
import P.AbcPolynomialMethod.CurveHouseBounds.HouseAntidiagonal
import P.AbcPolynomialMethod.CurveHouseBounds.DerivativeDistinct
import P.AbcPolynomialMethod.CurveEquationsModP.ArithmeticSubring

noncomputable section

namespace ExplicitBounds.CurvesImpl

open NumberField Polynomial ArithmeticProofFramework Arithmetic Arithmetic.D
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

def arithmeticInProof_31 (a N d : ℕ) : ℕ :=
  d * ((3 * N + 1) * (3 * a * N + 1) + explicitBounds_52 a N) *
      (arithmeticInProof_36 a N + (3 * N + 1) * (3 * a * N + 1) + explicitBounds_52 a N + 3) +
    d * ((2 * N + 1) * (2 * a * N + 1) + explicitBounds_58 a N) *
      (arithmeticInProof_36 a N + (2 * N + 1) * (2 * a * N + 1) + explicitBounds_58 a N + 3)

private theorem nBound_29 {a N d : ℕ} (ha : 1 ≤ a) : N ≤ explicitBoundsCurves_2 a N d := by
  have : N ≤ a ^ 2 * N ^ 4 :=
    (Nat.le_self_pow (by norm_num) N).trans (Nat.le_mul_of_pos_left _ (by positivity))
  unfold explicitBoundsCurves_2 explicitBoundsCurves_4
  nlinarith

private theorem logLeAdd (d m n C : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    (d : ℝ) * ((m : ℝ) + n) * ((2 * Λ + Real.log C) + Real.log ((m : ℝ) + n + 1)) ≤
      ((d * (m + n) * (C + m + n + 3) : ℕ) : ℝ) * (1 + Λ) := by
  have h1 : Real.log C ≤ C := Real.log_le_self (by positivity)
  have h2 : Real.log ((m : ℝ) + n + 1) ≤ (m : ℝ) + n + 1 := Real.log_le_self (by positivity)
  have h3 : (0 : ℝ) ≤ ((C : ℝ) + m + n + 1) * Λ := by positivity
  push_cast
  rw [mul_assoc ((d : ℝ) * _)]
  gcongr
  nlinarith

theorem dataNeLog_2 :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (matrixSubmoduleZMod : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (mvPolynomialInProof_1024 : MvPolynomial (Fin 2) (𝓞 F))
      (Λ : ℝ), 0 ≤ Λ →
      MvPolynomialMonicMonicWittVectorData_2 a N matrixSubmoduleZMod → DataImpl a N (subringInProof_40 matrixSubmoduleZMod) (α₁ : F) (β₁ : F) (mvPolynomialInProof_1024.map (algebraMap
          (𝓞 F) F)) →
      MvPolynomial.eval ![0, 1] (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) ≠ 0 →
      (∀ i m, Real.log (max 1 (house (((matrixSubmoduleZMod.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      ∃ E : ℤ, E ≠ 0 ∧ Arithmetic.intLogHeight E ≤ arithmeticInProof_31 a N d * (1 + Λ) ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ E →
            explicitBoundsCurves_2 a N d < p →
          Irreducible (subringSubfield σ matrixSubmoduleZMod) := by
  intro a N d F _ _ hd matrixSubmoduleZMod α₁ β₁ mvPolynomialInProof_1024 Λ hΛ hSubMemIdeal hstrictPullback _ rangeConst
  have hN1 : 1 ≤ N := by have := hstrictPullback.N2; omega
  have hC : 1 ≤ arithmeticInProof_36 a N := Nat.succ_le_of_lt (by unfold arithmeticInProof_36; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (arithmeticInProof_36 a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ arithmeticInProof_36 a N); linarith
  obtain ⟨hRangeConst_2, hRangeConst⟩ := logBound_347 a N F matrixSubmoduleZMod Λ hΛ hSubMemIdeal rangeConst
  obtain ⟨hMatrix_22, hEtaleCoordinatesEqMulNonneg, hMatrix_26, hMatrix_27⟩ := finrankEqMatrix d F hd _ _
    (matrixInProof_494 a N (mvPolynomialAeval_29 matrixSubmoduleZMod)) _ hl hRangeConst_2
  obtain ⟨hFMembershipIdentity, hMatrix_23, hMatrix_25, hMatrix_28⟩ := finrankEqMatrix d F hd _ _
    (matrixInProof_423 a N (mvPolynomialAeval_29 matrixSubmoduleZMod)) _ hl hRangeConst
  have hAlgebraMapIdentity_88 : SubfieldWittVectorCondition a N (subringInProof_40 matrixSubmoduleZMod) := mvPolynomialInProof_516 hSubMemIdeal (algebraMap (𝓞 F) F)
  have errInProof_15 : (mvPolynomialAeval_29 matrixSubmoduleZMod).map (mapRingHom (algebraMap (𝓞 F) F)) =
      CurvesImpl.mvPolynomialPolynomial_5 (subringInProof_40 matrixSubmoduleZMod) := (mvPolynomialEqMapRingHom_2 _ matrixSubmoduleZMod).symm
  obtain ⟨isHomogeneousGt, hAddBound_16, hbF, -⟩ := monicEqSubmodule hAlgebraMapIdentity_88
  have hirr := irreducibleInProof_4 (mvPolynomialInProof_309 (algebraMap F (AlgebraicClosure F)) hAlgebraMapIdentity_88)
      hstrictPullback.vanishingIdealEqIdeal
  rw [show CurvesImpl.mvPolynomialPolynomial_5 _ = _ from mvPolynomialEqMapRingHom_2 _ _] at hirr
  obtain ⟨hSubring_7, hSubring_8⟩ := xIdentity_95 F N _ isHomogeneousGt hAddBound_16 hN1 hirr
  obtain ⟨hAlgebraMap_2, -, hAlgebraMap_3, -⟩ := mapRingHomDerivativeCondition a N (𝓞 F) (mvPolynomialAeval_29 matrixSubmoduleZMod) F
    (algebraMap (𝓞 F) F) hN1 (by rw [errInProof_15]; exact hbF)
  rw [errInProof_15] at hAlgebraMap_2 hAlgebraMap_3
  have finrankIntermediateField := hAlgebraMap_2 fun u w hu _ hR => hSubring_7 u w hu.1 hR
  have hLtOfLeOfLtIdentity_4 := hAlgebraMap_3 fun x y _ hy hxy => hSubring_8 x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨hMatrix_22 * hFMembershipIdentity, mul_ne_zero hEtaleCoordinatesEqMulNonneg hMatrix_23, ?_, fun p _ σ hFinrankEqBy hkp => ?_⟩
  · calc Arithmetic.intLogHeight (hMatrix_22 * hFMembershipIdentity) ≤ Arithmetic.intLogHeight hMatrix_22 + Arithmetic.intLogHeight hFMembershipIdentity := arithmeticBound_4 _ _
      _ ≤ _ := add_le_add (hMatrix_26.trans (logLeAdd _ _ _ _ Λ hΛ))
          (hMatrix_25.trans (logLeAdd _ _ _ _ Λ hΛ))
      _ = (arithmeticInProof_31 a N d : ℝ) * (1 + Λ) := by unfold arithmeticInProof_31; push_cast; ring
  have hBoundedDegreeMemUniv (E : ℤ) (hE : ¬ (p : ℤ) ∣ E) : (E : PrimeFieldClosure p) ≠ 0 := fun h =>
    hE ((CharP.intCast_eq_zero_iff (PrimeFieldClosure p) p E).mp h)
  have rR := hMatrix_27 (PrimeFieldClosure p) (wittVector_23.comp σ) (hBoundedDegreeMemUniv hMatrix_22 fun h => hFinrankEqBy (dvd_mul_of_dvd_left h hFMembershipIdentity))
  have dualInProof_5 := hMatrix_28 (PrimeFieldClosure p) (wittVector_23.comp σ) (hBoundedDegreeMemUniv hFMembershipIdentity fun h => hFinrankEqBy (dvd_mul_of_dvd_right h hMatrix_22))
  have hform : SubfieldWittVectorCondition a N (subringSubfield σ matrixSubmoduleZMod) := by rw [mvPolynomialIdentity_42]; exact mvPolynomialInProof_516 hSubMemIdeal _
  have inlInProof_58 : (mvPolynomialAeval_29 matrixSubmoduleZMod).map (mapRingHom (wittVector_23.comp σ)) = CurvesImpl.mvPolynomialPolynomial_5
      (subringSubfield σ matrixSubmoduleZMod) := by
    rw [mvPolynomialIdentity_42]; exact (mvPolynomialEqMapRingHom_2 _ matrixSubmoduleZMod).symm
  obtain ⟨-, hnp, hbpImpl, hwp⟩ := monicEqSubmodule hform
  obtain ⟨-, hSubfield_5, -, hSubfield_4⟩ := mapRingHomDerivativeCondition a N (𝓞 F) (mvPolynomialAeval_29 matrixSubmoduleZMod) (PrimeFieldClosure p)
    (wittVector_23.comp σ) hN1 (by rw [inlInProof_58]; exact hbpImpl)
  rw [inlInProof_58] at hSubfield_5 hSubfield_4
  have hNLeP : N < p := (nBound_29 hstrictPullback.a1).trans_lt hkp
  by_contra hni
  rw [hform.monic.irreducible_iff_natDegree] at hni
  push Not at hni
  obtain ⟨f, g, hf, hg, hfg, rEqZero, hg0⟩ := hni fun h1 => by
    have := hform.deg; rw [h1, natDegree_one] at this; omega
  obtain ⟨hd0Impl, hcaseImpl⟩ := derivativeDistinct (PrimeFieldClosure p) p a N _ (CurvesImpl.mvPolynomialPolynomial_5 f)
      (CurvesImpl.mvPolynomialPolynomial_5 g)
    (by rw [← hfg]; exact Polynomial.map_mul _) (hf.map _) (hg.map _)
    (by unfold CurvesImpl.mvPolynomialPolynomial_5; rw [hf.natDegree_map]; omega)
    (by unfold CurvesImpl.mvPolynomialPolynomial_5; rw [hg.natDegree_map]; omega)
    hnp hNLeP hwp
  rcases hcaseImpl with ⟨u, w, hu, hw, hR, hNeInProof⟩ | ⟨x, y, hx, hy, hxy, hNeInProof⟩
  · have := hSubfield_5 hd0Impl u w hu hw hR hNeInProof; omega
  · have := hSubfield_4 x y hx hy hxy hNeInProof; omega

def arithmeticInProof_26 (cg ci : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ := cg a N d + ci a N d

theorem dataNeLog :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (matrixSubmoduleZMod : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (mvPolynomialInProof_1024 : MvPolynomial (Fin 2) (𝓞 F))
      (Λ : ℝ), 0 ≤ Λ →
      MvPolynomialMonicMonicWittVectorData_2 a N matrixSubmoduleZMod → DataImpl a N (subringInProof_40 matrixSubmoduleZMod) (α₁ : F) (β₁ : F) (mvPolynomialInProof_1024.map (algebraMap
          (𝓞 F) F)) →
      MvPolynomial.eval ![0, 1] (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) ≠ 0 →
      (∀ i m, Real.log (max 1 (house (((matrixSubmoduleZMod.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ →
      (∀ m, Real.log (max 1 (house ((mvPolynomialInProof_1024.coeff m : 𝓞 F) : F))) ≤ Λ) →
      ∃ E : ℤ, E ≠ 0 ∧ Arithmetic.intLogHeight E ≤ (arithmeticInProof_26 (arithmeticInProof_38 factorialInProof_14) arithmeticInProof_31) a N d * (1 +
          Λ) ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ E →
            explicitBoundsCurves_2 a N d < p →
          SubringLamOneLeWittVectorData a N (subringSubfield σ matrixSubmoduleZMod) (wittVector_23 (σ α₁)) (wittVector_23 (σ β₁)) (mvPolynomialInProof_1024.map
              (wittVector_23.comp σ)) := by
  intro a N d F _ _ hd matrixSubmoduleZMod α₁ β₁ mvPolynomialInProof_1024 Λ hΛ hSubMemIdeal hstrictPullback h01Impl rangeConst hValueEqZero_28 hSumIdentity_3 hclImpl
  obtain ⟨AevalCondition_6, naturalInProof_39, hAevalConditionHstrictPullback, hAevalConditionHstrictPullback_2⟩ :=
    numberFieldFinrank_2 a N d F hd matrixSubmoduleZMod α₁ β₁ mvPolynomialInProof_1024 Λ hΛ hSubMemIdeal hstrictPullback h01Impl rangeConst hValueEqZero_28 hSumIdentity_3 hclImpl
  obtain ⟨Ei, hEi, hHstrictPullbackRangeConst_3, hHstrictPullbackRangeConst_4⟩ :=
    dataNeLog_2 a N d F hd matrixSubmoduleZMod α₁ β₁ mvPolynomialInProof_1024 Λ hΛ hSubMemIdeal hstrictPullback h01Impl rangeConst
  refine ⟨AevalCondition_6 * Ei, mul_ne_zero naturalInProof_39 hEi, ?_, fun p _ σ hFinrankEqBy hkp => ?_⟩
  · calc Arithmetic.intLogHeight (AevalCondition_6 * Ei) ≤ Arithmetic.intLogHeight AevalCondition_6 + Arithmetic.intLogHeight Ei := arithmeticBound_4 _ _
      _ ≤ _ := add_le_add hAevalConditionHstrictPullback hHstrictPullbackRangeConst_3
      _ = _ := by simp only [arithmeticInProof_26, Nat.cast_add]; ring
  have hlam : mvPolynomialInProof_1024.IsHomogeneous (a - 1) :=
    isHomogeneousInProof_3 (IsFractionRing.injective (𝓞 F) F) hstrictPullback.hlam
  refine ⟨hstrictPullback.a1, hstrictPullback.N2, ?_, hlam.map _, hHstrictPullbackRangeConst_4 p σ (fun h => hFinrankEqBy (dvd_mul_of_dvd_right h AevalCondition_6)) hkp,
    hAevalConditionHstrictPullback_2 p σ (fun h => hFinrankEqBy (dvd_mul_of_dvd_left h Ei)) hkp⟩
  rw [mvPolynomialIdentity_42]
  exact mvPolynomialInProof_516 hSubMemIdeal _

end ExplicitBounds.CurvesImpl
