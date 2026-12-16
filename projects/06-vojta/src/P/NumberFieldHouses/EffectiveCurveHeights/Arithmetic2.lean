import P.NumberFieldHouses.EffectiveCurveHeights.AlgebraMapAlgebraicClosure
import P.NumberFieldHouses.EffectiveCurveHeights.MvPolynomialFractionRing
import P.NumberFieldHouses.EffectiveCurveHeights.Arithmetic

noncomputable section
namespace Arithmetic.D
open NumberField Polynomial ArithmeticProofFramework
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

def arithmeticInProof_31 (a N d : ℕ) : ℕ :=
  d * ((3 * N + 1) * (3 * a * N + 1) + arithmeticInProof_61 a N) *
      (arithmeticInProof_36 a N + (3 * N + 1) * (3 * a * N + 1) + arithmeticInProof_61 a N + 3) +
    d * ((2 * N + 1) * (2 * a * N + 1) + arithmeticInProof_63 a N) *
      (arithmeticInProof_36 a N + (2 * N + 1) * (2 * a * N + 1) + arithmeticInProof_63 a N + 3)

theorem mvPolynomialEqMapRingHom_3 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) :
    mvPolynomialAeval_9 (G.map (MvPolynomial.map φ)) = (mvPolynomialAeval_9 G).map (mapRingHom φ) := by
  unfold mvPolynomialAeval_9
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp
  · fin_cases i <;> simp

theorem monicEqSubmodule {K : Type} [Field K] {a N : ℕ} {G : (subringInProof_4 K)[X]} (hG : SubfieldWittVectorCondition a N G) :
    (aevalNeZero G).Monic ∧ (aevalNeZero G).natDegree = N ∧ NatDegreeCoeffCondition_4 N (a * N) (aevalNeZero G) ∧ submoduleInProof_3 a (a * N : ℕ) (aevalNeZero G) := by
  have hc : ∀ i, (aevalNeZero G).coeff i ≠ 0 → i ≤ N ∧ ((aevalNeZero G).coeff i).natDegree ≤ a * (N - i) := by
    intro i hi
    have hiN : i ≤ N := by
      by_contra h
      exact hi (coeff_eq_zero_of_natDegree_lt (by rw [natDegreeEqN hG]; omega))
    exact ⟨hiN, by rw [coeffIdentity_33]; exact natDegreeLeD_6 (hG.hom i hiN)⟩
  refine ⟨monicInProof_9 hG, natDegreeEqN hG, ⟨(natDegreeEqN hG).le, fun i => ?_⟩, fun i hi => ?_⟩
  · by_cases h : (aevalNeZero G).coeff i = 0
    · rw [h, natDegree_zero]; exact Nat.zero_le _
    · obtain ⟨h1, h2⟩ := hc i h
      exact h2.trans (Nat.mul_le_mul_left a (Nat.sub_le N i))
  · obtain ⟨h1, h2⟩ := hc i hi
    have : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel h1]
    have h3 : ((aevalNeZero G).coeff i).natDegree + a * i ≤ a * N := by omega
    exact_mod_cast h3

theorem nBound_29 {a N d : ℕ} (ha : 1 ≤ a) : N ≤ primeWittVector a N d := by
  have h1 : N ≤ N ^ 4 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · exact Nat.le_self_pow (by norm_num) N
  have h2 : N ^ 4 ≤ a ^ 2 * N ^ 4 := Nat.le_mul_of_pos_left _ (by positivity)
  unfold primeWittVector primeWittVector_2
  nlinarith

theorem logLeAdd (d m n C : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) (hC : 1 ≤ C) :
    (d : ℝ) * ((m : ℝ) + n) * ((2 * Λ + Real.log C) + Real.log ((m : ℝ) + n + 1)) ≤
      ((d * (m + n) * (C + m + n + 3) : ℕ) : ℝ) * (1 + Λ) := by
  have h1 : Real.log C ≤ C := Real.log_le_self (by positivity)
  have h2 : Real.log ((m : ℝ) + n + 1) ≤ (m : ℝ) + n + 1 := Real.log_le_self (by positivity)
  have hd : (0 : ℝ) ≤ (d : ℝ) * ((m : ℝ) + n) := by positivity
  have h3 : (2 * Λ + Real.log C) + Real.log ((m : ℝ) + n + 1) ≤ ((C : ℝ) + m + n + 3) * (1 + Λ) := by
    have : (0 : ℝ) ≤ ((C : ℝ) + m + n + 1) * Λ := by positivity
    nlinarith
  push_cast
  calc (d : ℝ) * ((m : ℝ) + n) * ((2 * Λ + Real.log C) + Real.log ((m : ℝ) + n + 1))
      ≤ (d : ℝ) * ((m : ℝ) + n) * (((C : ℝ) + m + n + 3) * (1 + Λ)) := mul_le_mul_of_nonneg_left h3 hd
    _ = _ := by ring

theorem mvPolynomialInProof_309 {K L : Type} [Field K] [Field L] (f : K →+* L) {a N : ℕ} {G : (subringInProof_4 K)[X]} (hG : SubfieldWittVectorCondition a N G) :
    SubfieldWittVectorCondition a N (G.map (MvPolynomial.map f)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.deg]
  hom i hi := by rw [Polynomial.coeff_map]; exact (hG.hom i hi).map f

theorem hstrictPullbackRangeConst_2 (hb : MapRingHomDerivativeCondition) (hs : NumberFieldMvPolynomialCondition_99) (hr : NumberFieldFinrankCondition_82) (hk : IsAlgClosedCharZeroCondition_12) (hw : MonicNatDegreeCondition_4) :
    NumberFieldFinrankCondition_113 arithmeticInProof_31 := by
  have h0 := algebraMapAlgebraicClosure_2
  have hp := natDegreeNatDegreeMul_2
  intro a N d F _ _ hd matrixSubmoduleZMod α₁ β₁ mvPolynomialInProof_1024 Λ hΛ hSubMemIdeal hstrictPullback h01Impl rangeConst
  have hN1 : 1 ≤ N := by have := hstrictPullback.N2; omega
  have hC : 1 ≤ arithmeticInProof_36 a N := Nat.succ_le_of_lt (by unfold arithmeticInProof_36; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (arithmeticInProof_36 a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ arithmeticInProof_36 a N); linarith
  obtain ⟨hRangeConst_2, hRangeConst⟩ := hs a N F matrixSubmoduleZMod Λ hΛ hSubMemIdeal rangeConst
  obtain ⟨hMatrix_22, hEtaleCoordinatesEqMulNonneg, hMatrix_26, hMatrix_27⟩ := hr d F hd _ _ (matrixInProof_257 a N (mvPolynomialAeval_9 matrixSubmoduleZMod)) _ hl hRangeConst_2
  obtain ⟨hFMembershipIdentity, hMatrix_23, hMatrix_25, hMatrix_28⟩ := hr d F hd _ _ (matrixInProof_262 a N (mvPolynomialAeval_9 matrixSubmoduleZMod)) _ hl hRangeConst
  have hAlgebraMapIdentity_88 : SubfieldWittVectorCondition a N (subringInProof_40 matrixSubmoduleZMod) := hSubMemIdeal.algebraMapIdentity_11 (algebraMap (𝓞 F) F)
  have errInProof_15 : (mvPolynomialAeval_9 matrixSubmoduleZMod).map (mapRingHom (algebraMap (𝓞 F) F)) = aevalNeZero (subringInProof_40 matrixSubmoduleZMod) := (mvPolynomialEqMapRingHom_3 _ matrixSubmoduleZMod).symm
  obtain ⟨isHomogeneousGt, hAddBound_16, hbF, -⟩ := monicEqSubmodule hAlgebraMapIdentity_88
  have hMvPolynomialIdentity_75 := mvPolynomialInProof_309 (algebraMap F (AlgebraicClosure F)) hAlgebraMapIdentity_88
  have hHstrictPullbackIdentity_3 := irreducibleInProof hMvPolynomialIdentity_75 hstrictPullback.vanishingIdealEqIdeal
  have hMvPolynomialIdentity_77 : aevalNeZero ((subringInProof_40 matrixSubmoduleZMod).map (MvPolynomial.map (algebraMap F (AlgebraicClosure F)))) =
      (aevalNeZero (subringInProof_40 matrixSubmoduleZMod)).map (mapRingHom (algebraMap F (AlgebraicClosure F))) := mvPolynomialEqMapRingHom_3 _ _
  rw [hMvPolynomialIdentity_77] at hHstrictPullbackIdentity_3
  obtain ⟨hSubring_7, hSubring_8⟩ := h0 hk F N (aevalNeZero (subringInProof_40 matrixSubmoduleZMod)) isHomogeneousGt hAddBound_16 hN1 hHstrictPullbackIdentity_3
  obtain ⟨hAlgebraMap_2, -, hAlgebraMap_3, -⟩ := hb a N (𝓞 F) (mvPolynomialAeval_9 matrixSubmoduleZMod) F (algebraMap (𝓞 F) F) hN1 (by rw [errInProof_15]; exact hbF)
  rw [errInProof_15] at hAlgebraMap_2 hAlgebraMap_3
  have finrankIntermediateField := hAlgebraMap_2 fun u w hu _ hR => hSubring_7 u w hu.1 hR
  have hLtOfLeOfLtIdentity_4 := hAlgebraMap_3 fun x y _ hy hxy => hSubring_8 x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨hMatrix_22 * hFMembershipIdentity, mul_ne_zero hEtaleCoordinatesEqMulNonneg hMatrix_23, ?_, ?_⟩
  · calc intLogHeight (hMatrix_22 * hFMembershipIdentity) ≤ intLogHeight hMatrix_22 + intLogHeight hFMembershipIdentity := modularFormCard.arithmeticBound _ _
      _ ≤ _ := add_le_add (hMatrix_26.trans (logLeAdd _ _ _ _ Λ hΛ hC)) (hMatrix_25.trans (logLeAdd _ _ _ _ Λ hΛ hC))
      _ = (arithmeticInProof_31 a N d : ℝ) * (1 + Λ) := by unfold arithmeticInProof_31; push_cast; ring
  · intro p _ σ hFinrankEqBy hkp
    have hBoundedDegreeMemUniv : ∀ E : ℤ, ¬ (p : ℤ) ∣ E → (E : PrimeFieldClosure p) ≠ 0 := fun E hE h =>
      hE ((CharP.intCast_eq_zero_iff (PrimeFieldClosure p) p E).mp h)
    have rR := hMatrix_27 (PrimeFieldClosure p) (isReducedIdeal.comp σ) (hBoundedDegreeMemUniv hMatrix_22 fun h => hFinrankEqBy (dvd_mul_of_dvd_left h hFMembershipIdentity))
    have dualInProof_5 := hMatrix_28 (PrimeFieldClosure p) (isReducedIdeal.comp σ) (hBoundedDegreeMemUniv hFMembershipIdentity fun h => hFinrankEqBy (dvd_mul_of_dvd_right h hMatrix_22))
    have hSubringSubfieldIdentity : SubfieldWittVectorCondition a N (subringSubfield σ matrixSubmoduleZMod) := by rw [mvPolynomialIdentity_42]; exact hSubMemIdeal.algebraMapIdentity_11 _
    have inlInProof_58 : (mvPolynomialAeval_9 matrixSubmoduleZMod).map (mapRingHom (isReducedIdeal.comp σ)) = aevalNeZero (subringSubfield σ matrixSubmoduleZMod) := by
      rw [mvPolynomialIdentity_42]; exact (mvPolynomialEqMapRingHom_3 _ matrixSubmoduleZMod).symm
    obtain ⟨-, hnp, hbpImpl, hwp⟩ := monicEqSubmodule hSubringSubfieldIdentity
    obtain ⟨-, hSubfield_5, -, hSubfield_4⟩ := hb a N (𝓞 F) (mvPolynomialAeval_9 matrixSubmoduleZMod) (PrimeFieldClosure p) (isReducedIdeal.comp σ) hN1 (by rw [inlInProof_58]; exact hbpImpl)
    rw [inlInProof_58] at hSubfield_5 hSubfield_4
    have hNLeP : N < p := lt_of_le_of_lt (nBound_29 hstrictPullback.a1) hkp
    by_contra hni
    rw [hSubringSubfieldIdentity.monic.irreducible_iff_natDegree] at hni
    push Not at hni
    obtain ⟨f, g, hf, hg, hfg, rEqZero, hg0⟩ := hni fun h1 => by
      have := hSubringSubfieldIdentity.deg; rw [h1, natDegree_one] at this; omega
    have hfac : aevalNeZero (subringSubfield σ matrixSubmoduleZMod) = aevalNeZero f * aevalNeZero g := by rw [← hfg]; exact Polynomial.map_mul _
    obtain ⟨hDivNeZeroDistinct, hcaseImpl⟩ := hp hw (PrimeFieldClosure p) p a N _ (aevalNeZero f) (aevalNeZero g) hfac (hf.map _) (hg.map _)
      (by unfold aevalNeZero; rw [hf.natDegree_map]; omega) (by unfold aevalNeZero; rw [hg.natDegree_map]; omega) hnp hNLeP hwp
    rcases hcaseImpl with ⟨u, w, hu, hw', hR, hNeInProof⟩ | ⟨x, y, hx, hy, hxy, hNeInProof⟩
    · have := hSubfield_5 hDivNeZeroDistinct u w hu hw' hR hNeInProof; omega
    · have := hSubfield_4 x y hx hy hxy hNeInProof; omega

end Arithmetic.D
