import P.NumberFieldHouses.EffectiveCurveHeights.IteEqRightMonic
import P.NumberFieldHouses.EffectiveCurveHeights.Arithmetic2
import P.NumberFieldHouses.EffectiveCurveHeights.NatAdd
import P.NumberFieldHouses.EffectiveCurveHeights.AntidiagonalHouse
import P.NumberFieldHouses.EffectiveCurveHeights.AlgebraMapSubmatrix
import P.NumberFieldHouses.EffectiveCurveHeights.RangeCoeff
import P.NumberFieldHouses.EffectiveCurveHeights.EvalRingHom

noncomputable section
namespace Arithmetic.IntegralPoints
open NumberField Polynomial SystemLeadCondition
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

namespace NumberFieldFinrankCondition_152

theorem degMulLeMulLeft {K : Type} [CommRing K] {a N : ℕ} {G : K[X][X]} (hG : DepTauCardDepData a N G) : D.NatDegreeCoeffCondition_4 N (a * N) G :=
  ⟨hG.deg.le, fun i => (hG.wt i).trans (Nat.mul_le_mul_left a (Nat.sub_le N i))⟩

theorem submoduleInProof_351 {K : Type} [Field K] {a N : ℕ} {G : K[X][X]} (hG : DepTauCardDepData a N G) : D.submoduleInProof_3 a ((a * N : ℕ) : ℤ) G := by
  intro i hi
  have hiN : i ≤ N := by
    by_contra h
    exact hi (coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega))
  have h1 := hG.wt i
  have h2 : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel hiN]
  have h3 : (G.coeff i).natDegree + a * i ≤ a * N := by omega
  exact_mod_cast h3

theorem powBoundInProof_596 {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    D.arithmeticInProof_31 a N d ≤ (30 * a * N ^ 2 * d) ^ 10 := by
  have hw : 1 ≤ a * N ^ 2 := Nat.mul_pos (by omega) (pow_pos (by omega) 2)
  have hNN : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
  have complexInProof_7 : N ≤ a * N ^ 2 := hNN.trans (Nat.le_mul_of_pos_left _ (by omega))
  have haN : a * N ≤ a * N ^ 2 := Nat.mul_le_mul_left a hNN
  have hPowEqLeMulOfPosLeft_4 : N ^ 2 ≤ a * N ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have hMulEqOneLeIffNeZero : 1 ≤ a * N := Nat.mul_pos (by omega) (by omega)
  have e1 : N - 1 + 1 = N := by omega
  have hS : D.arithmeticInProof_36 a N ≤ 65536 * (a * N ^ 2) ^ 5 := by
    calc D.arithmeticInProof_36 a N = 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4 := rfl
      _ ≤ 64 * (2 * N) ^ 6 * (2 * (a * N)) ^ 4 := by gcongr <;> omega
      _ = 65536 * ((a * N ^ 2) ^ 4 * N ^ 2) := by ring
      _ ≤ 65536 * ((a * N ^ 2) ^ 4 * (a * N ^ 2)) := by gcongr
      _ = 65536 * (a * N ^ 2) ^ 5 := by ring
  have hR : D.arithmeticInProof_61 a N ≤ 11 * (a * N ^ 2) := by
    unfold D.arithmeticInProof_61; rw [e1]; nlinarith
  have hSubMembership : D.arithmeticInProof_63 a N ≤ 4 * (a * N ^ 2) := by
    unfold D.arithmeticInProof_63; rw [e1]; nlinarith
  have hA : (3 * N + 1) * (3 * a * N + 1) ≤ 16 * (a * N ^ 2) := by nlinarith
  have hB : (2 * N + 1) * (2 * a * N + 1) ≤ 9 * (a * N ^ 2) := by nlinarith
  have hPowEqLeSelfPow_20 : a * N ^ 2 ≤ (a * N ^ 2) ^ 5 := Nat.le_self_pow (by norm_num) _
  have hPowEqOneLePow_79 : 1 ≤ (a * N ^ 2) ^ 5 := Nat.one_le_pow _ _ hw
  calc D.arithmeticInProof_31 a N d
      = d * ((3 * N + 1) * (3 * a * N + 1) + D.arithmeticInProof_61 a N) *
          (D.arithmeticInProof_36 a N + (3 * N + 1) * (3 * a * N + 1) + D.arithmeticInProof_61 a N + 3) +
        d * ((2 * N + 1) * (2 * a * N + 1) + D.arithmeticInProof_63 a N) *
          (D.arithmeticInProof_36 a N + (2 * N + 1) * (2 * a * N + 1) + D.arithmeticInProof_63 a N + 3) := rfl
    _ ≤ d * (27 * (a * N ^ 2)) * (65566 * (a * N ^ 2) ^ 5) +
        d * (13 * (a * N ^ 2)) * (65552 * (a * N ^ 2) ^ 5) :=
      add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left d (by omega)) (by omega))
        (Nat.mul_le_mul (Nat.mul_le_mul_left d (by omega)) (by omega))
    _ = 2622458 * (d * (a * N ^ 2) ^ 6) := by ring
    _ ≤ 30 ^ 10 * (d ^ 10 * (a * N ^ 2) ^ 10) :=
      Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul (Nat.le_self_pow (by norm_num) d) (Nat.pow_le_pow_right hw (by norm_num)))
    _ = (30 * a * N ^ 2 * d) ^ 10 := by ring

end NumberFieldFinrankCondition_152

open NumberFieldFinrankCondition_152 in
theorem valueNonnegSuccLeOfLt : NumberFieldFinrankCondition_152 := by
  have h0 := D.algebraMapAlgebraicClosure_2
  have hp := D.natDegreeNatDegreeMul_2
  intro a N d F _ _ matrixSubmoduleZMod Λ hd ha hN hLe_48 hB hirr
  have hΛ : 0 ≤ Λ := hB.valueNonneg_3
  have hN1 : 1 ≤ N := by omega
  have hC : 1 ≤ D.arithmeticInProof_36 a N := Nat.succ_le_of_lt (by unfold D.arithmeticInProof_36; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (D.arithmeticInProof_36 a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ D.arithmeticInProof_36 a N); linarith
  have hEvalDistinctEqDeg : D.mvPolynomialAeval_9 (SystemLeadCondition.evalDistinct_2 a N matrixSubmoduleZMod) = matrixSubmoduleZMod := evalDistinctEqH hLe_48.deg.le hLe_48.wt
  obtain ⟨hRangeConst_2, hRangeConst⟩ := D.hcoefExp a N F (SystemLeadCondition.evalDistinct_2 a N matrixSubmoduleZMod) Λ hΛ (evalDistinct_9 hLe_48) (hB.evalDistinct_2 a N)
  rw [hEvalDistinctEqDeg] at hRangeConst_2 hRangeConst
  obtain ⟨hMatrix_22, hEtaleCoordinatesEqMulNonneg, hMatrix_26, hMatrix_27⟩ := D.algebraMapSubmatrix d F hd _ _ (D.matrixInProof_257 a N matrixSubmoduleZMod) _ hl hRangeConst_2
  obtain ⟨hFMembershipIdentity, hMatrix_23, hMatrix_25, hMatrix_28⟩ := D.algebraMapSubmatrix d F hd _ _ (D.matrixInProof_262 a N matrixSubmoduleZMod) _ hl hRangeConst
  have errInProof_15 := hLe_48.map (algebraMap (𝓞 F) F)
  obtain ⟨hSubring_7, hSubring_8⟩ := h0 D.primePrime F N (up matrixSubmoduleZMod) errInProof_15.monic errInProof_15.deg hN1 hirr
  obtain ⟨hAlgebraMap_2, -, hAlgebraMap_3, -⟩ := D.finiteDimensionalLinearMap a N (𝓞 F) matrixSubmoduleZMod F (algebraMap (𝓞 F) F) hN1 (degMulLeMulLeft errInProof_15)
  have finrankIntermediateField := hAlgebraMap_2 fun u w hu _ hR => hSubring_7 u w hu.1 hR
  have hLtOfLeOfLtIdentity_4 := hAlgebraMap_3 fun x y _ hy hxy => hSubring_8 x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨hMatrix_22 * hFMembershipIdentity, mul_ne_zero hEtaleCoordinatesEqMulNonneg hMatrix_23, ?_, ?_⟩
  · calc intLogHeight (hMatrix_22 * hFMembershipIdentity) ≤ intLogHeight hMatrix_22 + intLogHeight hFMembershipIdentity := modularFormCard.arithmeticBound _ _
      _ ≤ _ := add_le_add (hMatrix_26.trans (D.logLeAdd _ _ _ _ Λ hΛ hC))
          (hMatrix_25.trans (D.logLeAdd _ _ _ _ Λ hΛ hC))
      _ = (D.arithmeticInProof_31 a N d : ℝ) * (1 + Λ) := by unfold D.arithmeticInProof_31; push_cast; ring
      _ ≤ algebraMapIdentity a N d ^ 10 * (1 + Λ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          unfold algebraMapIdentity
          exact_mod_cast powBoundInProof_596 ha hN
  · intro p _ φ hFinrankEqBy hNLeP
    have hBoundedDegreeMemUniv : ∀ E : ℤ, ¬ (p : ℤ) ∣ E → (E : PrimeFieldClosure p) ≠ 0 := fun E hE h =>
      hE ((CharP.intCast_eq_zero_iff (PrimeFieldClosure p) p E).mp h)
    have rR := hMatrix_27 (PrimeFieldClosure p) φ (hBoundedDegreeMemUniv hMatrix_22 fun h => hFinrankEqBy (dvd_mul_of_dvd_left h hFMembershipIdentity))
    have dualInProof_5 := hMatrix_28 (PrimeFieldClosure p) φ (hBoundedDegreeMemUniv hFMembershipIdentity fun h => hFinrankEqBy (dvd_mul_of_dvd_right h hMatrix_22))
    have inlInProof_58 := hLe_48.map φ
    obtain ⟨-, hSubfield_5, -, hSubfield_4⟩ := D.finiteDimensionalLinearMap a N (𝓞 F) matrixSubmoduleZMod (PrimeFieldClosure p) φ hN1 (degMulLeMulLeft inlInProof_58)
    by_contra hni
    rw [inlInProof_58.monic.irreducible_iff_natDegree] at hni
    push Not at hni
    obtain ⟨f, g, hf, hg, hfg, rEqZero, hg0⟩ := hni fun h1 => by
      have := inlInProof_58.deg; rw [h1, natDegree_one] at this; omega
    obtain ⟨hDivNeZeroDistinct, hcaseImpl⟩ := hp D.natDegreeNatDegreeMul (PrimeFieldClosure p) p a N _ f g hfg.symm hf hg (by omega) (by omega)
      inlInProof_58.deg hNLeP (submoduleInProof_351 inlInProof_58)
    rcases hcaseImpl with ⟨u, w, hu, hw', hR, hNeInProof⟩ | ⟨x, y, hx, hy, hxy, hNeInProof⟩
    · have := hSubfield_5 hDivNeZeroDistinct u w hu hw' hR hNeInProof; omega
    · have := hSubfield_4 x y hx hy hxy hNeInProof; omega

end Arithmetic.IntegralPoints
