import P.NumberFieldHouses.EffectiveCurveHeights.Shift
import P.NumberFieldHouses.EffectiveCurveHeights.FoundationsLemmas
import P.NumberFieldHouses.EffectiveCurveHeights.NatAdd
import P.NumberFieldHouses.EffectiveCurveHeights.AntidiagonalHouse

noncomputable section
namespace Arithmetic.EffectiveCurveHeights
open NumberField Polynomial D

theorem lamAbcStatement {c1 c3Impl ofNatCond_2 : ℕ → ℕ → ℕ → ℕ} (h1 : NumberFieldFinrankCondition_57 c1) (h3 : NumberFieldFinrankCondition_212 c3Impl)
    (h4 : ArithmeticCondition_308 c1 c3Impl ofNatCond_2) (h5 : NumberFieldFinrankCondition_77 ofNatCond_2) : NumberFieldFinrankCondition_130 (D.arithmeticInProof_8 c1 c3Impl ofNatCond_2) := by
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst hbig hJt
  obtain ⟨hd1Impl, hX1, hXD, hsmImpl⟩ := h1 a N d F hd G α β lam hD s t hst
  have hCardEqBy_7 : ((D.arithmeticInProof_8 c1 c3Impl ofNatCond_2 a N d * (0 + Q + 1) : ℕ) : ℝ) * supportCoeffAbcStatement G α β lam < AbcStatement.ht t := by
    rw [zero_add]
    exact hbig
  have cardInProof_126 : c1 a N d ≤ D.arithmeticInProof_8 c1 c3Impl ofNatCond_2 a N d * (0 + Q + 1) :=
    le_trans (Nat.le_succ _) (addBound_208 c1 c3Impl ofNatCond_2 a N d 0 Q).2.2.2.1
  have hcR : (c1 a N d : ℝ) * supportCoeffAbcStatement G α β lam ≤
      ((D.arithmeticInProof_8 c1 c3Impl ofNatCond_2 a N d * (0 + Q + 1) : ℕ) : ℝ) * supportCoeffAbcStatement G α β lam :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast cardInProof_126) (by linarith)
  rcases hsmImpl with finsuppSingle_53 | ⟨matrixSubmoduleZMod, α₁, β₁, mvPolynomialInProof_1024, m0, z, hSubMemIdeal, hstrictPullback, rangeConst, hValueEqZero_28, hSumIdentity_3, hclImpl, hcmImpl, hInrIdentity_3, hz, hlo, hupImpl, hm0, hz0Impl,
    h01Impl, hxz⟩
  · exfalso
    linarith
  have hΛ : 0 ≤ (c1 a N d : ℝ) * supportCoeffAbcStatement G α β lam := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hL : 0 ≤ AbcStatement.ht t + c1 a N d * supportCoeffAbcStatement G α β lam := by linarith
  obtain ⟨E₃, hMap_3, hHstrictPullbackRangeConst, hHstrictPullbackRangeConst_2⟩ := h3 a N d F hd matrixSubmoduleZMod α₁ β₁ mvPolynomialInProof_1024 _ hΛ hSubMemIdeal hstrictPullback h01Impl rangeConst hValueEqZero_28 hSumIdentity_3 hclImpl
  have hLogEqBy_6 : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ AbcStatement.ht t + c1 a N d * supportCoeffAbcStatement G α β lam := by
    simpa [wt] using hz 0
  have hLogEqBy_12 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ AbcStatement.ht t + c1 a N d * supportCoeffAbcStatement G α β lam := by
    simpa [wt] using hz 2
  obtain ⟨E, hE0, hRangeConst_3, hLENeZero, hMaxEqBy⟩ := h5 a N d F hd matrixSubmoduleZMod m0 z E₃ _ _ hΛ hL hMap_3 hSubMemIdeal rangeConst hcmImpl hLogEqBy_6 hLogEqBy_12 hm0 hz0Impl h01Impl hxz
    (fun q => (hInrIdentity_3 q).2.2)
  obtain ⟨hIdealEqBy, -, hQLeX, hQc, inlInProof_57, hMulEqDivMulCancel, hLogIdentity_50, valuationInProof_89, hLogLeLx, hCastNonnegIdentity, hHouse_13⟩ :=
    h4 a N d 0 Q hD.a1 hD.N2 hd1Impl (supportCoeffAbcStatement G α β lam) (AbcStatement.ht t) (intLogHeight (Algebra.norm ℤ (z 0))) (intLogHeight E) hX1 hCardEqBy_7 hlo hupImpl
      (by linarith)
  have hm1 : (1 : ℝ) ≤ ((10 * max a d : ℕ) : ℝ) := by
    have := le_max_left a d
    have := hD.a1
    exact_mod_cast (by omega : 1 ≤ 10 * max a d)
  have hJJ : (J₀ : ℝ) ≤ ((10 * max a d : ℕ) : ℝ) * AbcStatement.ht t :=
    le_trans hJt (le_mul_of_one_le_left (le_trans (Nat.cast_nonneg J₀) hJt) hm1)
  generalize ((10 * max a d : ℕ) : ℝ) * AbcStatement.ht t = J at *
  generalize (AbcStatement.ht t + c1 a N d * supportCoeffAbcStatement G α β lam) / J = τ at *
  refine ⟨J, matrixSubmoduleZMod, m0, z, τ, E, hJJ, ?_, inlInProof_57, ?_, ?_, hLogLeLx, hCastNonnegIdentity, hE0, hHouse_13, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left hXD (Nat.cast_nonneg Q)) hQLeX
  · intro l
    constructor
    · calc Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ wt a l * (AbcStatement.ht t + c1 a N d * supportCoeffAbcStatement G α β lam) := hz l
        _ = _ := by linear_combination (-(wt a l)) * hMulEqDivMulCancel
    · fin_cases l <;> simp [wt] <;> linarith
  · intro i
    refine ⟨(hInrIdentity_3 i).1, fun m => ?_, (hInrIdentity_3 i).2.2⟩
    exact le_trans (mul_le_mul_of_nonneg_left ((hInrIdentity_3 i).2.1 m) (Nat.cast_nonneg Q)) hQc
  · intro p _ σ hPDvdM hkp
    obtain ⟨hFinrankBoundEqNormIdentity, hMapDivIdentity, hSubNeSubNeZero_5, hx', hm', hEvalIdentity_2⟩ := hMaxEqBy p σ hPDvdM
    have hp3 : ¬ (p : ℤ) ∣ E₃ := fun h => hPDvdM (dvd_trans h hRangeConst_3)
    exact ⟨_, _, _, hFinrankBoundEqNormIdentity, hHstrictPullbackRangeConst_2 p σ hp3 hkp, hMapDivIdentity, hSubNeSubNeZero_5, hx', hm', hEvalIdentity_2⟩

theorem hcoefExpPrimePrime : FactorialCondition_20 := fun hs hq =>
  lamAbcStatement (lamLogNonneg (lamFinrankPos hs) hq)
    (hstrictPullbackRangeConst (hstrictPullbackRangeConst_3 algebraMapSubmatrix normIdentityMvPolynomial hs)
      (hstrictPullbackRangeConst_2 finiteDimensionalLinearMap hcoefExp algebraMapSubmatrix primePrime natDegreeNatDegreeMul))
    (addBoundMaxBound _ _ _) (rangeConstDerivative normIdentityMvPolynomial hs)

end Arithmetic.EffectiveCurveHeights
