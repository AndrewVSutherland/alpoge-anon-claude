module
public import P.RationalPointApproximation.RationalPointSteps.NeZeroSubmoduleZModDigitsData
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.LamOneLeSqrt
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.AddBound
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.ImageSubset
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ZeroFreeHalfPlane.Field
namespace CastInjNegInjTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem injectiveGtOnePoint (k : ℕ) : Function.Injective fun v : Fin k => ((ResidueGeometry.TranscendentalAevalCondition.existsIdealMvPolynomial k v : ℤ) : L) := by
  intro a b h
  simp only [ResidueGeometry.TranscendentalAevalCondition.existsIdealMvPolynomial, Int.cast_neg, Int.cast_natCast, neg_inj, Nat.cast_inj] at h
  exact Fin.ext h

def dataCast_2 (w : PairMemDomUpperData L) {k : ℕ} (hk : 1 ≤ k) (z : Fin k → w.W.M.F) (R : ℕ) (hf : ∀ v, w.RangeStepCondition (z v))
    (hz : ∀ v, BinaryForms.IsIntegerStepWithin (z v) R) : w.SupportMonomialDataMatrixExtData k where
  toData := ResidueGeometry.TranscendentalAevalCondition.dataInProof (injectiveGtOnePoint k) z R hz
  existsIsUnitFactorial v := !![1, ((v : ℕ) : 𝓞 L); 0, 1]
  cast v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ResidueGeometry.TranscendentalAevalCondition.dataInProof, intMatrixCast, toF]
  one v := by simp [Matrix.det_fin_two]
  fin := hf
  H := k
  one_le := hk
  bound v i j := by
    have hvImpl : ((v : ℕ) : ℝ) ≤ k := by exact_mod_cast v.2.le
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    fin_cases i <;> fin_cases j
    · simpa using (show NumberField.house (((1 : ℤ) : L)) ≤ k by rw [NumberField.house_intCast]; simpa using hk')
    · simpa using (show NumberField.house ((((v : ℕ) : ℤ) : L)) ≤ k by rw [NumberField.house_intCast]; simpa using hvImpl)
    · simpa using (show NumberField.house (((0 : ℤ) : L)) ≤ k by rw [NumberField.house_intCast]; simp)
    · simpa using (show NumberField.house (((1 : ℤ) : L)) ≤ k by rw [NumberField.house_intCast]; simpa using hk')

theorem supportMonomialEqSum_3 (w : PairMemDomUpperData L) {k : ℕ} (E : w.SupportMonomialDataMatrixExtData k) (hg : ∀ v, E.existsIsUnitFactorial v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) :
    w.RangeStepCondition (E.ringHomBound ((Q : L), 1)) ∧ BinaryForms.IsIntegerStepWithin (E.ringHomBound ((Q : L), 1)) E.sumR ∧
      (E.ringHomBound ((Q : L), 1)).firstMoment = ∑ v, (E.z v).firstMoment := by
  have hoff : E.subalgebraMvPolynomial ((Q : L), 1) := IntegralBiUnionFinsetVolumeRealIocTheory.oneNeZeroSupportMonomial w.toSubmoduleMaskElimMaskData E hg hQ
  have hp0 : ((Q : L), (1 : L)) ≠ 0 := hoff.1
  refine ⟨OneLeIsGaloisTheory.imageSubset w.toSubmoduleMaskElimMaskData E hoff, ?_, ?_⟩
  · rw [← BinaryForms.Data.stepIdentityUnusedVariablesEq _ hoff]; exact BinaryForms.Data.onePointInfty _ hp0
  · rw [← BinaryForms.Data.stepIdentityUnusedVariablesEq _ hoff]; exact BinaryForms.Data.sumIdentity_3 _ hp0

theorem algebraMapBound_4 (w : PairMemDomUpperData L) {k : ℕ} (E : w.SupportMonomialDataMatrixExtData k) {R Q : ℕ} {z : w.W.M.F} {l B' : ℝ} (hk1Impl : 1 ≤ k)
    (hQ1Impl : 1 ≤ Q) (hCardLeR : (E.sumR : ℝ) = k * R) (hH : E.H = k) (hDz : ∀ v, w.heightImpl (E.z v) = w.heightImpl z)
    (hzDImpl : w.heightImpl z ≤ l * B') (hMulNonneg_3 : 0 ≤ l * B') (hc0 : 0 ≤ w.algebraMapInProof) :
    w.algebraMapHeight w.algebraMapInProof E (Q + k) ≤ w.algebraMapInProof / 1000 * (2000 * ((k : ℝ) * R + 1) ^ 2 * ((k : ℝ) * (l * B') + ((k : ℝ) * R + 1) ^ 2 *
      (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k))) := by
  have hValueEqZero_15 : (1 : ℝ) ≤ k := by exact_mod_cast hk1Impl
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1Impl
  have hR0Impl : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hLogEqMulNonneg : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hValueEqZero_15
  have hLogEqLogNonneg_8 : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQR
  unfold SubmoduleMaskElimMaskData.algebraMapHeight
  rw [Finset.sum_congr rfl (fun v _ => hDz v), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hCardLeR, hH]
  have hK1 : (1 : ℝ) ≤ (k : ℝ) * R + 1 := by nlinarith
  have hAddLePmin : (2 : ℝ) ≤ 2 * (k : ℝ) * ((k : ℝ) * R + 1) := by nlinarith
  have hLogIdentity_3 : Real.log 2 ≤ Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) := Real.log_le_log (by norm_num) hAddLePmin
  have hLogNonneg : 0 ≤ Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) := le_trans (Real.log_nonneg (by norm_num)) hLogIdentity_3
  have realInProof_53 : Real.log ((Q + k : ℕ) : ℝ) ≤ Real.log 2 + Real.log Q + Real.log k := by
    rw [← Real.log_mul (by norm_num) (by linarith), ← Real.log_mul (by positivity) (by linarith)]
    apply Real.log_le_log (by positivity)
    push_cast
    nlinarith
  have hNonZeroDivisorsEqMemNonZero : 0 ≤ Real.log ((Q + k : ℕ) : ℝ) := Real.log_nonneg (by norm_cast; omega)
  have hlinImpl : ((k : ℝ) * R + 1) * Real.log ((Q + k : ℕ) : ℝ) ≤
      ((k : ℝ) * R + 1) ^ 2 * (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k) := by
    have h1 : ((k : ℝ) * R + 1) * Real.log ((Q + k : ℕ) : ℝ) ≤ ((k : ℝ) * R + 1) ^ 2 * Real.log ((Q + k : ℕ) : ℝ) := by
      have : (k : ℝ) * R + 1 ≤ ((k : ℝ) * R + 1) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this hNonZeroDivisorsEqMemNonZero
    have h2 : ((k : ℝ) * R + 1) ^ 2 * Real.log ((Q + k : ℕ) : ℝ) ≤
        ((k : ℝ) * R + 1) ^ 2 * (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hKLePow : (k : ℝ) * w.heightImpl z ≤ k * (l * B') := mul_le_mul_of_nonneg_left hzDImpl (by positivity)
  have hMulEqMulNonneg_48 : 0 ≤ (k : ℝ) * (l * B') := mul_nonneg (by positivity) hMulNonneg_3
  have hY0Impl : 0 ≤ ((k : ℝ) * R + 1) ^ 2 * (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k) := by
    positivity
  have hinImpl : (k : ℝ) * w.heightImpl z + ((k : ℝ) * R + 1) ^ 2 * Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) +
      ((k : ℝ) * R + 1) * Real.log ((Q + k : ℕ) : ℝ) ≤
      2 * ((k : ℝ) * (l * B') + ((k : ℝ) * R + 1) ^ 2 *
        (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k)) := by
    have h3 : ((k : ℝ) * R + 1) ^ 2 * Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) ≤
        ((k : ℝ) * R + 1) ^ 2 * (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hK2 : 0 ≤ w.algebraMapInProof * ((k : ℝ) * R + 1) ^ 2 := by positivity
  calc w.algebraMapInProof * ((k : ℝ) * R + 1) ^ 2 * ((k : ℝ) * w.heightImpl z + ((k : ℝ) * R + 1) ^ 2 *
        Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + ((k : ℝ) * R + 1) * Real.log ((Q + k : ℕ) : ℝ))
      ≤ w.algebraMapInProof * ((k : ℝ) * R + 1) ^ 2 * (2 * ((k : ℝ) * (l * B') + ((k : ℝ) * R + 1) ^ 2 *
        (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k))) :=
        mul_le_mul_of_nonneg_left hinImpl hK2
    _ = _ := by ring

end CastInjNegInjTheory
end ZeroFreeHalfPlane.Field.QuantitativeImpl
