module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.GaloisGeometryBaseChange.MatrixProductPolynomials.Matrix
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.LogCardLeAdd
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.LamLeHeight
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.ExistsAlgebraMapMatrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework
namespace HcomapToFTheory
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem heightNonneg_5 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k),
    -∑ v, h.heightImpl (E.z v) - c * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * (E.sumR + 1)) ≤ h.onePoint (E.sections (2 * E.sumR)) := by
  obtain ⟨algebraMapInProof, hAlgebraMapLeT, hnorm⟩ := DualBasisDualBasisFlipDualBasisTheory.existsAlgebraMapMatrix h
  set K0 : ℝ := 2 * Real.log algebraMapInProof + 18 * Real.log 12 + 18 * Real.log (Fintype.card h.D) with hK0
  have hLogEqLogNonneg_91 : 0 ≤ Real.log algebraMapInProof := Real.log_nonneg hAlgebraMapLeT
  have hLogEqLogNonneg_3 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  have hLogEqBy_52 : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  have hShift : 0 ≤ K0 := by rw [hK0]; linarith
  have hl2Impl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : 0 ≤ K0 / Real.log 2 := div_nonneg hShift hl2Impl.le
  refine ⟨K0 / Real.log 2 + 22, by linarith, fun {k} E => ?_⟩
  set X : ℝ := Real.log (2 * E.H * (E.sumR + 1)) with hX
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hr0 : (0 : ℝ) ≤ E.sumR := Nat.cast_nonneg _
  have hpos : 0 < 2 * (E.H : ℝ) * (E.sumR + 1) := by positivity
  have hX2 : Real.log 2 ≤ X := Real.log_le_log (by norm_num) (by nlinarith)
  have hClosedBallMembership : 0 ≤ X := le_trans hl2Impl.le hX2
  obtain ⟨lamInProof_78, hHcomap_4⟩ := SumSigmaSumUnivEqSumRangeTheory.lamLeHeight h E
  have hCoeffInProof_16 : E.sections (2 * E.sumR) = (RedDisjointEmptyLeftTheory.lam E.z E.R).comap (toF (matrixInProof_182 E.existsIsUnitFactorial E.R (2 * E.sumR))) :=
    lamIdentity_13 (algebraMap (𝓞 L) L) E.toData E.existsIsUnitFactorial (fun v => E.cast v) E.one (2 * E.sumR)
  have logMax_18 : ∀ i j, NumberField.house ((matrixInProof_182 E.existsIsUnitFactorial E.R (2 * E.sumR) i j : 𝓞 L) : L) ≤
      (2 * (E.H : ℝ)) ^ (2 * E.sumR - 1) :=
    fun i j => numberFieldLePow E.existsIsUnitFactorial (H := (E.H : ℝ)) (fun v i j => E.bound v i j) E.R (2 * E.sumR) i j
  have hN1 : (1 : ℝ) ≤ algebraMapInProof * (2 * (E.H : ℝ)) ^ (2 * E.sumR - 1) := by
    have : (1 : ℝ) ≤ (2 * (E.H : ℝ)) ^ (2 * E.sumR - 1) := one_le_pow₀ (by linarith)
    nlinarith
  have hcomap := Ext.submoduleBound_9 h.toExt (RedDisjointEmptyLeftTheory.lam E.z E.R) lamInProof_78 (matrixInProof_182 E.existsIsUnitFactorial E.R (2 * E.sumR)) hN1
    (hnorm (matrixInProof_182 E.existsIsUnitFactorial E.R (2 * E.sumR)) _ logMax_18)
  have hcard : Fintype.card (RedDisjointEmptyLeftTheory.TruncCarrier E.R) = 2 * E.sumR := RedDisjointEmptyLeftTheory.cardEqSum_2 _
  rw [hcard, Fintype.card_fin] at hcomap
  push_cast at hcomap
  rw [hCoeffInProof_16]
  have hLogBound_38 : Real.log (algebraMapInProof * (2 * (E.H : ℝ)) ^ (2 * E.sumR - 1)) ≤ Real.log algebraMapInProof + 2 * (E.sumR : ℝ) * X := by
    have hLogEqLogLeLog_2 : 0 < 2 * (E.H : ℝ) := by linarith
    rw [Real.log_mul (by linarith) (pow_ne_zero _ hLogEqLogLeLog_2.ne'), Real.log_pow]
    have hl : Real.log (2 * (E.H : ℝ)) ≤ X := Real.log_le_log hLogEqLogLeLog_2 (by nlinarith)
    have hAlgebraMapNeZero : 0 ≤ Real.log (2 * (E.H : ℝ)) := Real.log_nonneg (by linarith)
    have hc : ((2 * E.sumR - 1 : ℕ) : ℝ) ≤ 2 * (E.sumR : ℝ) := by
      have : 2 * E.sumR - 1 ≤ 2 * E.sumR := Nat.sub_le _ _
      exact_mod_cast this
    have hc0 : (0 : ℝ) ≤ ((2 * E.sumR - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hmgImpl : lamBinEntropy (2 * E.sumR + 2 * (2 * E.sumR)) ≤ 6 * (E.sumR : ℝ) * (Real.log 12 + X) := by
    unfold lamBinEntropy
    have he : ((2 * E.sumR + 2 * (2 * E.sumR) : ℕ) : ℝ) = 6 * (E.sumR : ℝ) := by push_cast; ring
    rw [he]
    rcases Nat.eq_zero_or_pos E.sumR with h0 | h0
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ E.sumR := by exact_mod_cast h0
      have hle : Real.log (2 * (6 * (E.sumR : ℝ))) ≤ Real.log 12 + X := by
        rw [hX, ← Real.log_mul (by norm_num) hpos.ne']
        exact Real.log_le_log (by positivity) (by nlinarith)
      exact mul_le_mul_of_nonneg_left      hle (by positivity)
  have hcoordEach : 2 * (E.sumR : ℝ) * Real.log (algebraMapInProof * (2 * (E.H : ℝ)) ^ (2 * E.sumR - 1)) ≤
      2 * (E.sumR : ℝ) * (Real.log algebraMapInProof + 2 * (E.sumR : ℝ) * X) :=
    mul_le_mul_of_nonneg_left hLogBound_38 (by positivity)
  have hscalarImpl : (E.sumR : ℝ) ≤ (E.sumR : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos E.sumR with h0 | h0
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ E.sumR := by exact_mod_cast h0
      nlinarith
  have FrameCondition_2 : K0 ≤ K0 / Real.log 2 * X := by
    have := mul_le_mul_of_nonneg_left hX2 hq
    rwa [div_mul_cancel₀ _ hl2Impl.ne'] at this
  have submonoidInProof : (E.sumR : ℝ) * K0 ≤ (E.sumR : ℝ) ^ 2 * (K0 / Real.log 2 * X) :=
    le_trans (mul_le_mul_of_nonneg_right hscalarImpl hShift) (mul_le_mul_of_nonneg_left FrameCondition_2 (by positivity))
  have G2 : (E.sumR : ℝ) * X ≤ (E.sumR : ℝ) ^ 2 * X := mul_le_mul_of_nonneg_right hscalarImpl hClosedBallMembership
  have MvPolynomialIdealCondition : (E.sumR : ℝ) * Real.log 12 * 18 + (E.sumR : ℝ) * Real.log (Fintype.card h.D) * 18 +
      (E.sumR : ℝ) * Real.log algebraMapInProof * 2 = (E.sumR : ℝ) * K0 := by rw [hK0]; ring
  nlinarith [hcoordEach, hmgImpl, submonoidInProof, G2, MvPolynomialIdealCondition, hHcomap_4, hcomap]

end HcomapToFTheory
end ZeroFreeHalfPlane.Field
