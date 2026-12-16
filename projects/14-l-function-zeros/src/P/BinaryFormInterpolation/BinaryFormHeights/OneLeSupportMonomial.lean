module
public import P.BinaryFormInterpolation.BinaryFormHeights.ToFSub2
public import P.BinaryFormInterpolation.BinaryFormHeights.SubmoduleSystemIdentity3
public import P.BinaryFormInterpolation.BinaryFormHeights.ComapAlgebraMap
public import P.BinaryFormInterpolation.BinaryFormHeights.ClogClogMonoRight
public import P.BinaryFormInterpolation.BinaryFormHeights.SubIdentity
public import P.BinaryFormInterpolation.BinaryFormHeights.SupportMonomialData
public import P.BinaryFormInterpolation.BinaryFormHeights.SupportMonomialData2
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.HeightEqRange
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights

open ArithmeticProofFramework ZeroFreeHalfPlane ZeroFreeHalfPlane.Field RadialMetricAction

namespace MulLeMulOfNonnegLeftCeilMonoTheory
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L) {k : ℕ}

theorem gamEqEvalIdentity_2 (E : h.SupportMonomialDataMatrixExtData k) (R : ℕ) (hz : ∀ v, BinaryForms.IsIntegerStepWithin (E.z v) R) :
    gam h E E.z R = IsGaloisSubTheory.subInProof_20 E (fun _ => 1) (R : ℤ) (evalIdentity k R) := by
  rw [gamEqEvalIdentity h E E.z R hz]
  simp only [IsGaloisSubTheory.subInProof_20, IsGaloisSubTheory.subInProof_26, subInProof_90, Nat.cast_one, mul_one]

theorem submoduleSystemComap (E : h.SupportMonomialDataMatrixExtData k) (R : ℕ) (hz : ∀ v, BinaryForms.IsIntegerStepWithin (E.z v) R) : h.W.IsStepGenerated (subEvalIdentity h E E.z R) := by
  have hw : h.W.IsStepGenerated (gam h E E.z R) := by
    rw [gamEqEvalIdentity_2 h E R hz]
    exact IsGaloisSubTheory.submoduleSystemFin E _ _ _
  unfold subEvalIdentity
  exact SubmoduleSystem.GeneratedBy.comap _ hw

theorem stepIdentity_92 (E : h.SupportMonomialDataMatrixExtData k) (h₀ : E.subalgebraMvPolynomial (0, 1)) (R : ℕ)
    (hz : ∀ v, BinaryForms.IsIntegerStepWithin (E.z v) (R * (fun _ : Fin k => 1) v)) {r i : ℕ} (hi : i < r) :
    IsGaloisSubTheory.subInProof_27 h i (IsGaloisSubTheory.subInProof_20 E (fun _ => 1) (R : ℤ) r) =
      (E.ringHomBound (0, 1)).step (((k * R : ℕ) : ℝ) - ((r - 1 - i : ℕ) : ℝ)) := by
  have hte := IsGaloisSubTheory.subIdentity_31 E h₀ (fun _ => 1) (R : ℤ) (e := r) (i := i) hi.le
  have hf := IsGaloisSubTheory.EmbeddingIntTheory.stepEqSubmoduleSystem E h₀ (fun _ => 1) R hz (r - 1 - i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hf
  rw [mul_comm R k] at hf
  have hr : r - 1 - i + 1 = r - i := by omega
  rw [hr] at hf
  rw [hf]
  simp only [IsGaloisSubTheory.subInProof_27, hte, IsGaloisSubTheory.toFEqSupportMonomial]

theorem rangeEqHeight (E : h.SupportMonomialDataMatrixExtData k) (h₀ : E.subalgebraMvPolynomial (0, 1)) (R : ℕ) (hz : ∀ v, BinaryForms.IsIntegerStepWithin (E.z v) R) :
    ∑ i ∈ Finset.range (evalIdentity k R), h.onePoint (IsGaloisSubTheory.subInProof_27 h i (subEvalIdentity h E E.z R)) = -h.heightImpl (E.ringHomBound (0, 1)) := by
  let E' : h.SupportMonomialDataMatrixExtData k := { E with R := fun _ => R, int := hz }
  have h₀' : E'.subalgebraMvPolynomial (0, 1) := h₀
  have hSLeUniv : E'.ringHomBound (0, 1) = E.ringHomBound (0, 1) := IsGaloisSubTheory.EmbeddingIntTheory.supportMonomialDataEq_2 E (fun _ => R) hz h₀
  have hCardLeR : E'.sumR = k * R := by simp [E', BinaryForms.Data.sumR]
  have hFinrankIdentity := ToFENNRealTheory.heightEqRange h E' (p := ((0 : L), (1 : L))) (by simp)
  rw [BinaryForms.Data.stepIdentityUnusedVariablesEq E'.toData h₀', hSLeUniv, hCardLeR] at hFinrankIdentity
  have hz1Impl : ∀ v, BinaryForms.IsIntegerStepWithin (E.z v) (R * (fun _ : Fin k => 1) v) := fun v => by simpa using hz v
  have hgr : ∀ i ∈ Finset.range (evalIdentity k R), h.onePoint (IsGaloisSubTheory.subInProof_27 h i (subEvalIdentity h E E.z R)) =
      h.onePoint ((E.ringHomBound (0, 1)).step (((k * R : ℕ) : ℝ) - ((evalIdentity k R - 1 - i : ℕ) : ℝ))) := by
    intro i hi
    rw [gamIdentity_34 h E h₀ E.z R i, gamEqEvalIdentity_2 h E R hz, stepIdentity_92 h E h₀ R hz1Impl (Finset.mem_range.1 hi)]
  have hExpIdentity_22 := Finset.sum_range_reflect
    (fun j : ℕ => h.onePoint ((E.ringHomBound (0, 1)).step (((k * R : ℕ) : ℝ) - ((j : ℕ) : ℝ)))) (evalIdentity k R)
  try dsimp only at hExpIdentity_22
  rw [Finset.sum_congr rfl hgr, hExpIdentity_22, hFinrankIdentity, Finset.sum_neg_distrib, neg_neg]
  rw [show evalIdentity k R = 2 * (k * R) by unfold evalIdentity; ring]

theorem logBound_9 (k R : ℕ) (hR : 1 ≤ R) :
    ((evalIdentity k R : ℕ) : ℝ) * (Nat.clog 2 (evalIdentity k R) : ℝ) * Real.log 2 ≤
      2 * k * (1 + Real.log (2 * k + 1) / Real.log 2) * R * Real.log (2 * R) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [evalIdentity]
  have hl2Impl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have logInProof_159 : Real.log 2 ≤ Real.log (2 * R) := Real.log_le_log (by norm_num) (by linarith)
  have hlk : 0 ≤ Real.log (2 * k + 1) := Real.log_nonneg (by linarith)
  have hHB'XIdentity : ((evalIdentity k R : ℕ) : ℝ) = 2 * k * R := by simp [evalIdentity]
  have hr2Impl : 1 < evalIdentity k R := by
    unfold evalIdentity
    rw [mul_assoc]
    have := Nat.mul_le_mul hk hR
    omega
  have hc : (Nat.clog 2 (evalIdentity k R) : ℝ) * Real.log 2 ≤ Real.log (2 * (2 * k * R)) := by
    have hp := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hr2Impl
    have hpowImpl : 2 ^ Nat.clog 2 (evalIdentity k R) ≤ 2 * evalIdentity k R := by
      rcases Nat.eq_zero_or_pos (Nat.clog 2 (evalIdentity k R)) with h0 | h0
      · rw [h0]; omega
      · have he : Nat.clog 2 (evalIdentity k R) = (Nat.clog 2 (evalIdentity k R)).pred + 1 := (Nat.succ_pred_eq_of_pos h0).symm
        rw [he, pow_succ]
        omega
    have hClogEqBy : (2 : ℝ) ^ Nat.clog 2 (evalIdentity k R) ≤ 2 * (2 * k * R) := by
      rw [← hHB'XIdentity]; exact_mod_cast hpowImpl
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hClogEqBy
  have hLogEqBy_4 : Real.log (2 * (2 * k * R)) ≤ (1 + Real.log (2 * k + 1) / Real.log 2) * Real.log (2 * R) := by
    have hsplit : Real.log (2 * (2 * (k : ℝ) * R)) = Real.log (2 * k) + Real.log (2 * R) := by
      rw [← Real.log_mul (by linarith) (by linarith)]; congr 1; ring
    have hkkImpl : Real.log (2 * (k : ℝ)) ≤ Real.log (2 * k + 1) := Real.log_le_log (by linarith) (by linarith)
    have hq : Real.log (2 * k + 1) ≤ Real.log (2 * k + 1) / Real.log 2 * Real.log (2 * R) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2Impl]
      exact mul_le_mul_of_nonneg_left logInProof_159 hlk
    have hex : (1 + Real.log (2 * k + 1) / Real.log 2) * Real.log (2 * R) =
        Real.log (2 * R) + Real.log (2 * k + 1) / Real.log 2 * Real.log (2 * R) := by ring
    rw [hsplit, hex]
    linarith
  calc ((evalIdentity k R : ℕ) : ℝ) * (Nat.clog 2 (evalIdentity k R) : ℝ) * Real.log 2
      = (2 * k * R) * ((Nat.clog 2 (evalIdentity k R) : ℝ) * Real.log 2) := by rw [hHB'XIdentity]; ring
    _ ≤ (2 * k * R) * ((1 + Real.log (2 * k + 1) / Real.log 2) * Real.log (2 * R)) :=
        mul_le_mul_of_nonneg_left (hc.trans hLogEqBy_4) (by positivity)
    _ = 2 * k * (1 + Real.log (2 * k + 1) / Real.log 2) * R * Real.log (2 * R) := by ring

end MulLeMulOfNonnegLeftCeilMonoTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem oneLeSupportMonomial_2 (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : h.SupportMonomialDataMatrixExtData k), E.H ≤ H → E.subalgebraMvPolynomial (0, 1) → ∀ R : ℕ, 1 ≤ R →
    (∀ v, BinaryForms.IsIntegerStepWithin (E.z v) R) →
      h.heightImpl (E.ringHomBound (0, 1)) ≤ -h.onePoint (subEvalIdentity h E E.z R) + C * R * Real.log (2 * R) := by
  refine ⟨2 * k * (1 + Real.log (2 * k + 1) / Real.log 2), ?_, fun E _ h₀ R hR hz => ?_⟩
  · have hl2Impl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hlk : 0 ≤ Real.log (2 * (k : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hq := div_nonneg hlk hl2Impl.le
    exact mul_nonneg (by linarith) (by linarith)
  · have hsum := MulLeMulOfNonnegLeftCeilMonoTheory.rangeEqHeight h E h₀ R hz
    have hToBlocksEqSym := IsGaloisSubTheory.ClogOfOneLtClogOneRightTheory.clogLeRange_2 (MulLeMulOfNonnegLeftCeilMonoTheory.submoduleSystemComap h E R hz)
    have hm := MulLeMulOfNonnegLeftCeilMonoTheory.logBound_9 k R hR
    rw [hsum] at hToBlocksEqSym
    linarith

end ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights
