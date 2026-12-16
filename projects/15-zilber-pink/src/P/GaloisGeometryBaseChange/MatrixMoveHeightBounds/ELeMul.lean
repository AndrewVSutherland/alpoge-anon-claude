module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.HeightLog
public import P.GaloisGeometryBaseChange.MatrixProductPolynomials.Matrix
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.LogCardLeAdd
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.LamLeHeight
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.ExistsAlgebraMapMatrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroFreeHalfPlane.Field.ToFENNRealTheory.ToFOneLeTheory
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0

namespace ToFToExtTheory

theorem logBound_65 (H dEqAdd : ℕ) (hH : 1 ≤ H) :
    Real.log 2 ≤ Real.log (2 * H * ((dEqAdd : ℝ) + 1)) := by
  have expInProof_149 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have dirInProof_9 : (0 : ℝ) ≤ dEqAdd := Nat.cast_nonneg _
  exact Real.log_le_log (by norm_num) (by nlinarith)

theorem xLeLog (H dEqAdd : ℕ) (hH : 1 ≤ H) {x : ℝ} (hx : 0 ≤ x) :
    x ≤ x / Real.log 2 * Real.log (2 * H * ((dEqAdd : ℝ) + 1)) := by
  have hl2Impl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 := logBound_65 H dEqAdd hH
  calc x = x / Real.log 2 * Real.log 2 := by rw [div_mul_cancel₀ _ hl2Impl.ne']
    _ ≤ x / Real.log 2 * Real.log (2 * H * ((dEqAdd : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg hx hl2Impl.le)

theorem logBound_382 (H dEqAdd e : ℕ) (hH : 1 ≤ H) (he : e - 1 ≤ 2 * dEqAdd) {algebraMapInProof : ℝ} (hAlgebraMapLeT : 1 ≤ algebraMapInProof) :
    ((2 * dEqAdd : ℕ) : ℝ) * Real.log (algebraMapInProof * (2 * (H : ℝ)) ^ (e - 1)) ≤
      2 * (Real.log algebraMapInProof / Real.log 2) * (((dEqAdd : ℝ) + 1) ^ 2 * Real.log (2 * H * ((dEqAdd : ℝ) + 1))) +
        4 * (((dEqAdd : ℝ) + 1) ^ 2 * Real.log (2 * H * ((dEqAdd : ℝ) + 1))) := by
  have expInProof_149 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have dirInProof_9 : (0 : ℝ) ≤ dEqAdd := Nat.cast_nonneg _
  set ℓ := Real.log (2 * H * ((dEqAdd : ℝ) + 1)) with hℓ
  have hValueNonneg_25 : 0 ≤ ℓ := le_trans (Real.log_nonneg (by norm_num)) (logBound_65 H dEqAdd hH)
  have hLeadingCoeffNeLeadingCoeffNeZero : 0 ≤ Real.log algebraMapInProof := Real.log_nonneg hAlgebraMapLeT
  have hOneLe := xLeLog H dEqAdd hH hLeadingCoeffNeLeadingCoeffNeZero
  rw [← hℓ] at hOneLe
  have hLogBound_38 : Real.log (algebraMapInProof * (2 * (H : ℝ)) ^ (e - 1)) =
      Real.log algebraMapInProof + ((e - 1 : ℕ) : ℝ) * Real.log (2 * (H : ℝ)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have he1 : ((e - 1 : ℕ) : ℝ) ≤ 2 * dEqAdd := by exact_mod_cast he
  have hLogEqLogNonneg_54 : 0 ≤ Real.log (2 * (H : ℝ)) := Real.log_nonneg (by linarith)
  have hLogEqLogNonneg_35 : Real.log (2 * (H : ℝ)) ≤ ℓ := Real.log_le_log (by linarith) (by nlinarith)
  have q2Impl : ((e - 1 : ℕ) : ℝ) * Real.log (2 * (H : ℝ)) ≤ (2 * dEqAdd) * ℓ :=
    mul_le_mul he1 hLogEqLogNonneg_35 hLogEqLogNonneg_54 (by positivity)
  have q3Impl := mul_le_mul_of_nonneg_left q2Impl (by positivity : (0 : ℝ) ≤ 2 * dEqAdd)
  have q1Impl := mul_le_mul_of_nonneg_left hOneLe (by positivity : (0 : ℝ) ≤ 2 * dEqAdd)
  have hA0Impl : 0 ≤ Real.log algebraMapInProof / Real.log 2 := div_nonneg hLeadingCoeffNeLeadingCoeffNeZero (Real.log_pos (by norm_num)).le
  have q4Impl : (dEqAdd : ℝ) * (Real.log algebraMapInProof / Real.log 2 * ℓ) ≤ ((dEqAdd : ℝ) + 1) ^ 2 * (Real.log algebraMapInProof / Real.log 2 * ℓ) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have q5 : (dEqAdd : ℝ) * dEqAdd * ℓ ≤ ((dEqAdd : ℝ) + 1) ^ 2 * ℓ :=
    mul_le_mul_of_nonneg_right (by nlinarith) hValueNonneg_25
  rw [hLogBound_38]; push_cast
  linarith only [q1Impl, q3Impl, q4Impl, q5]

theorem logBound_9 (H dEqAdd e : ℕ) (hH : 1 ≤ H) (he1 : 1 ≤ e) (he2Impl : e ≤ 2 * dEqAdd) :
    3 * lamBinEntropy (e + 2 * (2 * dEqAdd)) ≤ 72 * (((dEqAdd : ℝ) + 1) ^ 2 * Real.log (2 * H * ((dEqAdd : ℝ) + 1))) := by
  have expInProof_149 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have dirInProof_9 : (0 : ℝ) ≤ dEqAdd := Nat.cast_nonneg _
  have hLogBoundIdentity_5 := logBound_65 H dEqAdd hH
  set ℓ := Real.log (2 * H * ((dEqAdd : ℝ) + 1)) with hℓ
  have hValueNonneg_25 : 0 ≤ ℓ := le_trans (Real.log_nonneg (by norm_num)) hLogBoundIdentity_5
  have hm1 : (1 : ℝ) ≤ (e : ℝ) + 2 * (2 * dEqAdd) := by
    have : (1 : ℝ) ≤ e := by exact_mod_cast he1
    linarith
  have realInProof_44 : (e : ℝ) + 2 * (2 * dEqAdd) ≤ 6 * ((dEqAdd : ℝ) + 1) := by
    have : (e : ℝ) ≤ 2 * dEqAdd := by exact_mod_cast he2Impl
    linarith
  have h8Impl : Real.log (8 * (2 * H * ((dEqAdd : ℝ) + 1))) = 3 * Real.log 2 + ℓ := by
    rw [Real.log_mul (by norm_num) (by positivity), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast; ring
  have hle : Real.log (2 * ((e : ℝ) + 2 * (2 * dEqAdd))) ≤ Real.log (8 * (2 * H * ((dEqAdd : ℝ) + 1))) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have differentiableOnEqExp : Real.log (2 * ((e : ℝ) + 2 * (2 * dEqAdd))) ≤ 4 * ℓ := by linarith
  have hLogNonneg : 0 ≤ Real.log (2 * ((e : ℝ) + 2 * (2 * dEqAdd))) := Real.log_nonneg (by linarith)
  have hmul : ((e : ℝ) + 2 * (2 * dEqAdd)) * Real.log (2 * ((e : ℝ) + 2 * (2 * dEqAdd))) ≤
      (6 * ((dEqAdd : ℝ) + 1)) * (4 * ℓ) := mul_le_mul realInProof_44 differentiableOnEqExp hLogNonneg (by linarith)
  have hnl : ((dEqAdd : ℝ) + 1) * ℓ ≤ ((dEqAdd : ℝ) + 1) ^ 2 * ℓ :=
    mul_le_mul_of_nonneg_right (by nlinarith) hValueNonneg_25
  simp only [lamBinEntropy]; push_cast
  linarith only [hmul, hnl]

theorem addLeLog_13 (H dEqAdd e : ℕ) (hH : 1 ≤ H) (he2Impl : e ≤ 2 * dEqAdd) {x : ℝ} (hx : 0 ≤ x) :
    3 * ((e : ℝ) + 2 * (2 * dEqAdd)) * x ≤
      18 * (x / Real.log 2) * (((dEqAdd : ℝ) + 1) ^ 2 * Real.log (2 * H * ((dEqAdd : ℝ) + 1))) := by
  have dirInProof_9 : (0 : ℝ) ≤ dEqAdd := Nat.cast_nonneg _
  have hxB := xLeLog H dEqAdd hH hx
  set ℓ := Real.log (2 * H * ((dEqAdd : ℝ) + 1)) with hℓ
  have hValueNonneg_25 : 0 ≤ ℓ := le_trans (Real.log_nonneg (by norm_num)) (logBound_65 H dEqAdd hH)
  have hB0 : 0 ≤ x / Real.log 2 := div_nonneg hx (Real.log_pos (by norm_num)).le
  have realInProof_44 : (e : ℝ) + 2 * (2 * dEqAdd) ≤ 6 * ((dEqAdd : ℝ) + 1) := by
    have : (e : ℝ) ≤ 2 * dEqAdd := by exact_mod_cast he2Impl
    linarith
  have r1 : ((e : ℝ) + 2 * (2 * dEqAdd)) * x ≤ (6 * ((dEqAdd : ℝ) + 1)) * (x / Real.log 2 * ℓ) :=
    mul_le_mul realInProof_44 hxB hx (by linarith)
  have r2 : ((dEqAdd : ℝ) + 1) * (x / Real.log 2 * ℓ) ≤ ((dEqAdd : ℝ) + 1) ^ 2 * (x / Real.log 2 * ℓ) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  linarith only [r1, r2]

end ToFToExtTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem eLeMul : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.sumR →
    -h.onePoint (E.sections e) ≤ heightLog_2 h c E := by
  obtain ⟨algebraMapInProof, hAlgebraMapLeT, hnorm⟩ := DualBasisDualBasisFlipDualBasisTheory.existsAlgebraMapMatrix h
  have hl2Impl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogEqLogNatCastNonneg_7 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  have hLeadingCoeffNeLeadingCoeffNeZero : 0 ≤ Real.log algebraMapInProof := Real.log_nonneg hAlgebraMapLeT
  have hA0Impl : 0 ≤ Real.log algebraMapInProof / Real.log 2 := div_nonneg hLeadingCoeffNeLeadingCoeffNeZero hl2Impl.le
  have hB0 : 0 ≤ Real.log (Fintype.card h.D) / Real.log 2 := div_nonneg hLogEqLogNatCastNonneg_7 hl2Impl.le
  refine ⟨2 * (Real.log algebraMapInProof / Real.log 2) + 76 + 18 * (Real.log (Fintype.card h.D) / Real.log 2),
    by positivity, ?_⟩
  intro k E e he1 he2Impl
  obtain ⟨hw, hlam⟩ := SumSigmaSumUnivEqSumRangeTheory.lamLeHeight h E
  have hCoeffInProof_16 : E.sections e =
      (RedDisjointEmptyLeftTheory.lam E.z E.R).comap ((matrixInProof_182 E.existsIsUnitFactorial E.R e).map (algebraMap (𝓞 L) L)) :=
    lamIdentity_13 (algebraMap (𝓞 L) L) E.toData E.existsIsUnitFactorial E.cast E.one e
  have expInProof_149 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hpowImpl : (1 : ℝ) ≤ (2 * (E.H : ℝ)) ^ (e - 1) := one_le_pow₀ (by linarith)
  have hN : (1 : ℝ) ≤ algebraMapInProof * (2 * (E.H : ℝ)) ^ (e - 1) := one_le_mul_of_one_le_of_one_le hAlgebraMapLeT hpowImpl
  have hnt : StepLogCondition_2 (idealMemAdjoin h.b (toF (matrixInProof_182 E.existsIsUnitFactorial E.R e))) (algebraMapInProof * (2 * (E.H : ℝ)) ^ (e - 1)) :=
    hnorm _ _ (fun i j => numberFieldLePow E.existsIsUnitFactorial E.bound E.R e i j)
  have key := Ext.submoduleBound_9 h.toExt _ hw (matrixInProof_182 E.existsIsUnitFactorial E.R e) hN hnt
  have hG : h.onePoint ((RedDisjointEmptyLeftTheory.lam E.z E.R).comap (toF (matrixInProof_182 E.existsIsUnitFactorial E.R e))) = h.onePoint (E.sections e) := by
    rw [hCoeffInProof_16]
  have hCardEqMul_2 : Fintype.card (RedDisjointEmptyLeftTheory.TruncCarrier E.R) = 2 * E.sumR := RedDisjointEmptyLeftTheory.cardEqSum_2 E.R
  rw [hG, hCardEqMul_2, Fintype.card_fin] at key
  have l1 := ToFToExtTheory.logBound_382 E.H E.sumR e E.one_le (by omega) hAlgebraMapLeT
  have l2Impl := ToFToExtTheory.logBound_9 E.H E.sumR e E.one_le he1 he2Impl
  have expLeNorm := ToFToExtTheory.addLeLog_13 E.H E.sumR e E.one_le he2Impl hLogEqLogNatCastNonneg_7
  unfold heightLog_2
  push_cast at key l1
  linarith only [key, hlam, l1, l2Impl, expLeNorm]

end ZeroFreeHalfPlane.Field.ToFENNRealTheory.ToFOneLeTheory
