module
public import P.ResidueConePoints.ProjectiveLinePoints.MatrixLabSubmoduleSomeData
public import P.ResidueConePoints.ProjectiveLinePoints.AttachOnePoint

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.LogZeroIsGaloisTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def matrixInProof_359 : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0]

theorem toFMatrix : (toF (matrixInProof_359 (L := L)) : Matrix (Fin 2) (Fin 2) L) = BinaryForms.toZeroMatrix (OnePoint.infty : OnePoint L) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toF, matrixInProof_359, BinaryForms.toZeroMatrix]

private theorem existsMatrix_27 (i l : Fin 2) : ∃ x : ℤ, matrixInProof_359 (L := L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨0, by simp [matrixInProof_359], by omega⟩
  · exact ⟨1, by simp [matrixInProof_359], by omega⟩
  · exact ⟨-1, by simp [matrixInProof_359], by omega⟩
  · exact ⟨0, by simp [matrixInProof_359], by omega⟩

private theorem matrixEqNatAbs (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, matrixInProof_31 ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [matrixInProof_31], by omega⟩
  · exact ⟨-c, by simp [matrixInProof_31], by simp⟩
  · exact ⟨0, by simp [matrixInProof_31], by omega⟩
  · exact ⟨1, by simp [matrixInProof_31], by omega⟩

private theorem numberFieldEqNatAbs (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

private def supportMonomialData_8 (w : PairMemDomUpperData L) {k : ℕ} (cN : Fin k → ℤ) (D : BinaryForms.Data w.W.M k)
    (hg : ∀ v, D.g v = toF (matrixInProof_31 ((cN v : ℤ) : 𝓞 L))) (y : w.W.M.F) {R₁ : ℕ} (hyI : IsIntegerStepWithin y R₁) :
    BinaryForms.Data w.W.M (k + 1) where
  g := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) L) D.g (toF (matrixInProof_359 (L := L)))
  det v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [toFMatrix, BinaryForms.toZeroMatrix, Matrix.det_fin_two]
    · simpa using D.det v
  pairwise_point_ne := by
    intro v v'
    refine Fin.lastCases ?_ (fun u => ?_) v <;> refine Fin.lastCases ?_ (fun u' => ?_) v' <;> intro h
    · exact absurd rfl h
    · simp [hg, toFMatrix, BinaryForms.toZeroMatrix, matrixInProof_31]
    · simp [hg, toFMatrix, BinaryForms.toZeroMatrix, matrixInProof_31]
    · simpa using D.pairwise_point_ne (fun e => h (by rw [e]))
  z := Fin.snoc (α := fun _ => w.W.M.F) D.z y
  R := Fin.snoc (α := fun _ => ℕ) D.R R₁
  int v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simpa using hyI
    · simpa using D.int v

private def snocMatrix (w : PairMemDomUpperData L) {k : ℕ} (cN : Fin k → ℤ) (D : BinaryForms.Data w.W.M k)
    (hg : ∀ v, D.g v = toF (matrixInProof_31 ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.RangeStepCondition (D.z v)) (hk : 1 ≤ k)
    (y : w.W.M.F) (hyf : w.RangeStepCondition y) {R₁ : ℕ} (hyI : IsIntegerStepWithin y R₁) : w.SupportMonomialDataMatrixExtData (k + 1) where
  toData := supportMonomialData_8 w cN D hg y hyI
  existsIsUnitFactorial := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) (𝓞 L)) (fun v => matrixInProof_31 ((cN v : ℤ) : 𝓞 L)) matrixInProof_359
  cast v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [supportMonomialData_8]
    · simp [supportMonomialData_8, hg]
  one v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [matrixInProof_359, Matrix.det_fin_two]
    · simp [matrixInProof_31, Matrix.det_fin_two]
  fin v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simpa [supportMonomialData_8] using hyf
    · simpa [supportMonomialData_8] using hfin v
  H := ∑ v, ((cN v).natAbs + 1)
  one_le := le_trans (by omega) (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
  bound v i l := by
    have expInProof_149 : 1 ≤ ∑ v, ((cN v).natAbs + 1) := le_trans (by omega) (Finset.single_le_sum
      (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
    refine Fin.lastCases ?_ (fun v => ?_) v
    · obtain ⟨x, hx, hx1⟩ := existsMatrix_27 (L := L) i l
      simp only [Fin.snoc_last]
      rw [hx, numberFieldEqNatAbs]
      exact_mod_cast hx1.trans expInProof_149
    · obtain ⟨x, hx, hxc⟩ := matrixEqNatAbs (L := L) (cN v) i l
      simp only [Fin.snoc_castSucc]
      rw [hx, numberFieldEqNatAbs]
      have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
        (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
      exact_mod_cast h1

private theorem cardBound_216 (w : PairMemDomUpperData L) {ω : TotalDegreeRegularCondition} {m : ℕ} (E : w.SupportMonomialDataMatrixExtData m) {T X : ℝ} (hT : 100 ≤ T)
    (hXBound_3 : 500 ≤ X) (isometryInProof_8 : T ≤ X) (hCardLeR : (E.sumR : ℝ) ≤ X) (numInProof_5 : ∑ v, w.heightImpl (E.z v) ≤ X)
    (logInProof_157 : Real.log (E.H : ℝ) ≤ X + X ^ 2) (hAlgebraMapLeT : w.algebraMapInProof ≤ T) (hComputableGt : (Fintype.card w.D : ℝ) ≤ T)
    (hΛ : X ^ 90 ≤ ω.Λ) : 2 * (Fintype.card w.D : ℝ) * logInProof_19 w E / ω.Λ ≤ 1 / 4 := by
  have dirInProof_9 : (0 : ℝ) ≤ (E.sumR : ℝ) := Nat.cast_nonneg _
  have expInProof_149 : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
  have hSubmoduleEqLogNonneg : 0 ≤ Real.log (2 * (E.H : ℝ) * (E.sumR : ℝ)) := by
    rcases eq_or_lt_of_le dirInProof_9 with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
    · have h1 : (1 : ℝ) ≤ (E.sumR : ℝ) := by
        have : 0 < E.sumR := by exact_mod_cast h0
        exact_mod_cast this
      exact Real.log_nonneg (by nlinarith only [h1, expInProof_149])
  have hAddLeL : Real.log (2 * (E.H : ℝ) * (E.sumR : ℝ)) ≤ 2 * X ^ 2 := by
    rcases eq_or_lt_of_le dirInProof_9 with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
      positivity
    · rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) (by linarith only [expInProof_149])]
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      have h3 := Real.log_le_sub_one_of_pos h0
      nlinarith only [h2, h3, logInProof_157, hCardLeR, hXBound_3]
  have hClosedBallMembership : 0 ≤ X := by linarith only [hXBound_3]
  have hA0Impl : 0 ≤ (E.sumR : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.sumR : ℝ)) := by positivity
  have hA : (E.sumR : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.sumR : ℝ)) ≤ X ^ 2 * (2 * X ^ 2) :=
    (mul_le_mul_of_nonneg_left hAddLeL (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dirInProof_9 hCardLeR 2) (by positivity))
  have hCNotMemAdjoin : w.algebraMapInProof * (E.sumR : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.sumR : ℝ)) ≤ X * (2 * X ^ 4) := by
    rw [mul_assoc]
    have h1 := mul_le_mul_of_nonneg_right hAlgebraMapLeT hA0Impl
    have h2 := mul_le_mul isometryInProof_8 (show (E.sumR : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.sumR : ℝ)) ≤ 2 * X ^ 4 by
      nlinarith only [hA]) hA0Impl hClosedBallMembership
    linarith only [h1, h2]
  have hI : ∑ v, w.heightImpl (E.z v) + w.algebraMapInProof * (E.sumR : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.sumR : ℝ)) ≤
      X + 2 * X ^ 5 := by nlinarith only [hCNotMemAdjoin, numInProof_5]
  have hE : logInProof_19 w E = 2 * (E.sumR : ℝ) * (∑ v, w.heightImpl (E.z v) +
      w.algebraMapInProof * (E.sumR : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.sumR : ℝ))) := rfl
  have hB1 : logInProof_19 w E ≤ 2 * X * (X + 2 * X ^ 5) := by
    rw [hE]
    have h1 := mul_le_mul_of_nonneg_left hI (show 0 ≤ 2 * (E.sumR : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_right (show 2 * (E.sumR : ℝ) ≤ 2 * X by linarith only [hCardLeR])
      (show 0 ≤ X + 2 * X ^ 5 by positivity)
    linarith only [h1, h2]
  have hDNonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hB2 : (Fintype.card w.D : ℝ) * logInProof_19 w E ≤ X * (2 * X * (X + 2 * X ^ 5)) :=
    (mul_le_mul_of_nonneg_left hB1 hDNonneg).trans
      (mul_le_mul_of_nonneg_right (hComputableGt.trans isometryInProof_8) (by positivity))
  have hPowEqOneLePow_3 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) ≤ X ^ 8 := by
    have h7 : 0 ≤ X ^ 7 := by positivity
    have pointsInProof_16 : X ^ 3 ≤ X ^ 7 := pow_le_pow_right₀ (by linarith only [hXBound_3]) (by norm_num)
    have e1 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) = 16 * X ^ 3 + 32 * X ^ 7 := by ring
    have e2 : X ^ 8 = X * X ^ 7 := by ring
    rw [e1, e2]
    nlinarith only [h7, pointsInProof_16, hXBound_3]
  have hPowEqPowLePowRight_39 : X ^ 8 ≤ X ^ 90 := pow_le_pow_right₀ (by linarith only [hXBound_3]) (by norm_num)
  rw [div_le_iff₀ ω.hValuePos_5]
  linarith only [hB2, hPowEqOneLePow_3, hPowEqPowLePowRight_39, hΛ]

theorem castSuccEqMatrix (w : PairMemDomUpperData L) {ω : TotalDegreeRegularCondition} {k : ℕ} (cN : Fin k → ℤ) (D : BinaryForms.Data w.W.M k)
    (hg : ∀ v, D.g v = toF (matrixInProof_31 ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.RangeStepCondition (D.z v)) {T R B : ℝ}
    (hT : 100 ≤ T) (hk : 3 ≤ k) (hR1 : 1 ≤ R) (hB0 : 0 ≤ B) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hD : ∀ v, w.heightImpl (D.z v) ≤ B) (differentiableOnEqExp : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T ^ 2) (hAlgebraMapLeT : w.algebraMapInProof ≤ T)
    (hComputableGt : (Fintype.card w.D : ℝ) ≤ T) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 90 ≤ ω.Λ)
    (y : w.W.M.F) (hyf : w.RangeStepCondition y) {R₁ : ℕ} (hyI : IsIntegerStepWithin y R₁) (hR₁ : (R₁ : ℝ) ≤ R) (hyh : w.heightImpl y ≤ R) :
    ∃ E : w.SupportMonomialDataMatrixExtData (k + 1), (∀ v : Fin k, E.existsIsUnitFactorial v.castSucc = matrixInProof_31 ((cN v : ℤ) : 𝓞 L)) ∧
      E.existsIsUnitFactorial (Fin.last k) = matrixInProof_359 ∧ (∀ v : Fin k, E.z v.castSucc = D.z v) ∧
      (∀ v : Fin k, E.R v.castSucc = D.R v) ∧ E.z (Fin.last k) = y ∧ E.R (Fin.last k) = R₁ ∧
      2 * (Fintype.card w.D : ℝ) * logInProof_19 w E / ω.Λ ≤ 1 / 4 := by
  set E := snocMatrix w cN D hg hfin (by omega) y hyf hyI with hBallIdentity_2
  refine ⟨E, fun v => by simp [hBallIdentity_2, snocMatrix], by simp [hBallIdentity_2, snocMatrix],
    fun v => by simp [hBallIdentity_2, snocMatrix, supportMonomialData_8], fun v => by simp [hBallIdentity_2, snocMatrix, supportMonomialData_8],
    by simp [hBallIdentity_2, snocMatrix, supportMonomialData_8], by simp [hBallIdentity_2, snocMatrix, supportMonomialData_8], ?_⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  rw [← hX] at hΛ
  have hk0Impl : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
  have hXBound_3 : 500 ≤ X := by rw [hX]; nlinarith only [hk0Impl, hS]
  have hExpEqLeCeil : ∀ y : ℝ, 0 ≤ y → y ≤ R + B + T + 100 → ((k : ℝ) + 1) * y ≤ X := fun y hy0 hy => by
    rw [hX]
    exact mul_le_mul (by linarith only) hy hy0 (by linarith only [hS])
  have isometryInProof_8 : T ≤ X := by
    have := hExpEqLeCeil T (by linarith only [hT]) (by linarith only [hR1, hB0]); nlinarith only [this, hk0Impl, hT]
  have realInProof_48 : (k : ℝ) ≤ X := by
    have := hExpEqLeCeil 1 zero_le_one (by linarith only [hS]); linarith only [this]
  have hSumIdentity_31 : (E.sumR : ℝ) = ∑ v, (D.R v : ℝ) + R₁ := by
    simp [BinaryForms.Data.sumR, hBallIdentity_2, snocMatrix, supportMonomialData_8, Fin.sum_univ_castSucc]
  have hCardLeR : (E.sumR : ℝ) ≤ X := by
    have h1 : ∑ v, (D.R v : ℝ) ≤ k * R := by
      calc ∑ v, (D.R v : ℝ) ≤ ∑ _v : Fin k, R := Finset.sum_le_sum fun v _ => hR v
        _ = k * R := by simp
    have h2 := hExpEqLeCeil R (by linarith only [hR1]) (by linarith only [hB0, hT])
    rw [hSumIdentity_31]
    linarith only [h1, h2, hR₁]
  have hHeightIdentity_5 : ∑ v, w.heightImpl (E.z v) = ∑ v, w.heightImpl (D.z v) + w.heightImpl y := by
    simp [hBallIdentity_2, snocMatrix, supportMonomialData_8, Fin.sum_univ_castSucc]
  have numInProof_5 : ∑ v, w.heightImpl (E.z v) ≤ X := by
    have h1 : ∑ v, w.heightImpl (D.z v) ≤ k * B := by
      calc ∑ v, w.heightImpl (D.z v) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => hD v
        _ = k * B := by simp
    have h2 := hExpEqLeCeil (R + B) (by linarith only [hR1, hB0]) (by linarith only [hT])
    rw [hHeightIdentity_5]
    nlinarith only [h1, h2, hyh, hk0Impl, hB0, hR1]
  have realInProof_55 : (E.H : ℝ) ≤ k * Real.exp (T ^ 2) := by
    show (((∑ v, ((cN v).natAbs + 1) : ℕ)) : ℝ) ≤ _
    push_cast
    calc ∑ v, (((cN v).natAbs : ℝ) + 1) ≤ ∑ _v : Fin k, Real.exp (T ^ 2) := Finset.sum_le_sum fun v _ => by
          have h1 : (0 : ℝ) < 1 + |(cN v : ℝ)| := by positivity
          have h2 := (Real.log_le_iff_le_exp h1).1 (differentiableOnEqExp v)
          rw [Nat.cast_natAbs, Int.cast_abs]
          linarith only [h2]
      _ = k * Real.exp (T ^ 2) := by simp
  have expInProof_149 : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
  have logInProof_157 : Real.log (E.H : ℝ) ≤ X + X ^ 2 := by
    have h1 := Real.log_le_log (by linarith only [expInProof_149]) realInProof_55
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k by positivity)
    have h3 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) isometryInProof_8 2
    linarith only [h1, h2, h3, realInProof_48]
  exact cardBound_216 w E hT hXBound_3 isometryInProof_8 hCardLeR numInProof_5 logInProof_157 hAlgebraMapLeT hComputableGt hΛ

end ZeroFreeHalfPlane.Field.QuantitativeImpl.LogZeroIsGaloisTheory
