module
public import P.ResidueConePoints.ProjectiveLinePoints.MatrixLabSubmoduleSomeData
public import P.ResidueConePoints.ProjectiveLinePoints.AttachOnePoint

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.IsGaloisHouseTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace SnocLastSnocCastSuccTheory

private theorem matrixEqNatAbs_2 (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, matrixInProof_31 ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [matrixInProof_31], by omega⟩
  · exact ⟨-c, by simp [matrixInProof_31], by simp⟩
  · exact ⟨0, by simp [matrixInProof_31], by omega⟩
  · exact ⟨1, by simp [matrixInProof_31], by omega⟩

private theorem numberFieldEqNatAbs_2 (x : ℤ) :
    NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

private theorem numberFieldBound_6 (a : 𝓞 L) (i l : Fin 2) :
    NumberField.house ((matrixInProof_31 a i l : 𝓞 L) : L) ≤ NumberField.house (a : L) + 1 := by
  have h0 := NumberField.house_nonneg (a : L)
  have h1 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_intCast (K := L) 1
  have hz : NumberField.house (0 : L) = 0 := by simpa using NumberField.house_intCast (K := L) 0
  have hneg : NumberField.house (-(a : L)) = NumberField.house (a : L) := by
    simp [NumberField.house]
  fin_cases i <;> fin_cases l <;> simp [matrixInProof_31, h1, hz, hneg] <;> linarith

private theorem natAbsLeExp_3 {k : ℕ} (cN : Fin k → ℤ) (a : 𝓞 L) {T : ℝ}
    (differentiableOnEqExp : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T ^ 2)
    (haTImpl : Real.log (1 + NumberField.house (a : L)) ≤ T ^ 2) :
    ((∑ v, ((cN v).natAbs + 1) + ⌈NumberField.house (a : L)⌉₊ + 1 : ℕ) : ℝ) ≤
      ((k : ℝ) + 2) * Real.exp (T ^ 2) := by
  have he1 : 1 ≤ Real.exp (T ^ 2) := Real.one_le_exp (by positivity)
  have hc : ∀ v, ((cN v).natAbs : ℝ) + 1 ≤ Real.exp (T ^ 2) := fun v => by
    have h := (Real.log_le_iff_le_exp (by positivity)).1 (differentiableOnEqExp v)
    rw [Nat.cast_natAbs, Int.cast_abs]
    linarith only [h]
  have ha0 := NumberField.house_nonneg (a : L)
  have ha := (Real.log_le_iff_le_exp (by positivity)).1 haTImpl
  have hceil := Nat.ceil_lt_add_one ha0
  push_cast
  have hs : ∑ v, (((cN v).natAbs : ℝ) + 1) ≤ (k : ℝ) * Real.exp (T ^ 2) := by
    calc ∑ v, (((cN v).natAbs : ℝ) + 1) ≤ ∑ _v : Fin k, Real.exp (T ^ 2) := Finset.sum_le_sum fun v _ => hc v
      _ = k * Real.exp (T ^ 2) := by simp
  nlinarith only [hs, ha, hceil, he1]

private theorem cardBound_205 (w : PairMemDomUpperData L) {ω : TotalDegreeRegularCondition} {m : ℕ} (E : w.SupportMonomialDataMatrixExtData m) {X : ℝ} (hXBound_3 : 500 ≤ X)
    (hCardLeR : (E.sumR : ℝ) ≤ X) (numInProof_5 : ∑ v, w.heightImpl (E.z v) ≤ X) (hAlgebraMapLeT : w.algebraMapInProof ≤ X)
    (hComputableGt : (Fintype.card w.D : ℝ) ≤ X) (logInProof_157 : Real.log (E.H : ℝ) ≤ X + X ^ 2) (hΛ : X ^ 8 ≤ ω.Λ) :
    2 * (Fintype.card w.D : ℝ) * logInProof_19 w E / ω.Λ ≤ 1 / 4 := by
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
  have hA0Impl : 0 ≤ (E.sumR : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.sumR : ℝ)) := mul_nonneg (by positivity) hSubmoduleEqLogNonneg
  have hA : (E.sumR : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.sumR : ℝ)) ≤ X ^ 2 * (2 * X ^ 2) :=
    (mul_le_mul_of_nonneg_left hAddLeL (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dirInProof_9 hCardLeR 2) (by positivity))
  have hCNotMemAdjoin : w.algebraMapInProof * (E.sumR : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.sumR : ℝ)) ≤ X * (2 * X ^ 4) := by
    rw [mul_assoc]
    exact mul_le_mul hAlgebraMapLeT (by nlinarith only [hA]) hA0Impl hClosedBallMembership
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
    (mul_le_mul_of_nonneg_left hB1 hDNonneg).trans (mul_le_mul_of_nonneg_right hComputableGt (by positivity))
  have hPowEqOneLePow_3 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) ≤ X ^ 8 := by
    have h7 : 0 ≤ X ^ 7 := by positivity
    have pointsInProof_16 : X ^ 3 ≤ X ^ 7 := pow_le_pow_right₀ (by linarith only [hXBound_3]) (by norm_num)
    have e1 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) = 16 * X ^ 3 + 32 * X ^ 7 := by ring
    have e2 : X ^ 8 = X * X ^ 7 := by ring
    rw [e1, e2]
    nlinarith only [h7, pointsInProof_16, hXBound_3]
  rw [div_le_iff₀ ω.hValuePos_5]
  linarith only [hB2, hPowEqOneLePow_3, hΛ]

end SnocLastSnocCastSuccTheory

open SnocLastSnocCastSuccTheory in
theorem castSuccEqMatrix_2 (w : PairMemDomUpperData L) {ω : TotalDegreeRegularCondition} {k : ℕ} (cN : Fin k → ℤ) (D : BinaryForms.Data w.W.M k)
    (hg : ∀ v, D.g v = toF (matrixInProof_31 ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.RangeStepCondition (D.z v)) {T R B : ℝ}
    (hT : 100 ≤ T) (hk : 3 ≤ k) (hR1 : 1 ≤ R) (hB0 : 0 ≤ B) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hD : ∀ v, w.heightImpl (D.z v) ≤ B) (differentiableOnEqExp : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T ^ 2) (hAlgebraMapLeT : w.algebraMapInProof ≤ T)
    (hComputableGt : (Fintype.card w.D : ℝ) ≤ T) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 90 ≤ ω.Λ)
    (a : 𝓞 L) (ha : ∀ v, a ≠ ((cN v : ℤ) : 𝓞 L)) (haTImpl : Real.log (1 + NumberField.house (a : L)) ≤ T ^ 2)
    (y : w.W.M.F) (hyf : w.RangeStepCondition y) {R₁ : ℕ} (hyI : IsIntegerStepWithin y R₁) (hR₁ : (R₁ : ℝ) ≤ R) (hyh : w.heightImpl y ≤ R) :
    ∃ E : w.SupportMonomialDataMatrixExtData (k + 1), (∀ v : Fin k, E.existsIsUnitFactorial v.castSucc = matrixInProof_31 ((cN v : ℤ) : 𝓞 L)) ∧
      E.existsIsUnitFactorial (Fin.last k) = matrixInProof_31 a ∧ (∀ v : Fin k, E.z v.castSucc = D.z v) ∧
      (∀ v : Fin k, E.R v.castSucc = D.R v) ∧ E.z (Fin.last k) = y ∧ E.R (Fin.last k) = R₁ ∧
      2 * (Fintype.card w.D : ℝ) * logInProof_19 w E / ω.Λ ≤ 1 / 4 := by
  have hinj := FaithfulSMul.algebraMap_injective (𝓞 L) L
  obtain ⟨E, h1, h2, h3, h4, h5, h6Impl, hH⟩ : ∃ E : w.SupportMonomialDataMatrixExtData (k + 1),
      (∀ v : Fin k, E.existsIsUnitFactorial v.castSucc = matrixInProof_31 ((cN v : ℤ) : 𝓞 L)) ∧
      E.existsIsUnitFactorial (Fin.last k) = matrixInProof_31 a ∧ (∀ v : Fin k, E.z v.castSucc = D.z v) ∧
      (∀ v : Fin k, E.R v.castSucc = D.R v) ∧ E.z (Fin.last k) = y ∧ E.R (Fin.last k) = R₁ ∧
      E.H = ∑ v, ((cN v).natAbs + 1) + ⌈NumberField.house (a : L)⌉₊ + 1 := by
    refine ⟨{
      toData :=
        { g := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) L) D.g (toF (matrixInProof_31 a))
          det := fun v => by
            induction v using Fin.lastCases with
            | last => simp [toF, matrixInProof_31, Matrix.det_fin_two]
            | cast v => simpa using D.det v
          pairwise_point_ne := fun v u hvu => by
            induction v using Fin.lastCases with
            | last =>
              induction u using Fin.lastCases with
              | last => exact absurd rfl hvu
              | cast u =>
                simp only [Fin.snoc_last, Fin.snoc_castSucc, hg u, toF, matrixInProof_31]
                intro h
                apply ha u
                apply hinj
                simp at h
                simpa using h.symm
            | cast v =>
              induction u using Fin.lastCases with
              | last =>
                simp only [Fin.snoc_last, Fin.snoc_castSucc, hg v, toF, matrixInProof_31]
                intro h
                apply ha v
                apply hinj
                simp at h
                simpa using h
              | cast u =>
                simpa using D.pairwise_point_ne (fun h => hvu (by rw [h]))
          z := Fin.snoc (α := fun _ => w.W.M.F) D.z y
          R := Fin.snoc (α := fun _ => ℕ) D.R R₁
          int := fun v => by
            induction v using Fin.lastCases with
            | last => simpa using hyI
            | cast v => simpa using D.int v }
      existsIsUnitFactorial := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) (𝓞 L)) (fun v => matrixInProof_31 ((cN v : ℤ) : 𝓞 L))
        (matrixInProof_31 a)
      cast := fun v => by
        induction v using Fin.lastCases with
        | last => simp
        | cast v => simpa using hg v
      one := fun v => by
        induction v using Fin.lastCases with
        | last => simp [matrixInProof_31, Matrix.det_fin_two]
        | cast v => simp [matrixInProof_31, Matrix.det_fin_two]
      fin := fun v => by
        induction v using Fin.lastCases with
        | last => simpa using hyf
        | cast v => simpa using hfin v
      H := ∑ v, ((cN v).natAbs + 1) + ⌈NumberField.house (a : L)⌉₊ + 1
      one_le := Nat.le_add_left 1 _
      bound := fun v i l => by
        induction v using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last]
          have h := numberFieldBound_6 a i l
          have hc := Nat.le_ceil (NumberField.house (a : L))
          push_cast
          have : (0 : ℝ) ≤ ∑ v, (((cN v).natAbs : ℝ) + 1) := by positivity
          linarith only [h, hc, this]
        | cast v =>
          simp only [Fin.snoc_castSucc]
          obtain ⟨x, hx, hxc⟩ := matrixEqNatAbs_2 (L := L) (cN v) i l
          rw [hx, numberFieldEqNatAbs_2]
          have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
            (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ v))
          have h2 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) + ⌈NumberField.house (a : L)⌉₊ + 1 := by omega
          exact_mod_cast h2 }, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> intros <;> simp
  refine ⟨E, h1, h2, h3, h4, h5, h6Impl, ?_⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  rw [← hX] at hΛ
  have hk0Impl : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
  have hXBound_3 : 500 ≤ X := by rw [hX]; nlinarith only [hk0Impl, hS]
  have hExpEqLeCeil : ∀ z : ℝ, 0 ≤ z → z ≤ R + B + T + 100 → (k : ℝ) * z ≤ X := fun z hz0Impl hz => by
    rw [hX]
    exact mul_le_mul (by linarith only) hz hz0Impl (by linarith only [hS])
  have commuteInProof_57 : R ≤ X := by
    have := hExpEqLeCeil R (by linarith only [hR1]) (by linarith only [hB0, hT]); nlinarith only [this, hk0Impl, hR1]
  have isometryInProof_8 : T ≤ X := by
    have := hExpEqLeCeil T (by linarith only [hT]) (by linarith only [hR1, hB0]); nlinarith only [this, hk0Impl, hT]
  have realInProof_48 : (k : ℝ) + 1 ≤ X := by
    have := hExpEqLeCeil 2 (by norm_num) (by linarith only [hS]); linarith only [this, hk0Impl]
  have hCardLeR : (E.sumR : ℝ) ≤ 2 * X := by
    unfold BinaryForms.Data.sumR
    push_cast
    rw [Fin.sum_univ_castSucc]
    simp only [h4, h6Impl]
    have h1 : ∑ v : Fin k, (D.R v : ℝ) ≤ k * R := by
      calc ∑ v : Fin k, (D.R v : ℝ) ≤ ∑ _v : Fin k, R := Finset.sum_le_sum fun v _ => hR v
        _ = k * R := by simp
    have h2 := hExpEqLeCeil R (by linarith only [hR1]) (by linarith only [hB0, hT])
    linarith only [h1, h2, hR₁, commuteInProof_57]
  have numInProof_5 : ∑ v, w.heightImpl (E.z v) ≤ 2 * X := by
    rw [Fin.sum_univ_castSucc]
    simp only [h3, h5]
    have h1 : ∑ v : Fin k, w.heightImpl (D.z v) ≤ k * B := by
      calc ∑ v : Fin k, w.heightImpl (D.z v) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => hD v
        _ = k * B := by simp
    have h2 := hExpEqLeCeil B hB0 (by linarith only [hR1, hT])
    linarith only [h1, h2, hyh, commuteInProof_57]
  have logInProof_157 : Real.log (E.H : ℝ) ≤ 2 * X + (2 * X) ^ 2 := by
    have realInProof_55 := natAbsLeExp_3 (L := L) cN a differentiableOnEqExp haTImpl
    have expInProof_149 : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
    rw [← hH] at realInProof_55
    have h1 := Real.log_le_log (by linarith only [expInProof_149]) realInProof_55
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 2 by positivity)
    have h3 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) isometryInProof_8 2
    nlinarith only [h1, h2, h3, realInProof_48, hXBound_3]
  have hPowEqBy_313 : (2 * X) ^ 8 ≤ ω.Λ := by
    have h8Impl : (2 * X) ^ 8 = 256 * X ^ 8 := by ring
    have hp : 0 ≤ X ^ 8 := by positivity
    have h9Impl : X ^ 9 ≤ X ^ 90 := pow_le_pow_right₀ (by linarith only [hXBound_3]) (by norm_num)
    have intermediateFieldIndepConditionMap : X ^ 9 = X * X ^ 8 := by ring
    rw [h8Impl]
    nlinarith only [hp, h9Impl, intermediateFieldIndepConditionMap, hXBound_3, hΛ]
  exact cardBound_205 w E (by linarith only [hXBound_3]) hCardLeR numInProof_5 (by linarith only [hAlgebraMapLeT, isometryInProof_8, hXBound_3])
    (by linarith only [hComputableGt, isometryInProof_8, hXBound_3]) logInProof_157 hPowEqBy_313

end ZeroFreeHalfPlane.Field.QuantitativeImpl.IsGaloisHouseTheory
