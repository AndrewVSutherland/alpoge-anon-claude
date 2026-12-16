module
public import P.EffectiveHeightBounds.KappaConstants.LamLeExp
public import P.EffectiveHeightBounds.KappaConstants.Kappa32

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Finset

private theorem logBound_73 (m : ℕ) : Real.log m ≤ m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h]
  · have := Real.log_le_sub_one_of_pos (Nat.cast_pos.2 h : (0 : ℝ) < m)
    linarith

private theorem logBound_38 (m : ℕ) : Real.log (m.factorial : ℝ) ≤ (m : ℝ) ^ 2 := by
  have h1 : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have h2 := Real.log_le_log (by exact_mod_cast Nat.factorial_pos m) h1
  rw [Real.log_pow] at h2
  calc Real.log (m.factorial : ℝ) ≤ m * Real.log m := h2
    _ ≤ m * m := mul_le_mul_of_nonneg_left (logBound_73 m) (Nat.cast_nonneg _)
    _ = (m : ℝ) ^ 2 := by ring

private theorem powBoundInProof_850 (n R d : ℕ) :
    5 * d * n ^ 2 + d ^ 2 * n ^ 2 ≤ kappa34 n R d ∧ d * n ≤ kappa34 n R d ∧
      n ≤ kappa34 n R d ∧
      (d * d + d * R ^ n) * n ^ 2 + d * n ^ 2 ≤ kappa34 n R d ∧
      (d * d + d * R ^ n) * n ≤ kappa34 n R d := by
  set X := R ^ n with hX
  set Q := (n + 1) ^ 2 * (d + 1) ^ 2 * (X + d + 2) with hQ
  have hC : kappa34 n R d = 6 * Q := rfl
  have hn2 : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hn1 : n ≤ (n + 1) ^ 2 := le_trans (by omega) (Nat.le_self_pow two_ne_zero (n + 1))
  have hd1Impl : d ≤ (d + 1) ^ 2 := le_trans (by omega) (Nat.le_self_pow two_ne_zero (d + 1))
  have cardInProof_132 : d * (d + X + 1) ≤ (d + 1) ^ 2 * (X + d + 2) := Nat.mul_le_mul hd1Impl (by omega)
  have hPowEqMulLeMul_9 : d * (d + X) ≤ (d + 1) ^ 2 * (X + d + 2) := Nat.mul_le_mul hd1Impl (by omega)
  have hPowEqHiter : d * (d + 5) ≤ 6 * (d + 1) ^ 2 := by
    calc d * (d + 5) ≤ (d + 1) * (6 * (d + 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 6 * (d + 1) ^ 2 := by ring
  have hd : d ≤ (d + 1) ^ 2 * (X + d + 2) :=
    le_trans hd1Impl (Nat.le_mul_of_pos_right _ (by omega))
  have hQ1Impl : (n + 1) ^ 2 * (d + 1) ^ 2 ≤ Q := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc 5 * d * n ^ 2 + d ^ 2 * n ^ 2 = (d * (d + 5)) * n ^ 2 := by ring
      _ ≤ (6 * (d + 1) ^ 2) * (n + 1) ^ 2 := Nat.mul_le_mul hPowEqHiter hn2
      _ = 6 * ((n + 1) ^ 2 * (d + 1) ^ 2) := by ring
      _ ≤ 6 * Q := Nat.mul_le_mul_left _ hQ1Impl
      _ = _ := hC.symm
  · calc d * n ≤ ((d + 1) ^ 2 * (X + d + 2)) * (n + 1) ^ 2 := Nat.mul_le_mul hd hn1
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm
  · calc n ≤ (n + 1) ^ 2 := hn1
      _ ≤ (n + 1) ^ 2 * ((d + 1) ^ 2 * (X + d + 2)) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm
  · calc (d * d + d * X) * n ^ 2 + d * n ^ 2 = (d * (d + X + 1)) * n ^ 2 := by ring
      _ ≤ ((d + 1) ^ 2 * (X + d + 2)) * (n + 1) ^ 2 := Nat.mul_le_mul cardInProof_132 hn2
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm
  · calc (d * d + d * X) * n = (d * (d + X)) * n := by ring
      _ ≤ ((d + 1) ^ 2 * (X + d + 2)) * (n + 1) ^ 2 := Nat.mul_le_mul hPowEqMulLeMul_9 hn1
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm

theorem lamLog (hP : MatrixEquivCondition) : NumberFieldFinrankCondition_30 kappa34 := by
  intro n R d K _ _ hd L h₁ hL hh T infinitePlaceInProof_42 submoduleZMod_2 hF a b x lam hS
  have hLogIdentity_31 : 0 ≤ Real.log |(discr K : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (NumberField.discr_ne_zero (K := K))
    exact_mod_cast this
  have hs1 : 1 ≤ logDiscr_5 K h₁ := by unfold logDiscr_5; linarith
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hV : infinitePlaceMult_3 (EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2) a b = 0 := by simp [infinitePlaceMult_3]
    rw [hV]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Real.log_one, mul_zero, add_zero,
      abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hInfMatrixDistinct : ∀ w, ((EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2).inf w).det ≠ 0 := fun w =>
    ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit
      (A := Matrix.of fun i j => L (infinitePlaceInProof_42 w i) j)).mp (hF.1 w))).ne_zero
  have hlam := lamPos_3 _ a b x lam hS hInfMatrixDistinct
  have hPosOfMulPosRightIdentity : 0 < ∏ j, lam j := prod_pos fun j _ => hlam j
  have hNpos : ∀ v : FinitePlace K, 0 < idealAbsNorm_2 v := fun v => lt_trans one_pos (oneStrictBound_11 v)
  have hProdPosIdentity_2 : 0 < ∏ v ∈ T, ∏ i, idealAbsNorm_2 v ^ a v i :=
    prod_pos fun v _ => prod_pos fun i _ => pow_pos (hNpos v) _
  have hLogIdentity_147 : Real.log (∏ v ∈ T, ∏ i, idealAbsNorm_2 v ^ a v i) =
      ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (idealAbsNorm_2 v) := by
    rw [Real.log_prod fun v _ => (prod_pos fun i _ => pow_pos (hNpos v) _).ne']
    refine sum_congr rfl fun v _ => ?_
    rw [Real.log_prod fun i _ => (pow_pos (hNpos v) _).ne']
    exact sum_congr rfl fun i _ => Real.log_pow _ _
  have hV : infinitePlaceMult_3 (EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2) a b =
      (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) -
        Real.log (∏ v ∈ T, ∏ i, idealAbsNorm_2 v ^ a v i) := by
    rw [hLogIdentity_147]; rfl
  have hBaseIdentity_5 := infinitePlaceLeFactorial (EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2) a b x lam hS
  have hRangeOrderOf := oneLeFactorial_2 L h₁ hL hh T infinitePlaceInProof_42 submoduleZMod_2 hF
  rw [hd] at hBaseIdentity_5 hRangeOrderOf
  have hF0 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hProdBound : ∏ v ∈ T, ∏ i, idealAbsNorm_2 v ^ a v i ≤
      ((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d * d + d * R ^ n) *
        ((n.factorial : ℝ) ^ d * Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) *
          (∏ j, lam j) ^ d) := by
    calc ∏ v ∈ T, ∏ i, idealAbsNorm_2 v ^ a v i ≤
          (((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d * d + d * R ^ n) *
            ((∏ w : InfinitePlace K, w ((EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2).inf w).det ^ w.mult) *
              ∏ v ∈ T, v ((EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2).fin v).det)) *
            ∏ v ∈ T, ∏ i, idealAbsNorm_2 v ^ a v i := le_mul_of_one_le_left hProdPosIdentity_2.le hRangeOrderOf
      _ = ((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d * d + d * R ^ n) *
            ((∏ w : InfinitePlace K, w ((EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2).inf w).det ^ w.mult) *
              (∏ v ∈ T, v ((EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2).fin v).det) *
              ∏ v ∈ T, ∏ i, idealAbsNorm_2 v ^ a v i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hBaseIdentity_5
            (pow_nonneg (mul_nonneg hF0.le (Real.exp_pos _).le) _)
  have hByIdentity_46 := lamLeExp_2 hP (EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2) a b x lam hS hInfMatrixDistinct
    (fun v _ i j => (hL _ _).1) (fun w i j => (hL _ _).2) hn
  rw [hd] at hByIdentity_46
  set P := ∏ j, lam j with hPdef
  set NT := ∏ v ∈ T, ∏ i, idealAbsNorm_2 v ^ a v i with logMulInProof
  set CoeffConstantZeroCondition := ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i with hSb
  set MatrixPosDefCondition := Real.log |(discr K : ℝ)| with hderivLift
  set F := (n.factorial : ℝ) with hArgIdentity
  set ValuationMatrixCondition := F * Real.exp (n * h₁) with hLogHeightEqLogHeightNonneg
  set c0 : ℝ := 2 * n * 2 ^ n with matroidInProof_15
  set AddSubgroupDiffDifferentiableData := ((d * n).factorial : ℝ) with factorialInProof_191
  set subgroupInProof_4 := (2 * n * Real.exp h₁) ^ (d * n) with subgroupExp
  set subalgebraInProof_3 := Real.sqrt |(discr K : ℝ)| ^ n with subalgebraSqrt
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hdn : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h2n : (0 : ℝ) < 2 * n := by have : (0 : ℝ) < n := Nat.cast_pos.2 hn; linarith
  have hc0 : 0 < c0 := mul_pos h2n (pow_pos two_pos n)
  have hFa : 0 < AddSubgroupDiffDifferentiableData := by rw [factorialInProof_191]; exact_mod_cast Nat.factorial_pos _
  have inlInProof_58 : 0 < subgroupInProof_4 := pow_pos (mul_pos h2n (Real.exp_pos _)) _
  have hsq : 0 < Real.sqrt |(discr K : ℝ)| := Real.sqrt_pos.2 (abs_pos.2
    (by exact_mod_cast NumberField.discr_ne_zero (K := K)))
  have hSqImpl : 0 < subalgebraInProof_3 := pow_pos hsq n
  have hMulPosIdentity_7 : 0 < ValuationMatrixCondition := mul_pos hF0 (Real.exp_pos _)
  have hupImpl : P ^ d / (c0 ^ n) ^ d ≤ Real.exp (-CoeffConstantZeroCondition) * (AddSubgroupDiffDifferentiableData * subgroupInProof_4) * (NT * subalgebraInProof_3) := by
    have h := hByIdentity_46
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, div_pow] at h
    exact h
  have hup2 : P ^ d ≤ (c0 ^ n) ^ d * (Real.exp (-CoeffConstantZeroCondition) * (AddSubgroupDiffDifferentiableData * subgroupInProof_4) * (NT * subalgebraInProof_3)) := by
    rwa [div_le_iff₀ (pow_pos (pow_pos hc0 n) d), mul_comm] at hupImpl
  have hR1 : 0 < Real.exp (-CoeffConstantZeroCondition) * (AddSubgroupDiffDifferentiableData * subgroupInProof_4) := mul_pos (Real.exp_pos _) (mul_pos hFa inlInProof_58)
  have hR2Impl : 0 < NT * subalgebraInProof_3 := mul_pos hProdPosIdentity_2 hSqImpl
  have hLogLePow_15 : Real.log ((c0 ^ n) ^ d * (Real.exp (-CoeffConstantZeroCondition) * (AddSubgroupDiffDifferentiableData * subgroupInProof_4) * (NT * subalgebraInProof_3))) =
      Real.log ((c0 ^ n) ^ d) + -CoeffConstantZeroCondition + Real.log AddSubgroupDiffDifferentiableData + Real.log subgroupInProof_4 + Real.log NT + Real.log subalgebraInProof_3 := by
    rw [Real.log_mul (pow_pos (pow_pos hc0 n) d).ne' (mul_pos hR1 hR2Impl).ne',
      Real.log_mul hR1.ne' hR2Impl.ne', Real.log_mul (Real.exp_pos _).ne' (mul_pos hFa inlInProof_58).ne',
      Real.log_exp, Real.log_mul hFa.ne' inlInProof_58.ne', Real.log_mul hProdPosIdentity_2.ne' hSqImpl.ne']
    ring
  have hLogIdentity_189 : Real.log ((c0 ^ n) ^ d) = ((n : ℝ) * d) * Real.log c0 := by
    rw [← pow_mul, Real.log_pow]
    push_cast
    ring
  have hLogIdentity_209 : Real.log subgroupInProof_4 = ((d : ℝ) * n) * (Real.log (2 * n) + h₁) := by
    rw [subgroupExp, Real.log_pow, Real.log_mul h2n.ne' (Real.exp_pos _).ne', Real.log_exp]
    push_cast
    ring
  have hLogEqMul : Real.log subalgebraInProof_3 = n * (MatrixPosDefCondition / 2) := by
    rw [subalgebraSqrt, Real.log_pow, Real.log_sqrt (abs_nonneg _)]
  have hLogLeLogIdentity_2 := Real.log_le_log (pow_pos hPosOfMulPosRightIdentity d) hup2
  rw [Real.log_pow, hLogLePow_15, hLogIdentity_189, hLogIdentity_209, hLogEqMul] at hLogLeLogIdentity_2
  have hL1Impl : 0 < F ^ d * Real.exp CoeffConstantZeroCondition := mul_pos (pow_pos hF0 d) (Real.exp_pos _)
  have hL2 : 0 < F ^ d * Real.exp CoeffConstantZeroCondition * P ^ d := mul_pos hL1Impl (pow_pos hPosOfMulPosRightIdentity d)
  have hCoeffIdentity_30 := Real.log_le_log hProdPosIdentity_2 hProdBound
  rw [Real.log_mul (pow_pos hMulPosIdentity_7 _).ne' hL2.ne', Real.log_pow, Real.log_mul hL1Impl.ne'
      (pow_pos hPosOfMulPosRightIdentity d).ne', Real.log_mul (pow_pos hF0 d).ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_pow, Real.log_pow, hLogHeightEqLogHeightNonneg, Real.log_mul hF0.ne' (Real.exp_pos _).ne',
    Real.log_exp] at hCoeffIdentity_30
  push_cast at hCoeffIdentity_30
  have hOutDistinct : Real.log F ≤ (n : ℝ) ^ 2 := logBound_38 n
  have hLogEqBy_117 : Real.log AddSubgroupDiffDifferentiableData ≤ ((d : ℝ) * n) ^ 2 := by
    have := logBound_38 (d * n)
    push_cast at this
    exact this
  have hLogEqBy_35 : Real.log (2 * n) ≤ 2 * n := by
    have := logBound_73 (2 * n)
    push_cast at this
    exact this
  have hl2Impl : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hLogEqLogNonneg_21 : Real.log c0 ≤ 3 * n := by
    rw [matroidInProof_15, Real.log_mul h2n.ne' (pow_pos two_pos n).ne', Real.log_pow]
    have := mul_le_mul_of_nonneg_left hl2Impl hnn
    linarith
  obtain ⟨matrixInProof_10, rNeEval, qc, fderivGt, ofRealIdentity_5⟩ := powBoundInProof_850 n R d
  set addSubgroupInProof_2 : ℝ := (kappa34 n R d : ℝ) with hCr
  have aevalMemSubmodule : (5 * d * n ^ 2 + d ^ 2 * n ^ 2 : ℝ) ≤ addSubgroupInProof_2 := by rw [hCr]; exact_mod_cast matrixInProof_10
  have normLeC : ((d : ℝ) * n) ≤ addSubgroupInProof_2 := by rw [hCr]; exact_mod_cast rNeEval
  have rc : (n : ℝ) ≤ addSubgroupInProof_2 := by rw [hCr]; exact_mod_cast qc
  have fractionRingAlgebraMap : (((d : ℝ) * d + d * (R : ℝ) ^ n) * n ^ 2 + d * n ^ 2 : ℝ) ≤ addSubgroupInProof_2 := by
    rw [hCr]; exact_mod_cast fderivGt
  have re : (((d : ℝ) * d + d * (R : ℝ) ^ n) * n : ℝ) ≤ addSubgroupInProof_2 := by rw [hCr]; exact_mod_cast ofRealIdentity_5
  have hC0Impl : 0 ≤ addSubgroupInProof_2 := Nat.cast_nonneg _
  have hCs : addSubgroupInProof_2 * (1 + h₁ + MatrixPosDefCondition) = addSubgroupInProof_2 + addSubgroupInProof_2 * h₁ + addSubgroupInProof_2 * MatrixPosDefCondition := by ring
  have hAddSubgroupEqMulNonneg : 0 ≤ addSubgroupInProof_2 * MatrixPosDefCondition := mul_nonneg hC0Impl hLogIdentity_31
  rw [hV]
  unfold logDiscr_5
  rw [← hderivLift, abs_le]
  constructor
  ·
    set PadEtaleLamMvPolynomialMvPowerData : ℝ := (d : ℝ) * d + d * (R : ℝ) ^ n with hMulEqJ
    have k1Impl : -(d * Real.log P + (CoeffConstantZeroCondition - Real.log NT)) ≤
        PadEtaleLamMvPolynomialMvPowerData * (Real.log F + n * h₁) + d * Real.log F := by linarith
    have k2Impl : PadEtaleLamMvPolynomialMvPowerData * (Real.log F + n * h₁) + d * Real.log F ≤
        (PadEtaleLamMvPolynomialMvPowerData * n ^ 2 + d * n ^ 2) + (PadEtaleLamMvPolynomialMvPowerData * n) * h₁ := by
      have e1 : PadEtaleLamMvPolynomialMvPowerData * Real.log F ≤ PadEtaleLamMvPolynomialMvPowerData * n ^ 2 := mul_le_mul_of_nonneg_left hOutDistinct (by positivity)
      have e2 : (d : ℝ) * Real.log F ≤ d * n ^ 2 := mul_le_mul_of_nonneg_left hOutDistinct hdn
      have e3Impl : PadEtaleLamMvPolynomialMvPowerData * (Real.log F + n * h₁) = PadEtaleLamMvPolynomialMvPowerData * Real.log F + (PadEtaleLamMvPolynomialMvPowerData * n) * h₁ := by ring
      linarith
    have k3 : (PadEtaleLamMvPolynomialMvPowerData * n ^ 2 + d * n ^ 2) + (PadEtaleLamMvPolynomialMvPowerData * n) * h₁ ≤ addSubgroupInProof_2 + addSubgroupInProof_2 * h₁ := by
      have e4 : (PadEtaleLamMvPolynomialMvPowerData * n) * h₁ ≤ addSubgroupInProof_2 * h₁ := mul_le_mul_of_nonneg_right re hh
      linarith
    linarith
  ·
    have k1Impl : (d : ℝ) * Real.log P + (CoeffConstantZeroCondition - Real.log NT) ≤ ((n : ℝ) * d) * Real.log c0 +
        Real.log AddSubgroupDiffDifferentiableData + ((d : ℝ) * n) * (Real.log (2 * n) + h₁) + n * (MatrixPosDefCondition / 2) := by linarith
    have e1 : ((n : ℝ) * d) * Real.log c0 ≤ ((n : ℝ) * d) * (3 * n) :=
      mul_le_mul_of_nonneg_left hLogEqLogNonneg_21 (mul_nonneg hnn hdn)
    have e2 : ((d : ℝ) * n) * (Real.log (2 * n) + h₁) ≤ ((d : ℝ) * n) * (2 * n + h₁) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hdn hnn)
    have e3Impl : ((n : ℝ) * d) * (3 * n) + ((d : ℝ) * n) ^ 2 + ((d : ℝ) * n) * (2 * n + h₁) =
        (5 * d * n ^ 2 + d ^ 2 * n ^ 2 : ℝ) + ((d : ℝ) * n) * h₁ := by ring
    have e4 : ((d : ℝ) * n) * h₁ ≤ addSubgroupInProof_2 * h₁ := mul_le_mul_of_nonneg_right normLeC hh
    have e5 : (n : ℝ) * (MatrixPosDefCondition / 2) ≤ addSubgroupInProof_2 * MatrixPosDefCondition := by
      have : (n : ℝ) * MatrixPosDefCondition ≤ addSubgroupInProof_2 * MatrixPosDefCondition := mul_le_mul_of_nonneg_right rc hLogIdentity_31
      have : (0 : ℝ) ≤ n * MatrixPosDefCondition := mul_nonneg hnn hLogIdentity_31
      linarith
    linarith

end Arithmetic.Roth.Subspace
