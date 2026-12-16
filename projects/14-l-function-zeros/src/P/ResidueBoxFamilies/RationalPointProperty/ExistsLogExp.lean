module
public import P.BoxTileEstimates.SaturatedSystems.SysCore
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.MatrixFamZMod
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ZModEvalIdentity
public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec
public import P.ResidueBoxFamilies.OrderReduction.ExistsNeZeroLog
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.RationalPointProperty.ZsAct
public import P.ResidueBoxProfiles.RampProfileBounds.CoeffCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArtinLSeries.FullImpl.RpowSubOneOneDivMulCancelTheory

theorem aLePow_5 {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) {N : ℕ} (hN : N ≠ 0) (h : a ^ N ≤ T) :
    a ≤ T ^ (1 / (N : ℝ)) := by
  rw [← pow_le_pow_iff_left₀ ha (Real.rpow_nonneg hT _) hN, ← Real.rpow_natCast (T ^ (1 / (N : ℝ))),
    ← Real.rpow_mul hT, one_div_mul_cancel (Nat.cast_ne_zero.2 hN), Real.rpow_one]
  exact h

theorem sqrtLeMul_3 {n D : ℝ} (hn : 1 ≤ n) (hD : 0 ≤ D) : Real.sqrt (n * D ^ 2) ≤ n * D := by
  have h0 : 0 ≤ n * D ^ 2 * (n - 1) := mul_nonneg (mul_nonneg (by linarith) (sq_nonneg D)) (by linarith)
  calc Real.sqrt (n * D ^ 2) ≤ Real.sqrt ((n * D) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = n * D := Real.sqrt_sq (mul_nonneg (by linarith) hD)

theorem powBoundInProof_1266 {T r : ℝ} (hT : 1 ≤ T) (hr : 0 ≤ r) (hx : r + 100 ≤ T ^ (1 / 1000 : ℝ)) :
    18 * (r + 1) ^ 2 * T ^ (-(1 / 3 : ℝ)) ≤ T ^ (-(1 / 243 : ℝ)) := by
  have hT0Impl : 0 < T := by linarith
  have hx3 : (T ^ (1 / 1000 : ℝ)) ^ 3 = T ^ (3 / 1000 : ℝ) := by
    rw [← Real.rpow_natCast (T ^ (1 / 1000 : ℝ)) 3, ← Real.rpow_mul hT0Impl.le]
    norm_num
  have hle : 18 * (r + 1) ^ 2 ≤ (T ^ (1 / 1000 : ℝ)) ^ 3 := by
    have h1 : (r + 1) ^ 2 ≤ (T ^ (1 / 1000 : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc 18 * (r + 1) ^ 2 ≤ T ^ (1 / 1000 : ℝ) * (T ^ (1 / 1000 : ℝ)) ^ 2 :=
          mul_le_mul (by linarith) h1 (by positivity) (by linarith)
      _ = (T ^ (1 / 1000 : ℝ)) ^ 3 := by ring
  calc 18 * (r + 1) ^ 2 * T ^ (-(1 / 3 : ℝ)) ≤ (T ^ (1 / 1000 : ℝ)) ^ 3 * T ^ (-(1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hT0Impl.le _)
    _ = T ^ ((3 / 1000 : ℝ) + -(1 / 3 : ℝ)) := by rw [hx3, ← Real.rpow_add hT0Impl]
    _ ≤ T ^ (-(1 / 243 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

theorem powBoundInProof_204 {T β ϖ : ℝ} (hT : 1 ≤ T) (hx : 100 ≤ T ^ (1 / 1000 : ℝ)) (hβ : T ≤ β) (hϖ : 2 / 5 * β ≤ ϖ) :
    3 * (4 * (2 * T ^ (-(1 / 243 : ℝ))) + 20 * T ^ (-(1 / 243 : ℝ)) + 100 / ϖ) ≤ 20 * T ^ (-(1 / 729 : ℝ)) := by
  have hT0Impl : 0 < T := by linarith
  have h5 : 0 ≤ T ^ (-(1 / 243 : ℝ)) := Real.rpow_nonneg hT0Impl.le _
  have h6Impl : 0 ≤ T ^ (-(1 / 729 : ℝ)) := Real.rpow_nonneg hT0Impl.le _
  have h1 : 84 * T ^ (-(1 / 243 : ℝ)) ≤ T ^ (-(1 / 729 : ℝ)) := by
    calc 84 * T ^ (-(1 / 243 : ℝ)) ≤ T ^ (1 / 1000 : ℝ) * T ^ (-(1 / 243 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) h5
      _ = T ^ ((1 / 1000 : ℝ) + -(1 / 243 : ℝ)) := (Real.rpow_add hT0Impl _ _).symm
      _ ≤ T ^ (-(1 / 729 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hValueNeZero_16 : 0 < ϖ := by linarith
  have h2 : 3 * (100 / ϖ) ≤ 750 / T := by
    rw [← mul_div_assoc, div_le_div_iff₀ hValueNeZero_16 hT0Impl]
    linarith
  have h3 : 750 / T ≤ T ^ (-(1 / 729 : ℝ)) := by
    have hxx : T ^ (1 / 1000 : ℝ) * T ^ (1 / 1000 : ℝ) = T ^ (2 / 1000 : ℝ) := by
      rw [← Real.rpow_add hT0Impl]
      norm_num
    calc 750 / T ≤ T ^ (2 / 1000 : ℝ) / T := by
          rw [div_le_div_iff_of_pos_right hT0Impl, ← hxx]
          nlinarith
      _ = T ^ ((2 / 1000 : ℝ) - 1) := (Real.rpow_sub_one hT0Impl.ne' _).symm
      _ ≤ T ^ (-(1 / 729 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  generalize 100 / ϖ = A at h2 ⊢
  generalize 750 / T = B at h2 h3
  linarith

end ArtinLSeries.FullImpl.RpowSubOneOneDivMulCancelTheory

namespace ArtinLSeries.FullImpl.RpowNonnegRpowSubOneTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations

set_option maxHeartbeats 800000 in
theorem matrixGt_96 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {r : ℕ}
    (hx : (r : ℝ) + 100 ≤ sc.T ^ (1 / 1000 : ℝ))
    {Q Q' q q' : ℕ} [NeZero Q] [NeZero Q'] [NeZero q] [NeZero q']
    (realInProof_164 : (q' : ℝ) * sc.T ^ 10 ≤ Q') (hqQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (realInProof_54 : (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q)
    (hLogLePow_12 : Real.log Q + Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : ℕ → ℝ → ℝ≥0} {g' : Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (hab : ∀ α m μ, g' α m μ ≤ a m μ)
    (submoduleSubmoduleZMod : ∀ α, w.AtTopMeasureCondition sc Q (g' α)) (J : w.AtTopMeasureCondition sc q a) (v : SpecAlgebraicClosureCarrier) (hvImpl : ∀ u : ℤ, v = some u → |u| ≤ 2) :
    Le zMod_2 (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Unit × Fin (r + 1) => Q') v 0 (ShiftedCoefficientFamilies.famZMod (Q := fun _ => Q) 0 submoduleSubmoduleZMod))
      (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Unit × Fin (r + 1) => q') v 0 (ShiftedCoefficientFamilies.famZMod (Q := fun _ => q) 0 fun _ => J))
      (2 * ResidueFamilyEstimates.oneInProof sc 5) := by
  classical
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : 0 < sc.T := by linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) = r + 1 := by simp
  have hnm : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hcard]; linarith
  have hLogEqLogNonneg_8 : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  have hLogEqLogNatCastNonneg_14 : 0 ≤ Real.log (Q' : ℝ) := Real.log_natCast_nonneg Q'
  have hcoordEach_2 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have hQq : (q : ℝ) * sc.T ^ 4 ≤ Q := le_trans (mul_le_mul_of_nonneg_left hcoordEach_2 (Nat.cast_nonneg _)) hqQ
  have hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hxTImpl : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hxx : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) = sc.T ^ ((1 / 1000 : ℝ) + 1 / 1000) :=
          (Real.rpow_add hT0Impl _ _).symm
      _ ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hLogEqBy_7 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 1 := Real.rpow_nonneg hT0Impl.le _
  have he1 : ResidueFamilyEstimates.oneInProof sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by rw [ResidueFamilyEstimates.oneInProof]; norm_num
  have hExpIdentity_6 : ResidueFamilyEstimates.oneInProof sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by rw [ResidueFamilyEstimates.oneInProof]; norm_num
  have hc : ∀ α : Unit × Fin (r + 1), ((((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + 0 : ℝ≥0) : ℝ) ≤ r := fun α => by
    simp only [add_zero, NNReal.coe_natCast]
    exact_mod_cast Nat.sub_le _ _
  have h1 : ∀ α : Unit × Fin (r + 1), Le (ResidueFamilyEstimates.zMod_29 Q q)
      (FamImpl.smul ((((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + 0)) (submoduleSubmoduleZMod α).toNeZeroSubmoduleZModDigitsData.toFamImpl)
      (FamImpl.smul ((((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + 0)) J.toNeZeroSubmoduleZModDigitsData.toFamImpl) (r * ResidueFamilyEstimates.oneInProof sc 1) := fun α =>
    FamilyOperations.actInProof (FamilyOperations.actSmul (ResidueFamilyEstimates.zMod_131 (hab α) (submoduleSubmoduleZMod α) J hQq hT hLogLePow_11) _)
      (mul_le_mul_of_nonneg_right (hc α) hLogEqBy_7)
  have hpi : Le zMod_2 (ShiftedCoefficientFamilies.famZMod (Q := fun _ => Q) 0 submoduleSubmoduleZMod) (ShiftedCoefficientFamilies.famZMod (Q := fun _ => q) 0 fun _ => J)
      (Real.sqrt (∑ _α : Unit × Fin (r + 1), ((r : ℝ) * ResidueFamilyEstimates.oneInProof sc 1) ^ 2)) := FamilyOperations.actGt_2 h1
  have hsq : Real.sqrt (∑ _α : Unit × Fin (r + 1), ((r : ℝ) * ResidueFamilyEstimates.oneInProof sc 1) ^ 2) ≤ (r + 1) * (r * ResidueFamilyEstimates.oneInProof sc 1) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    exact RpowSubOneOneDivMulCancelTheory.sqrtLeMul_3 (by linarith) (mul_nonneg hr0 hLogEqBy_7)
  have hmodImpl := matrixFamZMod hT (Φ := Unit) (r := r) 0 hnm (Q := fun _ => Q) (fun _ => hLogLePow_11) submoduleSubmoduleZMod
    (S := (r + 1) * Real.log Q) (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard])
  have hS : Real.log (∏ _α : Unit × Fin (r + 1), (Q : ℝ)) ≤ (r + 1) * Real.log Q := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hcard]
  have differentiableOnEqExp : Real.log (∏ _α : Unit × Fin (r + 1), (Q' : ℝ)) + Real.log (∏ _α : Unit × Fin (r + 1), (Q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Real.log_pow, Real.log_pow, hcard]
    have h2 : ((r : ℝ) + 1) * (Real.log Q + Real.log Q') ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul (by linarith) hLogLePow_12 (by linarith) (Real.rpow_nonneg hT0Impl.le _)
    have h3 : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
      rw [← Real.rpow_add hT0Impl]
      exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    linarith
  have hq : ∀ _α _β : Unit × Fin (r + 1), (3 : ℝ) ^ r * (r + 1) * (q' : ℝ) * sc.T ^ 4 ≤ q := fun _ _ => by
    have h0 : (0 : ℝ) ≤ (q' : ℝ) * 3 ^ r * (r + 1) := by positivity
    calc (3 : ℝ) ^ r * (r + 1) * q' * sc.T ^ 4 = ((q' : ℝ) * 3 ^ r * (r + 1)) * sc.T ^ 4 := by ring
      _ ≤ ((q' : ℝ) * 3 ^ r * (r + 1)) * sc.T ^ 10 := mul_le_mul_of_nonneg_left hcoordEach_2 h0
      _ ≤ q := realInProof_54
  have hNormLeX := ShiftedCoefficientFamilies.zModEvalIdentity (Q := fun _ => Q) (q := fun _ => q) (Q' := fun _ => Q') (q' := fun _ => q')
    hT v hvImpl 0 (by simp only [NNReal.coe_zero, add_zero]; linarith) _ _ (FamilyOperations.actInProof hpi hsq) hmodImpl hS
    (fun _ => le_trans (mul_le_mul_of_nonneg_left hcoordEach_2 (Nat.cast_nonneg _)) realInProof_164) hq differentiableOnEqExp hnm
  refine FamilyOperations.actInProof hNormLeX ?_
  have hSLeMul : ((r : ℝ) + 1) * Real.log Q ≤ sc.T := by
    have : ((r : ℝ) + 1) * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul (by linarith) hLogLePow_11 hLogEqLogNonneg_8 (Real.rpow_nonneg hT0Impl.le _)
    linarith
  have hk : toFunToLex (sc.T ^ (-3 : ℝ)) (((r : ℝ) + 1) * Real.log Q) ≤ 2 * ResidueFamilyEstimates.oneInProof sc 1 := by
    rw [he1]
    unfold toFunToLex
    have ha : (sc.T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) ≤ sc.T ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_mul hT0Impl.le]
      exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    have hb : sc.T ^ (-3 : ℝ) * (((r : ℝ) + 1) * Real.log Q) ≤ sc.T ^ (-(2 / 3 : ℝ)) := by
      calc sc.T ^ (-3 : ℝ) * (((r : ℝ) + 1) * Real.log Q) ≤ sc.T ^ (-3 : ℝ) * sc.T :=
            mul_le_mul_of_nonneg_left hSLeMul (Real.rpow_nonneg hT0Impl.le _)
        _ = sc.T ^ ((-3 : ℝ) + 1) := by rw [Real.rpow_add hT0Impl, Real.rpow_one]
        _ ≤ sc.T ^ (-(2 / 3 : ℝ)) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    have hsq2 : (2 * sc.T ^ (-(1 / 3 : ℝ))) ^ 2 = 4 * sc.T ^ (-(2 / 3 : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (sc.T ^ (-(1 / 3 : ℝ))) 2, ← Real.rpow_mul hT0Impl.le]
      norm_num
    have h2n : 0 ≤ 2 * sc.T ^ (-(1 / 3 : ℝ)) := mul_nonneg (by norm_num) (Real.rpow_nonneg hT0Impl.le _)
    calc Real.sqrt (3 * (sc.T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + sc.T ^ (-3 : ℝ) * (((r : ℝ) + 1) * Real.log Q))
        ≤ Real.sqrt ((2 * sc.T ^ (-(1 / 3 : ℝ))) ^ 2) := Real.sqrt_le_sqrt (by rw [hsq2]; linarith)
      _ = 2 * sc.T ^ (-(1 / 3 : ℝ)) := Real.sqrt_sq h2n
  have hscImpl : Real.sqrt (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ r + 1 := by
    rw [hcard]
    calc Real.sqrt ((r : ℝ) + 1) ≤ Real.sqrt (((r : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = r + 1 := Real.sqrt_sq (by linarith)
  have a3 := RpowSubOneOneDivMulCancelTheory.powBoundInProof_1266 coefficientNormInProof hr0 hx
  rw [← he1, ← hExpIdentity_6] at a3
  simp only [NNReal.coe_zero, add_zero]
  have a1 : (r : ℝ) * ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤
      r * ResidueFamilyEstimates.oneInProof sc 1 * (r + 1) := mul_le_mul_of_nonneg_left hscImpl (mul_nonneg hr0 hLogEqBy_7)
  have a2 : 8 * (r : ℝ) * toFunToLex (sc.T ^ (-3 : ℝ)) (((r : ℝ) + 1) * Real.log Q) ≤ 8 * r * (2 * ResidueFamilyEstimates.oneInProof sc 1) :=
    mul_le_mul_of_nonneg_left hk (by positivity)
  nlinarith [mul_nonneg (mul_nonneg hr0 hr0) hLogEqBy_7, mul_nonneg hr0 hLogEqBy_7]

end ArtinLSeries.FullImpl.RpowNonnegRpowSubOneTheory

namespace ArtinLSeries.FullImpl
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

set_option maxHeartbeats 800000 in
theorem existsLogExp_2 : ∃ c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.G ^ c ≤ sc.ω.Λ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ r → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.tendstoGtElimDistinct i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q Q' q q' : ℕ) [NeZero Q] [NeZero Q'] [NeZero q] [NeZero q'], (q' : ℝ) * sc.T ^ 10 ≤ Q' → (q : ℝ) * sc.T ^ 10 ≤ Q →
      (Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log Q + Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) →
      10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' →
    ∀ (J₁ : ∀ α, w.AtTopMeasureCondition sc Q (rangeIndicator_4 g f r k α)) (fromBlocksInProof : ∀ α, w.AtTopMeasureCondition sc Q (rangeIndicator_6 g f r m α))
      (J : w.AtTopMeasureCondition sc q (rangeIndicator_2 g f)),
      Le zMod_2 (famZMod_15 r k m J₁ fromBlocksInProof Q' ϖ R) (famZMod_6 r 0 J q' ϖ R) (20 * ResidueFamilyEstimates.oneInProof sc 6) := by
  refine ⟨2000, ?_⟩
  intro w sc g invLeInv rpowNonneg_8 hT rpowNonneg_15 Θ r m k rpowNonneg_10 divisorReductionAmbientBlowupSeq leMaxLeft realInProof_61 hΘ hPowLeT rpowNonneg_13 rpowNonneg_14 rpowNonneg_6 ϖ i₀ rpowNonneg_9 hϖ f _hf rpowNonneg_16 R hR
    fromBlocksInProof_21 Q Q' q q' _ _ _ _ realInProof_164 hqQ fromBlocksInProof_20 realInProof_54 hLogLePow_12 logInProof_150 hτ J₁ fromBlocksInProof J
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : 0 < sc.T := by linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hTBound_3 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h := RpowSubOneOneDivMulCancelTheory.aLePow_5 (pow_nonneg (by linarith : (0 : ℝ) ≤ Θ) 2) hT0Impl.le (N := 1000) (by norm_num)
      (by rw [← pow_mul]; exact hPowLeT)
    simpa using h
  have hx : (r : ℝ) + 100 ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  obtain ⟨-, hW⟩ := invLeInv
  unfold SubringOrderExponentTestData at hW
  obtain ⟨-, -, hPowBound_72, -⟩ := hW
  have hβ : sc.T ≤ g.β := le_trans (le_self_pow₀ coefficientNormInProof (by norm_num)) hPowBound_72
  have hValueNeZero_16 : 2 / 5 * g.β ≤ (ϖ : ℝ) := by
    rw [hϖ]
    have := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg i₀) g.hValuePos_2.le)
    nlinarith [g.hValuePos]
  have hRpowNonneg : (0 : ℝ) < ϖ := by linarith [g.hValuePos]
  have hNNRealIdentity_2 : (0 : ℝ≥0) < ϖ := NNReal.coe_pos.1 hRpowNonneg
  have isOfFinAddOrderInProof_5 : sc.G ^ 2 ≤ (R : ℝ) / (ϖ : ℝ) := (le_div_iff₀ hRpowNonneg).2 (by linarith)
  have hLeTransIdentity_42 : (q' : ℝ) ≤ Q' := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ coefficientNormInProof)) realInProof_164
  have hPowEqLeTrans_79 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' := le_trans hτ (mul_le_mul_of_nonneg_left hLeTransIdentity_42 sc.valuePos_2.le)
  have hnm : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by simp; linarith
  have algebraMapInProof_149 : ∀ v : SpecAlgebraicClosureCarrier, ((padicIntDistinct v : ℝ≥0) : ℝ) ≤ 4 := fun v => by cases v <;> norm_num [padicIntDistinct]
  have h0 : ∀ v : SpecAlgebraicClosureCarrier, artinLSeriesFull 0 v = 0 := fun v => by cases v <;> simp [artinLSeriesFull]
  have hExpIdentity_6 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 5 := Real.rpow_nonneg hT0Impl.le _
  have hE : ∀ v : SpecAlgebraicClosureCarrier, (∀ u : ℤ, v = some u → |u| ≤ 2) → ∀ {g' : Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0},
      (∀ α m μ, g' α m μ ≤ rangeIndicator_2 g f m μ) → ∀ submoduleSubmoduleZMod : ∀ α, w.AtTopMeasureCondition sc Q (g' α),
      Le zMod_2 (FamImpl.smul (padicIntDistinct v) (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Unit × Fin (r + 1) => Q') v 0 (ShiftedCoefficientFamilies.famZMod (Q := fun _ => Q) 0 submoduleSubmoduleZMod)))
        (FamImpl.smul (padicIntDistinct v) (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Unit × Fin (r + 1) => q') v (artinLSeriesFull 0 v)
          (ShiftedCoefficientFamilies.famZMod (Q := fun _ => q) (artinLSeriesFull 0 v) fun _ => J))) (4 * (2 * ResidueFamilyEstimates.oneInProof sc 5)) := by
    intro v hvImpl g' hab submoduleSubmoduleZMod
    rw [h0 v]
    refine FamilyOperations.actInProof (FamilyOperations.actSmul (RpowNonnegRpowSubOneTheory.matrixGt_96 hT hx realInProof_164 hqQ realInProof_54 hLogLePow_12 hab submoduleSubmoduleZMod J v hvImpl) _) ?_
    exact mul_le_mul_of_nonneg_right (algebraMapInProof_149 v) (by linarith)
  have hIs : ∀ v : SpecAlgebraicClosureCarrier, (∀ u : ℤ, v = some u → |u| ≤ 2) → ∀ {g' : Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
      (submoduleSubmoduleZMod : ∀ α, w.AtTopMeasureCondition sc Q (g' α)),
      FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Unit × Fin (r + 1) => Q') v 0 (ShiftedCoefficientFamilies.famZMod (Q := fun _ => Q) 0 submoduleSubmoduleZMod)))
        ((R : ℝ) / (ϖ : ℝ)) (ResidueFamilyEstimates.oneInProof sc 5) := by
    intro v hvImpl g' submoduleSubmoduleZMod
    refine CutOutInWeightImpl.MeasureTheoryMonoTheory.coeffCondition_4 (ShiftedCoefficientFamilies.coeffConditionFam (Q' := fun _ => Q') hT v hvImpl 0 (padicIntDistinct v) ?_ submoduleSubmoduleZMod (fun _ => hPowEqLeTrans_79)
      (fun _ => hLogLePow_12) hnm) isOfFinAddOrderInProof_5
    have := algebraMapInProof_149 v
    simp only [NNReal.coe_zero, add_zero]
    linarith
  have hCardEqPowMem : ∀ v : SpecAlgebraicClosureCarrier, (∀ u : ℤ, v = some u → |u| ≤ 2) →
      FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Unit × Fin (r + 1) => q') v (artinLSeriesFull 0 v)
          (ShiftedCoefficientFamilies.famZMod (Q := fun _ => q) (artinLSeriesFull 0 v) fun _ => J))) ((R : ℝ) / (ϖ : ℝ)) (ResidueFamilyEstimates.oneInProof sc 5) := by
    intro v hvImpl
    rw [h0 v]
    refine CutOutInWeightImpl.MeasureTheoryMonoTheory.coeffCondition_4 (ShiftedCoefficientFamilies.coeffConditionFam (Q' := fun _ => q') hT v hvImpl 0 (padicIntDistinct v) ?_ (fun _ => J)
      (fun _ => hτ) (fun _ => logInProof_150) hnm) isOfFinAddOrderInProof_5
    have := algebraMapInProof_149 v
    simp only [NNReal.coe_zero, add_zero]
    linarith
  have hlowImpl : ∀ α m' μ, rangeIndicator_4 g f r k α m' μ ≤ rangeIndicator_2 g f m' μ := fun α m' μ => by
    unfold rangeIndicator_4; split_ifs <;> simp
  have hAddBound_17 : ∀ α m' μ, rangeIndicator_6 g f r m α m' μ ≤ rangeIndicator_2 g f m' μ := fun α m' μ => by
    unfold rangeIndicator_6; split_ifs <;> simp
  have hm2Impl : ∀ u : ℤ, (some (-2) : SpecAlgebraicClosureCarrier) = some u → |u| ≤ 2 := fun u hu => by
    obtain rfl := Option.some.inj hu; norm_num
  have hm1 : ∀ u : ℤ, (some (-1) : SpecAlgebraicClosureCarrier) = some u → |u| ≤ 2 := fun u hu => by
    obtain rfl := Option.some.inj hu; norm_num
  have hinf : ∀ u : ℤ, (none : SpecAlgebraicClosureCarrier) = some u → |u| ≤ 2 := fun u hu => by simp at hu
  have hptImpl : FamilyOperations.GcdCondition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by decide, fun v => by simp⟩
  unfold famZMod_15 famZMod_6 famInProof_3
  refine FamilyOperations.actInProof (FamilyOperations.actSmul (FamilyOperations.actInProof_7 injectiveInProof_2 hptImpl (by norm_num) hNNRealIdentity_2 (δ := 4 * (2 * ResidueFamilyEstimates.oneInProof sc 5))
    (o := ResidueFamilyEstimates.oneInProof sc 5) ?_ ?_ ?_) 3) ?_
  · intro i
    fin_cases i
    · exact hE none hinf hAddBound_17 fromBlocksInProof
    · exact hE (some (-2)) hm2Impl hlowImpl J₁
    · exact hE (some (-1)) hm1 hlowImpl J₁
  · intro i
    fin_cases i
    · exact hIs none hinf fromBlocksInProof
    · exact hIs (some (-2)) hm2Impl J₁
    · exact hIs (some (-1)) hm1 J₁
  · intro i
    fin_cases i
    · exact hCardEqPowMem none hinf
    · exact hCardEqPowMem (some (-2)) hm2Impl
    · exact hCardEqPowMem (some (-1)) hm1
  · have hF := RpowSubOneOneDivMulCancelTheory.powBoundInProof_204 coefficientNormInProof (by linarith) hβ hValueNeZero_16
    have hLe_119 : ResidueFamilyEstimates.oneInProof sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by rw [ResidueFamilyEstimates.oneInProof]; norm_num
    have hLe_109 : ResidueFamilyEstimates.oneInProof sc 6 = sc.T ^ (-(1 / 729 : ℝ)) := by rw [ResidueFamilyEstimates.oneInProof]; norm_num
    rw [← hLe_119, ← hLe_109] at hF
    push_cast
    linarith

end ArtinLSeries.FullImpl

