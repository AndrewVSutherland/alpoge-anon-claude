import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound
import P.GaussianGeometryMethod.RandomIntegerVariables.ArithmeticElimInr2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 ZModCondition)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity)

variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {L : LiftData A n}

private theorem hmarkedLe (h : L.FieldIdentitySubmatrixCondition) : (2 : ℝ) ≤ L.U := by
  have hmarkedImpl : (100 : ℝ) ≤ L.U := by exact_mod_cast h.arithmeticAllDegreesFormLe.1
  linarith

private theorem powBoundInProof_917 (h : L.FieldIdentitySubmatrixCondition) {k : ℕ} (hk : 0 < k) : (2 : ℝ) ≤ (L.U : ℝ) ^ k :=
  (hmarkedLe h).trans (le_self_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (hmarkedLe h)) hk.ne')

private theorem oneLeLam (h : L.FieldIdentitySubmatrixCondition) (k : ℕ) : (1 : ℝ) ≤ (L.U : ℝ) ^ k :=
  one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (hmarkedLe h))

private theorem lamBound_3 (h : L.FieldIdentitySubmatrixCondition) : (1 : ℝ) ≤ L.S.lam := (oneLeLam h 30).trans h.lam.1

private theorem valueNonneg_113 (h : L.FieldIdentitySubmatrixCondition) : 0 ≤ L.J := by
  have hx : (0 : ℝ) ≤ L.x := (Nat.cast_nonneg _).trans h.size.2.2.2
  exact (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (by linarith [h.size.2.2.1])).trans h.size.1

private theorem valueNonneg_58 (h : L.FieldIdentitySubmatrixCondition) : 0 ≤ L.h :=
  div_nonneg (mul_nonneg (sq_nonneg _) (valueNonneg_113 h)) (pow_nonneg (Nat.cast_nonneg _) _)

private theorem topNonneg_2 (h : L.FieldIdentitySubmatrixCondition) : 0 ≤ L.top :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (valueNonneg_113 h)

private theorem mulLeTop_7 (h : L.FieldIdentitySubmatrixCondition) {c : ℕ} (hc : c ≤ L.U) :
    (c : ℝ) * L.h ≤ L.top := by
  have hh : L.h ≤ (L.S.lam : ℝ) ^ 2 * L.J :=
    div_le_self (mul_nonneg (sq_nonneg _) (valueNonneg_113 h)) (oneLeLam h 3)
  calc (c : ℝ) * L.h ≤ L.U * ((L.S.lam : ℝ) ^ 2 * L.J) :=
        mul_le_mul (by exact_mod_cast hc) hh (valueNonneg_58 h) (Nat.cast_nonneg _)
    _ = L.top := by rw [LiftData.top]; ring

private theorem finLab_2 (h : L.FieldIdentitySubmatrixCondition) {y : A.M.F} {E : ℝ} (hy : A.FamIsClosedIInterData L.ρ E y)
    (hE : E ≤ 2 * L.top) : L.S.SubmoduleCondition y := by
  obtain ⟨fin, lab, hD⟩ := hy
  have hρ : L.ρ ≤ L.S.ratFuncSubmodule :=
    (Nat.le_mul_of_pos_left _ (pow_pos (by linarith [h.arithmeticAllDegreesFormLe.1]) 15)).trans h.low.1
  have hMaxBound_2 : 2 * L.top ≤ L.S.TrdegOverCondition :=
    (mul_le_mul_of_nonneg_right (powBoundInProof_917 h (by norm_num : 0 < 16)) (topNonneg_2 h)).trans
      h.low.2.1
  exact ⟨fin, BinaryForms.IsIntegerStepWithin.mono lab hρ, hD.trans (hE.trans hMaxBound_2)⟩

private theorem leOrGtMulNonposOfNonposOfNonnegLe (h : L.FieldIdentitySubmatrixCondition) : L.S.lamBinEntropy ≤ L.h := by
  rcases le_or_gt L.S.c₀ 0 with hc | hc
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)).trans (valueNonneg_58 h)
  have hR : (1 : ℝ) ≤ L.S.ratFuncSubmodule := by exact_mod_cast L.S.one_le
  have hNormLeExp : (0 : ℝ) < (L.U : ℝ) ^ 3 := pow_pos (by linarith [hmarkedLe h]) 3
  have hsq : (L.S.ratFuncSubmodule : ℝ) ^ 2 ≤ (L.S.ratFuncSubmodule : ℝ) ^ 3 := pow_le_pow_right₀ hR (by norm_num)
  have hAlgebraMapEqMulLeMul : 2 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 60 := by
    have := powBoundInProof_917 h (by norm_num : 0 < 57)
    calc 2 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 57 * (L.U : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right this hNormLeExp.le
      _ = (L.U : ℝ) ^ 60 := by ring
  have hc₀ : 0 ≤ L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3 := by positivity
  have hJImpl : L.J ≤ (L.S.lam : ℝ) ^ 2 * L.J :=
    le_mul_of_one_le_left (valueNonneg_113 h) (one_le_pow₀ (lamBound_3 h))
  rw [LiftData.h, le_div_iff₀ hNormLeExp, SubReadSurjReadData.lamBinEntropy]
  calc 2 * L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 2 * (L.U : ℝ) ^ 3
      ≤ 2 * (L.U : ℝ) ^ 3 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) := by
        have k : 0 ≤ 2 * L.S.c₀ * (L.U : ℝ) ^ 3 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hsq k]
    _ ≤ (L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) := mul_le_mul_of_nonneg_right hAlgebraMapEqMulLeMul hc₀
    _ ≤ L.J := h.powLeAdd
    _ ≤ _ := hJImpl

private theorem submatrixLeTrace (h : L.FieldIdentitySubmatrixCondition) : L.S.algebraicIndependentEqZero ≤ L.ε / 2 := by
  have hMinGt_2 : (0 : ℝ) < (L.U : ℝ) ^ 5 := pow_pos (by linarith [hmarkedLe h]) 5
  have h2 : 2 ≤ L.ε := by
    rw [LiftData.ε, le_div_iff₀ hMinGt_2]
    calc 2 * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 25 * (L.U : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right (powBoundInProof_917 h (by norm_num)) hMinGt_2.le
      _ = (L.U : ℝ) ^ 30 := by ring
      _ ≤ L.S.lam := h.lam.1
  linarith [h.low.2.2.1]

private theorem addBound_132 (h : L.FieldIdentitySubmatrixCondition) (h0 : 0 ≤ L.S.lamBinEntropy_2) : L.S.lamBinEntropy_2 ≤ L.μ₁ :=
  (le_mul_of_one_le_left h0 (oneLeLam h 15)).trans h.lamBinEntropy_2.1

private theorem spanLeW (h : L.FieldIdentitySubmatrixCondition) {k : ℕ} (hk : k ≤ L.N) :
    2 * (k : ℝ) * Real.exp (n * L.S.memOfValuationLeOne - L.x) ≤ L.π := by
  have hk' : (k : ℝ) ≤ L.N := by exact_mod_cast hk
  have he := (Real.exp_pos (n * L.S.memOfValuationLeOne - L.x)).le
  calc 2 * (k : ℝ) * Real.exp (n * L.S.memOfValuationLeOne - L.x)
      ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.memOfValuationLeOne - L.x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (powBoundInProof_917 h (by norm_num)) hk' (Nat.cast_nonneg _)
          (pow_nonneg (Nat.cast_nonneg _) _)) he
    _ ≤ L.π := h.arithmeticOrder.2.2.1

private theorem maxBound_18 (h : L.FieldIdentitySubmatrixCondition) {k : ℕ} (hk : k ≤ L.N) :
    2 * (k : ℝ) * Real.exp (-L.x) ≤ L.π := by
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) (spanLeW h hk)
  have : 0 ≤ (n : ℝ) * L.S.memOfValuationLeOne := mul_nonneg (Nat.cast_nonneg _) h.arithmeticOrder.2.2.2.1
  linarith

theorem transferFinish : HeightTransferCondition_25 := by
  intro finishInProof transfer finishInProof_6 finishInProof_5 finish A n L hL 𝒜 σ _ _ _ _ 𝒜' σ' _ _ _ _
    z z' w w' a a' D D' c c' hD hD' ok lift lift' Z hZImpl
  have K := finishInProof L.S
  have hInlEqArithmetic : LocMeasureCondition (Z ∘ Sum.inl) z 0 := Arithmetic.E.arithmeticElimInr.1 Z _ 0 hZImpl .inl
  have hInrEqArithmetic : LocMeasureCondition (Z ∘ Sum.inr) z' 0 := Arithmetic.E.arithmeticElimInr.1 Z _ 0 hZImpl .inr
  obtain ⟨y₁, obj₁, hObjLift_2⟩ := lift _ hInlEqArithmetic
  obtain ⟨y₂, obj₂, hObjLift⟩ := lift' _ hInrEqArithmetic
  have hc : (c : ℝ) + c' ≤ L.U := by exact_mod_cast ok.logLeFinrank
  have hc₁ : c ≤ L.U := (Nat.le_add_right c c').trans ok.logLeFinrank
  have hc₂ : c' ≤ L.U := (Nat.le_add_left c' c).trans ok.logLeFinrank
  have ht := ok.ht
  have hLowIdentity_4 : L.S.SubmoduleCondition y₁ := finLab_2 hL obj₁ (by linarith [mulLeTop_7 hL hc₁])
  have hLowIdentity_5 : L.S.SubmoduleCondition y₂ := finLab_2 hL obj₂ (by linarith [mulLeTop_7 hL hc₂])
  obtain ⟨hZeroSmul, hTransfer_13, hTransfer_12⟩ := transfer L.S y₁ y₂ hLowIdentity_4 hLowIdentity_5
  have rep : L.S.SubmoduleFinrankBoundCondition Z (inlInr_4 w w') (inlInr_5 a a') (y₁ ⊞₂ y₂)
      (c * L.ε + c' * L.ε + L.S.algebraicIndependentEqZero) (90 * L.π) (c * L.μ₁ + c' * L.μ₁ + L.S.lamBinEntropy_2) := by
    refine K.mono (K.and (K.and hObjLift_2 hObjLift) hTransfer_12) le_rfl fun P hP hq => ?_
    obtain ⟨⟨r₁, r₂⟩, -, t, -⟩ := hq
    have r := finishInProof_5 L.S P (Z ∘ Sum.inl) (Z ∘ Sum.inr) w w' a a' y₁ y₂ _ _ _ _ hP
      (fun α => hZImpl.1 _) (fun α => hZImpl.1 _) r₁ r₂ t
    rw [Sum.elim_comp_inl_inr] at r
    obtain ⟨fr, isOpenMemTarget⟩ := r
    refine ⟨fr, fun E hE => isOpenMemTarget E ?_⟩
    obtain ⟨u, valuationLtOne_3⟩ := hE
    exact ⟨u, valuationLtOne_3.trans (by linarith [hL.arithmeticOrder.1])⟩
  have evalEqZero_3 : L.S.FamImpl Z L.π := by
    intro P hP
    obtain ⟨E, u, valuationLtOne_3⟩ := (finishInProof_6 Z _ L.x hZImpl).1 L.S ok.factorialBound P hP
    exact ⟨E, u, valuationLtOne_3.trans (spanLeW hL ok.card)⟩
  obtain ⟨g, hg⟩ := (finishInProof_6 Z _ L.x hZImpl).2 ∅ (fun _ _ => 0) (fun _ => by intro _ _ _; rfl)
    (fun _ _ _ => rfl) fun _ _ _ => by simpa using (Real.exp_pos _).le
  have e : eNNRealIdentity (fun v => v + (fun _ _ => (0 : ℤ)) v) Z = Z := by
    funext β ω
    simp [eNNRealIdentity]
  rw [e] at hg
  have off : subalgebraMvPolynomial (submoduleInProof_21 g (eNNRealIdentity id Z)) Z L.π := le_trans hg (maxBound_18 hL ok.card)
  have hDle : A.D (y₁ ⊞₂ y₂) ≤ ((1 : ℝ≥0) : ℝ) * (D + D' + ((c + c' + 1 : ℕ) : ℝ) * L.h) := by
    obtain ⟨-, -, d₁⟩ := obj₁
    obtain ⟨-, -, d₂⟩ := obj₂
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [leOrGtMulNonposOfNonposOfNonnegLe hL]
  obtain ⟨hIntegrableOnGtRel_2, -, -⟩ := obj₁
  obtain ⟨hIntegrableOnGtRel, -, -⟩ := obj₂
  obtain ⟨y, hFinishInlInr_2, hFinishInlInr⟩ := finish L hL Z Z id (inlInr_4 w w') (inlInr_4 w w')
    (inlInr_5 a a') (y₁ ⊞₂ y₂) g 1 (D + D' + ((c + c' + 1 : ℕ) : ℝ) * L.h)
    (c * L.ε + c' * L.ε + L.S.algebraicIndependentEqZero) (c * L.μ₁ + c' * L.μ₁ + L.S.lamBinEntropy_2)
    one_pos (hIntegrableOnGtRel_2.box hIntegrableOnGtRel) hDle (by rw [one_smul, NNReal.coe_one, one_mul]; exact rep) evalEqZero_3 hZImpl.1 off
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩ ok.card ok.sum
  refine ⟨y, hFinishInlInr_2, K.mono hFinishInlInr (by push_cast; linarith [addBound_132 hL hTransfer_13]) fun P _ hq => ?_⟩
  obtain ⟨fr, isOpenMemTarget⟩ := hq
  exact ⟨fr, fun E hE => (isOpenMemTarget E hE).trans (by push_cast; linarith [submatrixLeTrace hL])⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
