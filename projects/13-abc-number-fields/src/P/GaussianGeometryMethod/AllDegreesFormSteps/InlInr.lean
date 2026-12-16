import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound
import P.GaussianGeometryMethod.RandomIntegerVariables.ArithmeticElimInr2

section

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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 DependsOnMeasureCondition)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity)

namespace ElimLogCondition_2

variable {𝒜 : Type}

def inlInr_50 (u : ℕ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 → ℤ := fun α => v (.inl α) + u * v (.inr α)

theorem inlInr_73 (u : ℕ) : ValuationSubringFintyCondition (inlInr_50 (𝒜 := 𝒜) u) := by
  refine ⟨fun v v' => ?_, fun v => ⟨Sum.elim v 0, ?_⟩⟩
  · funext α
    simp only [inlInr_50, Pi.add_apply]
    ring
  · funext α
    simp [inlInr_50]

theorem inlInrGtElim [Fintype 𝒜] {R : Type} [CommRing R] (u : ℕ) (w : 𝒜 → R) :
    TopBotCondition (inlInr_50 u) (fun _ : Unit => w) fun _ : Unit => Sum.elim w fun l => u * w l := by
  refine ⟨inlInr_73 u, fun _ v => ?_⟩
  simp only [natDegreeIdentity, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, inlInr_50,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast
  ring

theorem leOfEq {β : Type} [Fintype β] {V : β → submoduleInProof_16} {w : β → ℝ} {I : Finset MixedAlphabetIndex}
    (h : DependsOnMeasureCondition V w I) : LocMeasureCondition V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, valueEqZero_39])⟩

end ElimLogCondition_2

open ElimLogCondition_2 in
theorem finishHlift : CardConditionCondition_6 := by
  intro finishInProof finishInProof_3 finishInProof_6 finishInProof_10 finish A n L hL 𝒜 _ _ z z₁ w a u D c hok hu hz hlift
    Z hZImpl
  obtain ⟨-, -, -, -, -, -, -, boxMeasureIdentity, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    arithmeticElimInr_2, -, -, -, hZLoc⟩ := Arithmetic.E.arithmeticElimInr
  set z₂ : 𝒜 ⊕ 𝒜 → ℝ := Sum.elim z₁ fun α => z α - Real.log u with hz₂
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithmeticAllDegreesFormLe.1
  have hpowImpl : (100 : ℝ) ≤ (L.U : ℝ) ^ 20 :=
    hU.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hcard : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast hok.card
  have hexpImpl : Real.exp (-L.x) ≤ Real.exp (n * L.S.memOfValuationLeOne - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [hL.arithmeticOrder.2.2.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hIsProbabilityMeasureEqUnfold := hL.arithmeticOrder.2.2.1
  have hcard2 : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) = 2 * Fintype.card 𝒜 := by
    rw [Fintype.card_sum]; push_cast; ring
  have inlInr : (0 : ℝ) ≤ L.N := le_trans (Nat.cast_nonneg _) hcard
  have he0 := (Real.exp_pos (n * L.S.memOfValuationLeOne - L.x)).le
  have finsuppSingle_53 : 20 * (Fintype.card 𝒜 : ℝ) * Real.exp (-L.x) ≤ L.π := by
    have h1 : 20 * (Fintype.card 𝒜 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
    calc _ ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.memOfValuationLeOne - L.x) :=
          mul_le_mul h1 hexpImpl (Real.exp_pos _).le (by positivity)
      _ ≤ L.π := hIsProbabilityMeasureEqUnfold
  have hCardEqBy_49 : 2 * (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) * Real.exp (n * L.S.memOfValuationLeOne - L.x) ≤ L.π := by
    refine le_trans ?_ hIsProbabilityMeasureEqUnfold
    exact mul_le_mul_of_nonneg_right (by nlinarith) he0
  have hJImpl : 0 ≤ L.J := by
    have := hL.size.1
    have : 0 ≤ L.H + L.x := by
      linarith [hL.size.2.2.1, hL.size.2.2.2, (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U)]
    nlinarith [pow_nonneg (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U) 36]
  have hh : 0 ≤ L.h := by unfold LiftData.h; positivity
  have hε : 0 ≤ L.ε := by unfold LiftData.ε; positivity
  have hμ : 0 ≤ L.μ₁ := le_trans (by positivity) hL.lamBinEntropy_2.2.2.1
  obtain ⟨V, I, -, hV⟩ := boxMeasureIdentity (∅ : Finset MixedAlphabetIndex) z₂
  have hVc : LocMeasureCondition V z₂ 0 := leOfEq hV
  obtain ⟨y, hy, hLevelMapEqBy⟩ := hlift V hVc
  have prodMulDistribHprod := finishInProof_10 V z z₁ u L.x hu (by linarith [hL.size.2.2.1, hL.size.2.2.2,
    (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U)]) hVc hz
  have happ : eNNRealIdentity (fun v α => v (.inl α) + u * v (.inr α)) V = eNNRealIdentity (inlInr_50 u) V := rfl
  rw [happ] at prodMulDistribHprod
  obtain ⟨g, hg⟩ := hZLoc _ Z z _ 0 prodMulDistribHprod hZImpl
  have hoff : subalgebraMvPolynomial (submoduleInProof_21 g (eNNRealIdentity (inlInr_50 u) V)) Z L.π := by
    unfold subalgebraMvPolynomial at hg ⊢
    linarith
  have hfam : L.S.FamImpl V L.π := by
    intro P hP
    obtain ⟨E, hE⟩ := (finishInProof_6 V z₂ L.x hVc).1 L.S hok.factorialBound P hP
    exact ⟨E, arithmeticElimInr_2 _ V E _ _ hE hCardEqBy_49⟩
  have hrep : L.S.SubmoduleFinrankBoundCondition V (fun _ : Unit => Sum.elim w fun l => u * w l) ((1 : ℝ≥0) • a) y
      (1 * (c * L.ε)) (90 * L.π) (c * L.μ₁) := by
    rw [one_smul, one_mul]
    refine (finishInProof L.S).mono hLevelMapEqBy le_rfl fun P hP hq => ?_
    exact (finishInProof_3 L.S P V _ a y _ _ hP hq).isOpenMemTarget y _ _ (by rw [dist_self, zero_add])
      (by linarith [hL.arithmeticOrder.1])
  have hD : A.D y ≤ (1 : ℝ≥0) * (D + ((c + 1 : ℕ) : ℝ) * L.h) := by
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [hy.2.2]
  obtain ⟨y', hy', hHy_5⟩ :=
    finish L hL V Z (inlInr_50 u) _ (fun _ : Unit => w) a y g 1 _ _ _ one_pos
    hy.1 hD hrep hfam (fun α => hVc.1 α) hoff (inlInrGtElim u w)
    (by have := hok.card; rw [Fintype.card_sum] at this; omega) hok.sum
  refine ⟨y', hy', (finishInProof L.S).mono hHy_5 ?_ fun P hP hq => ?_⟩
  · push_cast
    nlinarith
  · refine (finishInProof_3 L.S P Z _ a y' _ _ hP hq).isOpenMemTarget y' _ _ ?_ le_rfl
    rw [dist_self, zero_add]
    push_cast
    linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open NumberField Module Arithmetic.modularFormCard

variable {F : Type} [Field F] [NumberField F]

private theorem valueNonneg_48 : 0 ≤ cfInProof F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem logBound_462 : 4 * (1 + Real.log (finrank ℚ F)) ^ 2 ≤ logFinrank_2 F := by
  have := valueNonneg_48 (F := F)
  unfold logFinrank_2
  nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]

private theorem valueNonneg_211 : 0 ≤ logFinrank_2 F :=
  le_trans (by positivity) (logBound_462 (F := F))

private theorem clogLeMul (d : ℕ) (hd : 0 < d) : 2 ^ Nat.clog 2 (d + 1) ≤ 4 * d := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := d + 1) (by omega)
  have hr : 0 < Nat.clog 2 (d + 1) := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t, Nat.clog 2 (d + 1) = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hr).symm⟩
  rw [ht, pow_succ]
  rw [ht] at h
  change 2 ^ t < d + 1 at h
  omega

private theorem emptyIdentity_7 {d r : ℕ} (h : d + 1 ≤ 2 ^ r) :
    ∃ e : Option (Fin d) ↪ Finset (Fin r), e none = ∅ := by
  classical
  obtain ⟨e₀⟩ : Nonempty (Option (Fin d) ↪ Finset (Fin r)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨e₀.trans (Equiv.swap (e₀ none) ∅).toEmbedding, by simp⟩

private theorem valueEqZero_330 : varLocalHeight (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  simp [varLocalHeight, h]

private theorem valueEqZero_390 : varLocalHeight (0 : 𝓞 F) = 0 := by
  have h : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  simp [varLocalHeight, h]

private theorem houseLeExp (x : 𝓞 F) : house (x : F) ≤ Real.exp (varLocalHeight x) := by
  rw [varLocalHeight, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

private theorem oneLeExpExpLe {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)} (hω : BasisFinrankHouseGramSchmidtData F ω)
    (j : Fin (finrank ℚ F)) : varLocalHeight (ω j) ≤ logFinrank_2 F := by
  have hS : 1 ≤ expLog F := Real.one_le_exp (by positivity)
  have hD : 1 ≤ Real.exp (cfInProof F) := Real.one_le_exp valueNonneg_48
  calc varLocalHeight (ω j) ≤ Real.log (expLog F * Real.exp (cfInProof F)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
          (max_le (one_le_mul_of_one_le_of_one_le hS hD) (hω.normLeHeight j))
    _ = 4 * (1 + Real.log (finrank ℚ F)) ^ 2 + cfInProof F := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, expLog, Real.log_exp]
    _ ≤ logFinrank_2 F := by
        unfold logFinrank_2
        nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]

theorem basisFinrank_2 : TypConditionCondition := by
  intro basis F _ _
  classical
  obtain ⟨ω, hω⟩ := basis F
  have hd0Impl : 0 < finrank ℚ F := finrank_pos
  obtain ⟨e, he⟩ := emptyIdentity_7 (d := finrank ℚ F) (r := Nat.clog 2 (finrank ℚ F + 1))
    (Nat.le_pow_clog (by norm_num) _)
  let m : Option (Fin (finrank ℚ F)) → 𝓞 F := fun o => o.elim 1 fun j => ω j
  refine ⟨⟨Nat.clog 2 (finrank ℚ F + 1), clogLeMul _ hd0Impl, Function.extend e m 0, ?_, ?_, ?_⟩⟩
  · rw [← he, e.injective.extend_apply]
    rfl
  · intro I
    by_cases h : ∃ o, e o = I
    · obtain ⟨o, rfl⟩ := h
      rw [e.injective.extend_apply]
      cases o with
      | none => exact valueEqZero_330.trans_le valueNonneg_211
      | some j => exact oneLeExpExpLe hω j
    · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, valueEqZero_390]
      exact valueNonneg_211
  · intro x
    let c : Option (Fin (finrank ℚ F)) → ℤ := fun o => o.elim 0 fun j => ω.repr x j
    refine ⟨Function.extend e c 0, ?_, ?_, ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map,
        Fintype.sum_option]
      · simp only [e.injective.extend_apply, c, m, Option.elim, Int.cast_zero, zero_mul, zero_add]
        conv_lhs => rw [← ω.sum_repr x]
        simp [zsmul_eq_mul]
      · intro I _ hI
        have h : ¬∃ o, e o = I := fun ⟨o, ho⟩ => hI (Finset.mem_map.2 ⟨o, Finset.mem_univ _, ho⟩)
        rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, Int.cast_zero, zero_mul]
    · rintro rfl
      funext I
      by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        cases o <;> simp [c]
      · rw [Function.extend_apply' _ _ _ h]
    · intro I
      have hpos : 0 ≤ Real.exp (logFinrank_2 F + varLocalHeight x) := (Real.exp_pos _).le
      by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        cases o with
        | none => simpa [c] using hpos
        | some j =>
          have hS : expLog F ≤ Real.exp (logFinrank_2 F) :=
            Real.exp_le_exp.2 logBound_462
          calc |((ω.repr x j : ℤ) : ℝ)| ≤ expLog F * house (x : F) := hω.hReprLeExpLog x j
            _ ≤ Real.exp (logFinrank_2 F) * Real.exp (varLocalHeight x) :=
              mul_le_mul hS (houseLeExp x) (house_nonneg _) (Real.exp_pos _).le
            _ = Real.exp (logFinrank_2 F + varLocalHeight x) := (Real.exp_add _ _).symm
      · rw [Function.extend_apply' _ _ _ h]
        simpa using hpos

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end
