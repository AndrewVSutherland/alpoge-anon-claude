import Mathlib
import P.SiegelModularVarieties.SiegelSpaceAction.SymFromRows

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelModularVarieties.SequenceOfBlowupsCondition

private lemma analyticOnNhdConstGt {m n : Type} (M : Matrix m n ℝ) (s : Set ℂ) : AnalyticOnNhdMatrixCondition ℝ (fun _ => M) s :=
  fun _ _ _ _ => analyticAt_const

private lemma matrixEqZero_21 {m n : Type} (M : Matrix m n ℝ) (z v : ℂ) : matrixInProof_35 ℝ (fun _ => M) z v = 0 := by
  ext i j
  simp [matrixInProof_35]

private lemma matrixIdentity_1258 {m n : Type} (f : ℂ → Matrix m n ℝ) (z v : ℂ) :
    matrixInProof_35 ℝ f z (-v) = -matrixInProof_35 ℝ f z v := by
  ext i j
  simp [matrixInProof_35]

private lemma matrixIdentity_1047 {m n : Type} (f : ℂ → Matrix m n ℝ) (z v : ℂ) :
    matrixInProof_35 ℝ (fun y => -f y) z v = -matrixInProof_35 ℝ f z v := by
  ext i j
  simp [matrixInProof_35, Matrix.neg_apply, fderiv_fun_neg]

private lemma fderivEqMatrix_3 {p : Type} [Fintype p] {M : ℂ → Matrix p p ℝ} {z : ℂ} (h : AnalyticOnNhdMatrixCondition ℝ M {z}) (v : ℂ) :
    fderiv ℝ (fun y => (M y).trace) z v = (matrixInProof_35 ℝ M z v).trace := by
  have hd : ∀ i ∈ (Finset.univ : Finset p), DifferentiableAt ℝ (fun y => M y i i) z :=
    fun i _ => (h i i z (Set.mem_singleton z)).differentiableAt
  simp only [Matrix.trace, Matrix.diag]
  rw [fderiv_fun_sum (A := fun i y => M y i i) hd]
  simp [matrixInProof_35]

private lemma posDefInProof_31 {p r : Type} [Fintype p] [Fintype r] {H : Matrix p p ℝ} (B : Matrix p r ℝ) (hH : H.PosDef)
    (hB : Function.Injective B.mulVec) : (Bᵀ * H * B).PosDef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.conjTranspose_mul_mul_same hB

private lemma matrixIdentity_1164 {p r : Type} [Fintype p] (extInProof : U1Impl) {H : ℂ → Matrix p p ℝ} {z : ℂ} (B : Matrix p r ℝ)
    (hH : AnalyticOnNhdMatrixCondition ℝ H {z}) : AnalyticOnNhdMatrixCondition ℝ (fun y => Bᵀ * H y * B) {z} ∧
      ∀ v, matrixInProof_35 ℝ (fun y => Bᵀ * H y * B) z v = Bᵀ * matrixInProof_35 ℝ H z v * B := by
  obtain ⟨h1, -, -⟩ := extInProof ℝ ℂ {z}
  obtain ⟨a1, d1⟩ := h1 r p p (fun _ => Bᵀ) H (analyticOnNhdConstGt _ _) hH
  obtain ⟨a2, d2⟩ := h1 r p r (fun y => Bᵀ * H y) (fun _ => B) a1 (analyticOnNhdConstGt _ _)
  refine ⟨a2, fun v => ?_⟩
  rw [d2 z (Set.mem_singleton z) v, d1 z (Set.mem_singleton z) v, matrixEqZero_21, matrixEqZero_21]
  simp

private lemma matrixIdentity_1037 {p r : Type} [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r] (extInProof : U1Impl) (hU2Impl : U2Impl) {H : ℂ → Matrix p p ℝ} {z : ℂ} (B : Matrix p r ℝ)
    (hH : AnalyticOnNhdMatrixCondition ℝ H {z}) (hdetImpl : (Bᵀ * H z * B).det ≠ 0) :
    AnalyticOnNhdMatrixCondition ℝ (fun y => continuousLinearMapProj (H y) B) {z} ∧ ∀ v, matrixInProof_35 ℝ (fun y => continuousLinearMapProj (H y) B) z v =
      B * (Bᵀ * H z * B)⁻¹ * Bᵀ * matrixInProof_35 ℝ H z v * (1 - continuousLinearMapProj (H z) B) := by
  obtain ⟨h1, -, h3⟩ := extInProof ℝ ℂ {z}
  obtain ⟨aG, instLogDetMax⟩ := matrixIdentity_1164 extInProof B hH
  have hMulIdentity_305 : AnalyticOnNhdMatrixCondition ℝ (fun y => (Bᵀ * H y * B)⁻¹) {z} :=
    (h3 r _ aG).2.2 fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hdetImpl
  obtain ⟨a1, d1⟩ := h1 p r r (fun _ => B) _ (analyticOnNhdConstGt _ _) hMulIdentity_305
  obtain ⟨a2, d2⟩ := h1 p r p _ (fun _ => Bᵀ) a1 (analyticOnNhdConstGt _ _)
  obtain ⟨a3, d3⟩ := h1 p p p _ H a2 hH
  refine ⟨a3, fun v => ?_⟩
  have hMulIdentity_438 := (hU2Impl ℝ ℂ r (fun y => Bᵀ * H y * B) z v aG hdetImpl).1
  show matrixInProof_35 ℝ (fun y => B * (Bᵀ * H y * B)⁻¹ * Bᵀ * H y) z v = _
  rw [d3 z (Set.mem_singleton z) v, d2 z (Set.mem_singleton z) v, d1 z (Set.mem_singleton z) v,
    matrixEqZero_21, matrixEqZero_21, hMulIdentity_438, instLogDetMax]
  simp only [continuousLinearMapProj, Matrix.mul_sub, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add,
    add_zero, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  abel

private lemma fderivEqMatrix_4 {p r : Type} [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r] (extInProof : U1Impl) (hU2Impl : U2Impl) {H K : ℂ → Matrix p p ℝ} {z : ℂ}
    (B : Matrix p r ℝ) (hH : AnalyticOnNhdMatrixCondition ℝ H {z}) (hpos : (H z).PosDef)
    (hHK : ∀ w, matrixInProof_35 ℝ H z w = H z * matrixInProof_35 ℝ K z (I * w)) (hB : Function.Injective B.mulVec) (w : ℂ) :
    fderiv ℝ (fun u => logDet_2 (H u) B) z w = (continuousLinearMapProj (H z) B * matrixInProof_35 ℝ K z (I * w)).trace := by
  obtain ⟨-, -, h3⟩ := extInProof ℝ ℂ {z}
  obtain ⟨aG, instLogDetMax⟩ := matrixIdentity_1164 extInProof B hH
  have hDPos := (posDefInProof_31 B hpos hB).det_pos
  have hdiff : DifferentiableAt ℝ (fun y => (Bᵀ * H y * B).det) z :=
    ((h3 r _ aG).1 z (Set.mem_singleton z)).differentiableAt
  have differentiableOnEqExp := (hdiff.hasFDerivAt.log hDPos.ne').fderiv
  simp only [logDet_2]
  rw [differentiableOnEqExp, FunLike.coe_smul, Pi.smul_apply, (hU2Impl ℝ ℂ r _ z w aG hDPos.ne').2, instLogDetMax, hHK, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hDPos.ne', one_mul]
  set A := matrixInProof_35 ℝ K z (I * w)
  rw [show (Bᵀ * H z * B)⁻¹ * (Bᵀ * (H z * A) * B) = ((Bᵀ * H z * B)⁻¹ * Bᵀ * H z * A) * B by
    simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  simp only [continuousLinearMapProj, Matrix.mul_assoc]

private lemma fderivEqMatrix_2 {p r : Type} [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r] (extInProof : U1Impl) (hU2Impl : U2Impl) {H K : ℂ → Matrix p p ℝ} {z : ℂ}
    (B : Matrix p r ℝ) (hH : AnalyticOnNhdMatrixCondition ℝ H {z}) (hK : AnalyticOnNhdMatrixCondition ℝ K {z}) (hpos : (H z).PosDef)
    (hHK : ∀ w, matrixInProof_35 ℝ H z w = H z * matrixInProof_35 ℝ K z (I * w)) (hB : Function.Injective B.mulVec) (w : ℂ) :
    fderiv ℝ (fun u => (continuousLinearMapProj (H u) B * matrixInProof_35 ℝ K u (I * w)).trace) z w =
      (continuousLinearMapProj (H z) B * matrixInProof_35 ℝ K z (I * w) * (1 - continuousLinearMapProj (H z) B) * matrixInProof_35 ℝ K z (I * w)).trace +
      (continuousLinearMapProj (H z) B * matrixInProof_35 ℝ (fun u => matrixInProof_35 ℝ K u (I * w)) z w).trace := by
  obtain ⟨h1, h2, -⟩ := extInProof ℝ ℂ {z}
  have hdetImpl := (posDefInProof_31 B hpos hB).det_pos.ne'
  obtain ⟨depInProof_5, derivationSubmodule⟩ := matrixIdentity_1037 extInProof hU2Impl B hH hdetImpl
  have monotoneIterateOfIdLeAckLe := (h2 p p K hK (I * w)).1
  obtain ⟨elimInProof_8, hDistPairCondition⟩ := h1 p p p _ _ depInProof_5 monotoneIterateOfIdLeAckLe
  rw [fderivEqMatrix_3 elimInProof_8, hDistPairCondition z (Set.mem_singleton z), derivationSubmodule, hHK, Matrix.trace_add]
  congr 1
  simp only [continuousLinearMapProj, Matrix.mul_assoc]

private lemma matrixIsSymm_17 {p : Type} {H : ℂ → Matrix p p ℝ} {z : ℂ} (h : ∀ᶠ u in 𝓝 z, (H u).PosDef) (v : ℂ) :
    (matrixInProof_35 ℝ H z v).IsSymm := by
  have hs : ∀ i j, (fun y => H y j i) =ᶠ[𝓝 z] fun y => H y i j := fun i j =>
    h.mono fun u hu => by simpa using hu.isHermitian.apply i j
  refine Matrix.IsSymm.ext fun i j => ?_
  simp only [matrixInProof_35, Matrix.of_apply]
  rw [(hs i j).fderiv_eq]

theorem submoduleMatrix_62 : submoduleMatrix_31 := by
  intro extInProof hU2Impl traceInProof_9 p r _ _ _ _ H K B u0 hH hK logHeightLeFinrank hB
  have mvPowerSeriesCoeff : ∀ {F : ℂ → Matrix p p ℝ}, AnalyticOnNhdMatrixCondition ℝ F {u0} → ∀ᶠ u in 𝓝 u0, AnalyticOnNhdMatrixCondition ℝ F {u} := by
    intro F hF
    have h : ∀ i j, ∀ᶠ u in 𝓝 u0, AnalyticAt ℝ (fun x => F x i j) u := fun i j =>
      (hF i j u0 (Set.mem_singleton u0)).eventually_analyticAt
    filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 (h i)] with u hu
    intro i j x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact hu i j
  have hMvPolynomialIdentity_3 := (mvPowerSeriesCoeff hH).and logHeightLeFinrank
  have hφ : ∀ w, (fun u => fderiv ℝ (fun u => logDet_2 (H u) B) u w) =ᶠ[𝓝 u0]
      fun u => (continuousLinearMapProj (H u) B * matrixInProof_35 ℝ K u (I * w)).trace := fun w =>
    hMvPolynomialIdentity_3.mono fun u hu => fderivEqMatrix_4 extInProof hU2Impl B hu.1 hu.2.1 hu.2.2 hB w
  have hPosDefEqSelfOfNhds : (H u0).PosDef := logHeightLeFinrank.self_of_nhds.1
  have hSelfOfNhdsIdentity_3 := logHeightLeFinrank.self_of_nhds.2
  have hsecImpl : ∀ w, fderiv ℝ (fun z => fderiv ℝ (fun u => logDet_2 (H u) B) z w) u0 w =
      (continuousLinearMapProj (H u0) B * matrixInProof_35 ℝ K u0 (I * w) * (1 - continuousLinearMapProj (H u0) B) * matrixInProof_35 ℝ K u0 (I * w)).trace +
      (continuousLinearMapProj (H u0) B * matrixInProof_35 ℝ (fun u => matrixInProof_35 ℝ K u (I * w)) u0 w).trace := fun w => by
    rw [(hφ w).fderiv_eq, fderivEqMatrix_2 extInProof hU2Impl B hH hK hPosDefEqSelfOfNhds hSelfOfNhdsIdentity_3 hB w]
  have hMatrixGt_2 : matrixInProof_35 ℝ (fun u => matrixInProof_35 ℝ K u (I * I)) u0 I = -matrixInProof_35 ℝ (fun u => matrixInProof_35 ℝ K u (I * 1)) u0 1 := by
    have h2 := ((extInProof ℝ ℂ {u0}).2.1 p p K hK I).2 u0 (Set.mem_singleton u0) 1
    simp only [Complex.I_mul_I, mul_one, matrixIdentity_1258]
    rw [matrixIdentity_1047, h2]
  have hsym : ∀ w, (H u0 * matrixInProof_35 ℝ K u0 (I * w)).IsSymm := fun w => by
    rw [← hSelfOfNhdsIdentity_3 w]
    exact matrixIsSymm_17 (logHeightLeFinrank.mono fun u hu => hu.1) w
  obtain ⟨hY0Impl, -⟩ := traceInProof_9 p r (H u0) _ B hPosDefEqSelfOfNhds (hsym 1) hB
  obtain ⟨hZ0, hZImpl⟩ := traceInProof_9 p r (H u0) _ B hPosDefEqSelfOfNhds (hsym I) hB
  have fderivInProof_20 : relativeInequalityAtDet (fun u => logDet_2 (H u) B) u0 =
      (continuousLinearMapProj (H u0) B * matrixInProof_35 ℝ K u0 (I * 1) * (1 - continuousLinearMapProj (H u0) B) * matrixInProof_35 ℝ K u0 (I * 1)).trace +
      (continuousLinearMapProj (H u0) B * matrixInProof_35 ℝ K u0 (I * I) * (1 - continuousLinearMapProj (H u0) B) * matrixInProof_35 ℝ K u0 (I * I)).trace := by
    simp only [relativeInequalityAtDet]
    rw [hsecImpl 1, hsecImpl I, hMatrixGt_2, Matrix.mul_neg, Matrix.trace_neg]
    ring
  refine ⟨fderivInProof_20 ▸ add_nonneg hY0Impl hZ0, fun h0 => ?_⟩
  rw [fderivInProof_20] at h0
  obtain ⟨C, hC⟩ := hZImpl (by linarith)
  refine ⟨-C, ?_⟩
  rw [Complex.I_mul_I, matrixIdentity_1258, Matrix.neg_mul] at hC
  rw [Matrix.mul_neg, ← hC, neg_neg]

end SiegelModularVarieties.SequenceOfBlowupsCondition
