import Mathlib
import P.SiegelModularVarieties.EtaleCoordinates.IdealConditionCondition
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelModularVarieties.SequenceOfBlowupsCondition

section Calculus
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

private lemma analyticAtGtMvPolynomial {σ : Type} (f : E → σ → ℝ) (x : E)
    (hf : ∀ e, AnalyticAt ℝ (fun y => f y e) x) (P : MvPolynomial σ ℝ) :
    AnalyticAt ℝ (fun y => MvPolynomial.eval (f y) P) x := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (hf i)

private lemma analyticAtGtLog {σ : Type} (f : E → σ → ℝ) (x : E)
    (hf : ∀ e, AnalyticAt ℝ (fun y => f y e) x) (P : MvPolynomial σ ℝ)
    (hP : 0 < MvPolynomial.eval (f x) P) :
    AnalyticAt ℝ (fun y => Real.log (MvPolynomial.eval (f y) P)) x :=
  AnalyticAt.comp (f := fun y => MvPolynomial.eval (f y) P) (analyticAt_log hP)
    (analyticAtGtMvPolynomial f x hf P)

private lemma mvPolynomialLePow {σ : Type} (P : MvPolynomial σ ℝ) : ∃ (A : ℝ) (d : ℕ), 0 ≤ A ∧
    ∀ (x : σ → ℝ) (X : ℝ), 1 ≤ X → (∀ e, |x e| ≤ X) → |MvPolynomial.eval x P| ≤ A * X ^ d := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨|a|, 0, abs_nonneg a, fun x X _ _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨A, d, hA, h⟩ := hp
    obtain ⟨A', d', hA', h'⟩ := hq
    refine ⟨A + A', max d d', add_nonneg hA hA', fun x X hX hx => ?_⟩
    rw [MvPolynomial.eval_add, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ((h x X hX hx).trans ?_) ((h' x X hX hx).trans ?_))
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (le_max_left d d')) hA
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (le_max_right d d')) hA'
  | mul_X p i hp =>
    obtain ⟨A, d, hA, h⟩ := hp
    refine ⟨A, d + 1, hA, fun x X hX hx => ?_⟩
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_X, abs_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul (h x X hX hx) (hx i) (abs_nonneg _)
      (mul_nonneg hA (pow_nonneg (zero_le_one.trans hX) d))

variable {m n m' n' : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private lemma singleIdentity_123 (L : Matrix m n ℝ →ₗ[ℝ] Matrix m' n' ℝ) (M : Matrix m n ℝ) (i : m')
    (j : n') : L M i j = ∑ k, ∑ l, M k l * L (single k l 1) i j := by
  conv_lhs => rw [matrix_eq_sum_single M]
  have hs : ∀ k l, single k l (M k l) = M k l • single k l (1 : ℝ) := fun k l => by
    ext a b
    by_cases h : k = a ∧ l = b <;> simp_all
  simp only [hs, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

private lemma singleSingleIdentityGt (L : Matrix m n ℝ →ₗ[ℝ] Matrix m' n' ℝ) (F : E → Matrix m n ℝ) (s : Set E)
    (hF : AnalyticOnNhdMatrixCondition ℝ F s) : AnalyticOnNhdMatrixCondition ℝ (fun x => L (F x)) s := by
  intro i j x hx
  have he : (fun y => L (F y) i j) = ∑ k, ∑ l, fun y => F y k l * L (single k l 1) i j := by
    ext y
    simp [singleIdentity_123 L (F y) i j, Finset.sum_apply]
  rw [he]
  exact Finset.analyticAt_sum _ fun k _ => Finset.analyticAt_sum _ fun l _ =>
    (hF k l x hx).mul analyticAt_const

private lemma matrixIdentity_1120 (L : Matrix m n ℝ →ₗ[ℝ] Matrix m' n' ℝ) (F : E → Matrix m n ℝ) (x v : E)
    (hF : ∀ i j, DifferentiableAt ℝ (fun y => F y i j) x) :
    matrixInProof_35 ℝ (fun y => L (F y)) x v = L (matrixInProof_35 ℝ F x v) := by
  ext i j
  have he : (fun y => L (F y) i j) = fun y => ∑ k, ∑ l, F y k l * L (single k l 1) i j :=
    funext fun y => singleIdentity_123 L (F y) i j
  have hd : HasFDerivAt (fun y => ∑ k, ∑ l, F y k l * L (single k l 1) i j)
      (∑ k, ∑ l, L (single k l 1) i j • fderiv ℝ (fun y => F y k l) x) x :=
    HasFDerivAt.fun_sum fun k _ => HasFDerivAt.fun_sum fun l _ => (hF k l).hasFDerivAt.mul_const _
  rw [singleIdentity_123 L (matrixInProof_35 ℝ F x v) i j]
  simp only [matrixInProof_35, of_apply, he, hd.fderiv, _root_.sum_apply,
    _root_.smul_apply, smul_eq_mul, mul_comm]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
private lemma matrixIdentity_78 (F : E' → Matrix m n ℝ) (τ : E → E') (x v : E)
    (hF : ∀ i j, DifferentiableAt ℝ (fun y => F y i j) (τ x)) (hτ : DifferentiableAt ℝ τ x) :
    matrixInProof_35 ℝ (fun y => F (τ y)) x v = matrixInProof_35 ℝ F (τ x) (fderiv ℝ τ x v) := by
  ext i j
  have h := fderiv_comp x (hF i j) hτ
  simp only [matrixInProof_35, of_apply]
  exact congrArg (fun T => T v) h

end Calculus

theorem idealConditionHopen_2 : existsBoundOfContinuousOnMap := by
  intro _ idealCondition hK1 g p r _ _ _ _ R B hB
  obtain ⟨hopen, hJvImpl, -⟩ := idealCondition g
  obtain ⟨Q, hQ⟩ : ∃ Q : MvPolynomial (nonUnitalSubalgebra g × nonUnitalSubalgebra g) ℝ, Q = Matrix.det (Matrix.of fun a b : r =>
      ∑ k, ∑ l, MvPolynomial.C (B k a) * R.Hp k l * MvPolynomial.C (B l b)) := ⟨_, rfl⟩
  have hEvalIdentity_38 : ∀ J : matrixSymplecticGroup g ℝ,
      MvPolynomial.eval (fun e => J e.1 e.2) Q = (Bᵀ * matrixMvPolynomial_6 R.Hp J * B).det := by
    intro J
    rw [hQ, RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    ext a b
    simp [Matrix.mul_apply, Finset.sum_mul, matrixMvPolynomial_6]
    rw [Finset.sum_comm]
  have hpos : ∀ v ∈ submoduleInProof_11 g, 0 < (Bᵀ * matrixMvPolynomial_6 R.Hp (castAddNatAdd v) * B).det := fun v hvImpl => by
    have h := (R.pos v hvImpl).conjTranspose_mul_mul_same hB
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact h.det_pos
  have fMembership : ∀ v ∈ submoduleInProof_11 g, ∀ i j, AnalyticAt ℝ (fun w => matrixMvPolynomial_6 R.Hp (castAddNatAdd w) i j) v :=
    fun v hvImpl i j => by
      simp only [matrixMvPolynomial_6, of_apply]
      have h := analyticAtGtMvPolynomial (E := submoduleInProof_9 g) (fun w e => castAddNatAdd w e.1 e.2) v (fun e => hJvImpl e.1 e.2 v hvImpl)
        (R.Hp i j)
      exact h
  have key : ∀ (τ : ℂ → submoduleInProof_9 g) (u : ℂ), AnalyticAt ℂ τ u → τ u ∈ submoduleInProof_11 g →
      0 ≤ relativeInequalityAtDet (fun z => logDet_2 (matrixMvPolynomial_6 R.Hp (castAddNatAdd (τ z))) B) u ∧
      (relativeInequalityAtDet (fun z => logDet_2 (matrixMvPolynomial_6 R.Hp (castAddNatAdd (τ z))) B) u = 0 →
        ∃ C : Matrix r r ℝ, R.matrixInProof_114 (matrixInProof_35 ℝ (fun z => castAddNatAdd (τ z)) u 1) * B = B * C) := by
    intro τ u hτ hu
    have logHeightLeFinrank : ∀ᶠ z in 𝓝 u, AnalyticAt ℂ τ z ∧ τ z ∈ submoduleInProof_11 g :=
      hτ.eventually_analyticAt.and (hτ.continuousAt.preimage_mem_nhds (hopen.mem_nhds hu))
    have hMvPolynomialNeZero_2 : ∀ z, AnalyticAt ℂ τ z → τ z ∈ submoduleInProof_11 g → ∀ i j,
        AnalyticAt ℝ (fun y => castAddNatAdd (τ y) i j) z := fun z hz hzs i j =>
      (hJvImpl i j (τ z) hzs).comp (hz.restrictScalars (𝕜 := ℝ))
    have hAn : AnalyticOnNhdMatrixCondition ℝ (fun z => castAddNatAdd (τ z)) {u} := fun i j z hz => by
      rw [Set.mem_singleton_iff.mp hz]
      exact hMvPolynomialNeZero_2 u hτ hu i j
    have hH : AnalyticOnNhdMatrixCondition ℝ (fun z => matrixMvPolynomial_6 R.Hp (castAddNatAdd (τ z))) {u} := fun i j z hz => by
      rw [Set.mem_singleton_iff.mp hz]
      exact (fMembership (τ u) hu i j).comp (hτ.restrictScalars (𝕜 := ℝ))
    have hrel : ∀ᶠ z in 𝓝 u, (matrixMvPolynomial_6 R.Hp (castAddNatAdd (τ z))).PosDef ∧ ∀ w : ℂ,
        matrixInProof_35 ℝ (fun y => matrixMvPolynomial_6 R.Hp (castAddNatAdd (τ y))) z w =
          matrixMvPolynomial_6 R.Hp (castAddNatAdd (τ z)) * matrixInProof_35 ℝ (fun y => R.matrixInProof_114 (castAddNatAdd (τ y))) z (I * w) := by
      filter_upwards [logHeightLeFinrank] with z ⟨hz, hzs⟩
      refine ⟨R.pos _ hzs, fun w => ?_⟩
      have distMvPolynomial : DifferentiableAt ℝ τ z := (hz.restrictScalars (𝕜 := ℝ)).differentiableAt
      have hI : fderiv ℝ τ z (I * w) = I • fderiv ℝ τ z w := by
        rw [(hz.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
        simp only [ContinuousLinearMap.coe_restrictScalars']
        rw [← smul_eq_mul, map_smul]
      rw [matrixIdentity_78 (fun v => matrixMvPolynomial_6 R.Hp (castAddNatAdd v)) τ z w
          (fun i j => (fMembership _ hzs i j).differentiableAt) distMvPolynomial, R.aevalEqPolynomial _ hzs,
        matrixIdentity_1120 R.matrixInProof_114 (fun y => castAddNatAdd (τ y)) z (I * w)
          (fun i j => (hMvPolynomialNeZero_2 z hz hzs i j).differentiableAt),
        matrixIdentity_78 castAddNatAdd τ z (I * w) (fun i j => (hJvImpl i j _ hzs).differentiableAt) distMvPolynomial, hI]
    have hK : AnalyticOnNhdMatrixCondition ℝ (fun z => R.matrixInProof_114 (castAddNatAdd (τ z))) {u} := singleSingleIdentityGt R.matrixInProof_114 _ _ hAn
    obtain ⟨h0, h1⟩ := hK1 p r _ _ B u hH hK hrel hB
    refine ⟨h0, fun hl => ?_⟩
    obtain ⟨C, hC⟩ := h1 hl
    refine ⟨C, ?_⟩
    rwa [matrixIdentity_1120 R.matrixInProof_114 (fun y => castAddNatAdd (τ y)) u 1
      (fun i j => (hMvPolynomialNeZero_2 u hτ hu i j).differentiableAt)] at hC
  refine ⟨⟨fun v hvImpl => ?_, fun τ u hτ hu => (key τ u hτ hu).1, ?_⟩,
    fun τ u hτ hu hl => (key τ u hτ hu).2 hl⟩
  ·
    have he : (fun w => logDet_2 (matrixMvPolynomial_6 R.Hp (castAddNatAdd w)) B) =
        fun w => Real.log (MvPolynomial.eval (fun e => castAddNatAdd w e.1 e.2) Q) :=
      funext fun w => by rw [hEvalIdentity_38]; rfl
    rw [he]
    have hp : 0 < MvPolynomial.eval (fun e => castAddNatAdd v e.1 e.2) Q := by
      rw [hEvalIdentity_38]
      exact hpos v hvImpl
    have h := analyticAtGtLog (E := submoduleInProof_9 g) (σ := nonUnitalSubalgebra g × nonUnitalSubalgebra g) (fun w e => castAddNatAdd w e.1 e.2) v
      (fun e => hJvImpl e.1 e.2 v hvImpl) Q
    exact h hp
  ·
    obtain ⟨A, d, hA, hbdImpl⟩ := mvPolynomialLePow Q
    have hl2Impl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨Real.log (A + 1) / Real.log 2 + d,
      add_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hl2Impl.le) (Nat.cast_nonneg d),
      fun v hvImpl X hX hJImpl => ?_⟩
    have hClosedBallMembership : 0 < X := by linarith
    have hb := hbdImpl (fun e => castAddNatAdd v e.1 e.2) X (by linarith) (fun e => hJImpl e.1 e.2)
    rw [hEvalIdentity_38] at hb
    have hLogEqLogLeLog : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
    have hA1 : Real.log (A + 1) ≤ Real.log (A + 1) / Real.log 2 * Real.log X := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2Impl]
      exact mul_le_mul_of_nonneg_left hLogEqLogLeLog (Real.log_nonneg (by linarith))
    calc logDet_2 (matrixMvPolynomial_6 R.Hp (castAddNatAdd v)) B = Real.log (Bᵀ * matrixMvPolynomial_6 R.Hp (castAddNatAdd v) * B).det := rfl
      _ ≤ Real.log ((A + 1) * X ^ d) := by
        refine Real.log_le_log (hpos v hvImpl) ((le_abs_self _).trans (hb.trans ?_))
        exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hClosedBallMembership.le d)
      _ = Real.log (A + 1) + d * Real.log X := by
        rw [Real.log_mul (by linarith) (pow_pos hClosedBallMembership d).ne', Real.log_pow]
      _ ≤ (Real.log (A + 1) / Real.log 2 + d) * Real.log X := by
        rw [add_mul]
        linarith

end SiegelModularVarieties.SequenceOfBlowupsCondition
