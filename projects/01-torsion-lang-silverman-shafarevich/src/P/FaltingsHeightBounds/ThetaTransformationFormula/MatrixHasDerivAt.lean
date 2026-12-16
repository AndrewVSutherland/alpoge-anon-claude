module
public import P.FaltingsHeightBounds.ThetaTransformationFormula.ArithmeticAbelianHeightsCondition4

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private def continuousLinearMapProj_11 (u : Fin g → ℂ) : (Fin g → Fin g → ℂ) →L[ℂ] ℂ :=
  ∑ i, ∑ j, (Real.pi * I * u i * u j) •
    ((ContinuousLinearMap.proj j : (Fin g → ℂ) →L[ℂ] ℂ).comp (ContinuousLinearMap.proj i))

private lemma sumIdentity_755 (u : Fin g → ℂ) (τ : Fin g → Fin g → ℂ) :
    continuousLinearMapProj_11 u τ = ∑ i, ∑ j, Real.pi * I * u i * u j * τ i j := by
  simp [continuousLinearMapProj_11]

private lemma matrixIdentity_1190 (u : Fin g → ℂ) (τ : Fin g → Fin g → ℂ) :
    Real.pi * I * (u ⬝ᵥ Matrix.of τ *ᵥ u) = continuousLinearMapProj_11 u τ := by
  rw [sumIdentity_755]
  simp only [dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma evalEqMatrix_10 (u : Fin g → ℂ) (D : Matrix (Fin g) (Fin g) ℂ) :
    eval u (mvPolynomialInProof_172 D) = continuousLinearMapProj_11 u (Matrix.of.symm D) := by
  rw [sumIdentity_755]
  simp only [mvPolynomialInProof_172, map_mul, map_sum, eval_C, eval_X, Finset.mul_sum,
    Matrix.of_symm_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private def arithmeticAbelianHeights_333 {M : ℕ} (c : CharZeroDerivationRankGermData g M) (u : Fin g → ℂ) : ℂ :=
  2 * Real.pi * I * (u ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M)

private lemma matrixEqEval_8 (M : ℕ) (P : MvPolynomial (Fin g) ℂ) (τ : Fin g → Fin g → ℂ)
    (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) :
    evalDual_2 M P (Matrix.of τ) c n = eval (dualInProof_14 c n) P *
      exp (continuousLinearMapProj_11 (dualInProof_14 c n) τ + arithmeticAbelianHeights_333 c (dualInProof_14 c n)) := by
  rw [evalDual_2, matrixIdentity_1190, arithmeticAbelianHeights_333]

private lemma mulEqEval_5 (M : ℕ) (P Q : MvPolynomial (Fin g) ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) :
    evalDual_2 M (P * Q) τ c n =
      eval (dualInProof_14 c n) Q * evalDual_2 M P τ c n := by
  simp only [evalDual_2, eval_mul]
  ring

private lemma matrixGt_72 (M : ℕ) (P : MvPolynomial (Fin g) ℂ) (c : CharZeroDerivationRankGermData g M)
    (n : Fin g → ℤ) (τ : Fin g → Fin g → ℂ) :
    HasFDerivAt (fun τ : Fin g → Fin g → ℂ => evalDual_2 M P (Matrix.of τ) c n)
      (evalDual_2 M P (Matrix.of τ) c n • continuousLinearMapProj_11 (dualInProof_14 c n)) τ := by
  simp_rw [matrixEqEval_8]
  have := (((continuousLinearMapProj_11 (dualInProof_14 c n)).hasFDerivAt (x := τ)).add_const
    (arithmeticAbelianHeights_333 c (dualInProof_14 c n))).cexp.const_mul (eval (dualInProof_14 c n) P)
  convert this using 1
  rw [smul_smul]

private lemma normLeSum_8 (u : Fin g → ℂ) :
    ‖continuousLinearMapProj_11 u‖ ≤ ∑ i, ∑ j, Real.pi * ‖u i * u j‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun τ => ?_
  rw [sumIdentity_755, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hτ : ‖τ i j‖ ≤ ‖τ‖ := (norm_le_pi_norm (τ i) j).trans (norm_le_pi_norm τ i)
  calc ‖(Real.pi : ℂ) * I * u i * u j * τ i j‖ = Real.pi * ‖u i * u j‖ * ‖τ i j‖ := by
        simp only [norm_mul, Complex.norm_I, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le]
        ring
    _ ≤ Real.pi * ‖u i * u j‖ * ‖τ‖ := by gcongr

private lemma dualLeSum (M : ℕ) (P : MvPolynomial (Fin g) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) :
    ‖evalDual_2 M P τ c n • continuousLinearMapProj_11 (dualInProof_14 c n)‖ ≤
      ∑ i, ∑ j, Real.pi * ‖evalDual_2 M (P * (X i * X j)) τ c n‖ := by
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_left (normLeSum_8 _) (norm_nonneg _)).trans
    (le_of_eq ?_)
  simp only [Finset.mul_sum, mulEqEval_5, norm_mul, eval_mul, eval_X]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma matrixGt_65 (hS : MvPolynomialMatrixCondition_4) (M : ℕ)
    (P : MvPolynomial (Fin g) ℂ) (c : CharZeroDerivationRankGermData g M) (τ₀ : Fin g → Fin g → ℂ)
    (isSymmInProof_32 : Matrix.of τ₀ ∈ matrixInProof_141 g) :
    Summable (fun n =>
      evalDual_2 M P (Matrix.of τ₀) c n • continuousLinearMapProj_11 (dualInProof_14 c n)) ∧
    HasFDerivAt (fun τ : Fin g → Fin g → ℂ => evalDual M P (Matrix.of τ) c)
      (∑' n, evalDual_2 M P (Matrix.of τ₀) c n • continuousLinearMapProj_11 (dualInProof_14 c n))
      τ₀ := by
  obtain ⟨U, hU, b, hb, hbUImpl⟩ := hS g M P (Matrix.of τ₀) isSymmInProof_32
  choose V hV w hw hwV using fun i j : Fin g => hS g M (P * (X i * X j)) (Matrix.of τ₀) isSymmInProof_32
  have algebraMapAdjoinRoot : Continuous (Matrix.of : (Fin g → Fin g → ℂ) → Matrix (Fin g) (Fin g) ℂ) :=
    continuous_id
  have logHeightLeFinrank : ∀ᶠ τ in 𝓝 τ₀, Matrix.of τ ∈ U ∧ ∀ i j, Matrix.of τ ∈ V i j :=
    (algebraMapAdjoinRoot.tendsto τ₀).eventually (Filter.Eventually.and hU
      (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => hV i j))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 logHeightLeFinrank
  have hu : Summable fun n => ∑ i, ∑ j, Real.pi * w i j n :=
    summable_sum fun i _ => summable_sum fun j _ => (hw i j).mul_left _
  have hf' : ∀ n τ, τ ∈ Metric.ball τ₀ ε →
      ‖evalDual_2 M P (Matrix.of τ) c n • continuousLinearMapProj_11 (dualInProof_14 c n)‖ ≤
        ∑ i, ∑ j, Real.pi * w i j n :=
    fun n τ hτ => (dualLeSum M P (Matrix.of τ) c n).trans
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hwV i j _ ((hball τ hτ).2 i j) c n) Real.pi_pos.le)
  have h₀ : τ₀ ∈ Metric.ball τ₀ ε := Metric.mem_ball_self hε
  refine ⟨hu.of_norm_bounded fun n => hf' n τ₀ h₀, ?_⟩
  exact hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball τ₀ ε).isPreconnected (fun n τ _ => matrixGt_72 M P c n τ) hf' h₀
    (hb.of_norm_bounded fun n => hbUImpl _ (hball τ₀ h₀).1 c n) h₀

public theorem matrixHasDerivAt : ArithmeticAbelianHeightsCondition_284 := by
  intro hS g M P c
  have hD : ∀ τ ∈ matrixInProof_141 g, ∀ D : Matrix (Fin g) (Fin g) ℂ,
      HasDerivAt (fun t : ℂ => evalDual M P (τ + t • D) c)
        (evalDual M (P * mvPolynomialInProof_172 D) τ c) 0 := by
    intro τ hτ D
    have hτ' : Matrix.of (Matrix.of.symm τ) ∈ matrixInProof_141 g := by simpa using hτ
    obtain ⟨hsum, hF⟩ := matrixGt_65 hS M P c _ hτ'
    have hLogBound_36 : HasDerivAt (fun t : ℂ => Matrix.of.symm τ + t • Matrix.of.symm D)
        (Matrix.of.symm D) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Matrix.of.symm D)).const_add
        (Matrix.of.symm τ)
    have hcomp := hF.comp_hasDerivAt_of_eq (x := (0 : ℂ)) hLogBound_36 (by simp)
    have hvalImpl := ((ContinuousLinearMap.apply ℂ ℂ (Matrix.of.symm D)).hasSum
      hsum.hasSum).tsum_eq
    simp only [ContinuousLinearMap.apply_apply, _root_.smul_apply, smul_eq_mul]
      at hvalImpl
    rw [← hvalImpl] at hcomp
    convert hcomp using 1
    · funext t
      simp only [Function.comp_apply]
      congr 1
    · unfold evalDual
      refine tsum_congr fun n => ?_
      rw [mulEqEval_5, evalEqMatrix_10, mul_comm]
      simp
  refine ⟨fun τ hτ D => (hD τ hτ D).differentiableAt, fun τ hτ => ?_, fun τ hτ => ?_, hD⟩
  · have hτ' : Matrix.of (Matrix.of.symm τ) ∈ matrixInProof_141 g := by simpa using hτ
    have hsymm : Continuous
        (Matrix.of.symm : Matrix (Fin g) (Fin g) ℂ → (Fin g → Fin g → ℂ)) := continuous_id
    have := ((matrixGt_65 hS M P c _ hτ').2.continuousAt.comp_of_eq
      hsymm.continuousAt rfl).continuousWithinAt (s := matrixInProof_141 g)
    simpa [Function.comp_def] using this
  · exact (matrixGt_65 hS M P c τ hτ).2.differentiableAt.differentiableWithinAt

end Arithmetic.AbelianHeights
