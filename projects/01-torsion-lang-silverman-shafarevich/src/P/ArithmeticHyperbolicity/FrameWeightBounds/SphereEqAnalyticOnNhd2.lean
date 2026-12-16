import P.ArithmeticHyperbolicity.LogGeneralType.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.FrameWeightBounds.Finrank
import P.ArithmeticHyperbolicity.FrameWeightBounds.Frame
import P.ArithmeticHyperbolicity.FrameWeightBounds.BallBound
import P.ArithmeticHyperbolicity.FrameWeightBounds.ClosedBallLeBall
import P.ArithmeticHyperbolicity.FrameWeightBounds.PowLeDetIdentity

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic.Log.ContDiffAtFstDerivPiTheory

open Arithmetic.Hyperbolic.ConjTransposeContDiffTheory Arithmetic.Hyperbolic.Log.ConjTransposeValueTheory

variable {N n R P : ℕ}

private theorem mvPolynomialEqCoeff_10 {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous (d + 1)) :
    MvPolynomial.eval 0 p = 0 := by
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  exact hp.coeff_eq_zero (by simp)

private theorem contDiffGtEval {ι : Type} [Fintype ι] (p : MvPolynomial ι ℂ) :
    ContDiff ℝ ∞ fun w : ι → ℂ => MvPolynomial.eval w p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℝ ℂ i)

private theorem contDiffGt : ContDiff ℝ ∞ (detIdentity : Space N → ℝ) := by
  have : (detIdentity : Space N → ℝ) = fun v => ∑ i, ‖v i‖ ^ 2 := rfl
  rw [this]
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem xEqZero_15 {y : Space N} (h : detIdentity y = 0) : y = 0 := by
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖y i‖).1 h
  funext i
  simpa using this i (Finset.mem_univ i)

private theorem contDiffAtGtStar {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ} {x : E}
    {k : WithTop ℕ∞} (hf : ContDiffAt ℝ k f x) : ContDiffAt ℝ k (fun x => star (f x)) x :=
  Complex.conjCLE.contDiff.contDiffAt.comp x hf

private theorem withTopBound_3 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top

private theorem contDiffAtGt_9 (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : Space N} (hy : y ≠ 0)
    (i k : Fin R) : ContDiffAt ℝ ∞ (fun y : Space N => matrixInProof_115 c y i k) y := by
  have hn : detIdentity y ≠ 0 := fun h => hy (xEqZero_15 h)
  have hinImpl : ContDiffAt ℝ ∞ (fun y : Space N => fun q : Fin N × Fin N => y q.1 * star (y q.2) / (detIdentity y : ℂ)) y := by
    rw [contDiffAt_pi]
    intro q
    have h1 : ContDiffAt ℝ ∞ (fun y : Space N => y q.1 * star (y q.2)) y :=
      (contDiff_apply ℝ ℂ q.1).contDiffAt.mul (contDiffAtGtStar (contDiff_apply ℝ ℂ q.2).contDiffAt)
    have h2 : ContDiffAt ℝ ∞ (fun y : Space N => (((detIdentity y)⁻¹ : ℝ) : ℂ)) y :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp y (contDiffGt.contDiffAt.inv hn)
    have h3 : (fun y : Space N => y q.1 * star (y q.2) / (detIdentity y : ℂ)) =
        fun y : Space N => y q.1 * star (y q.2) * (((detIdentity y)⁻¹ : ℝ) : ℂ) := by
      funext y
      simp [div_eq_mul_inv]
    rw [h3]
    exact h1.mul h2
  exact (contDiffGtEval (c i k)).contDiffAt.comp y hinImpl

private def matrixInProof_548 (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : Space N) (ℓ : Fin (n + 1) → Space P) :
    Matrix (Fin R) (Fin n) ℂ :=
  Matrix.of fun i a => ℓ a.succ ⬝ᵥ fun l => MvPolynomial.eval y (σ i l)

private def detIdentityMatrix (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (β : ℕ) (p : Space N × (Fin (n + 1) → Space P)) : ℝ :=
  detIdentity p.1 ^ β * ((matrixInProof_548 σ p.1 p.2).conjTranspose * matrixInProof_115 c p.1 * matrixInProof_548 σ p.1 p.2).trace.re

private theorem contDiffAtInProof_8 (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (β : ℕ) {p : Space N × (Fin (n + 1) → Space P)}
    (hp : p.1 ≠ 0) : ContDiffAt ℝ 2 (detIdentityMatrix σ c β) p := by
  have hS : ∀ i a, ContDiffAt ℝ 2 (fun p : Space N × (Fin (n + 1) → Space P) => matrixInProof_548 σ p.1 p.2 i a) p := by
    intro i a
    simp only [matrixInProof_548, Matrix.of_apply, dotProduct]
    exact ContDiffAt.sum fun l _ =>
      (((contDiff_apply ℝ ℂ l).comp ((contDiff_apply ℝ (Space P) a.succ).comp contDiff_snd)).mul
        ((contDiffGtEval (σ i l)).comp contDiff_fst)).contDiffAt.of_le withTopBound_3
  have hC : ∀ i k, ContDiffAt ℝ 2 (fun p : Space N × (Fin (n + 1) → Space P) => matrixInProof_115 c p.1 i k) p :=
    fun i k => ((contDiffAtGt_9 c hp i k).comp p contDiffAt_fst).of_le withTopBound_3
  have htrImpl : ContDiffAt ℝ 2 (fun p : Space N × (Fin (n + 1) → Space P) =>
      ((matrixInProof_548 σ p.1 p.2).conjTranspose * matrixInProof_115 c p.1 * matrixInProof_548 σ p.1 p.2).trace) p := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact ContDiffAt.sum fun a _ => ContDiffAt.sum fun k _ =>
      (ContDiffAt.sum fun i _ => (contDiffAtGtStar (hS i a)).mul (hC i k)).mul (hS k a)
  exact ((contDiffGt.comp contDiff_fst).contDiffAt.of_le withTopBound_3).pow β |>.mul
    (Complex.reCLM.contDiff.contDiffAt.comp p htrImpl)

private theorem integrableOnGtDeriv_3 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1) :=
  (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1)
    fun z hz => ((hf z hz).deriv.continuousAt.norm.pow 2).continuousWithinAt).mono_set ball_subset_closedBall

private theorem sumBound_95 (y : Fin n → Fin n → ℝ) :
    (∑ a, ∑ j, y a j) ^ 2 ≤ (n * n : ℝ) * ∑ a, ∑ j, y a j ^ 2 := by
  calc (∑ a, ∑ j, y a j) ^ 2 ≤ n * ∑ a, (∑ j, y a j) ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => ∑ j, y a j)
    _ ≤ n * ∑ a, (n * ∑ j, y a j ^ 2) := by
        gcongr with a
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => y a j)
    _ = (n * n : ℝ) * ∑ a, ∑ j, y a j ^ 2 := by rw [← Finset.mul_sum]; ring

theorem sphereEqAnalyticOnNhd_2 (hL : SpaceContDiffAtCondition) (hG : ClosedBallContDiffAtCondition) (C : Pair N n)
    (h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ) (β : ℕ) (T : ℝ) :
    ∃ T', ∀ (X : ℂ → Space N) (c : ℂ → Fin n → Space C.R) (L : ℂ → Fin (n + 1) → Space C.P)
      (U : ℂ → Fin n → Fin n → ℂ), C.ClosedBallPtsCondition T X c L → (∀ z ∈ sphere (0 : ℂ) 1, detIdentity (X z) = 1) →
      AnalyticOnNhd ℂ U (closedBall 0 1) →
      (∀ z ∈ sphere (0 : ℂ) 1,
        (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (valueConjTranspose C.value h L X z)) →
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ w,
        detIdentity (X z) ^ β * distBound_4 (Matrix.of (valueConjTranspose C.value h L X z)) w ≤ detIdentity ((Matrix.of (U z)).mulVec w)) →
      AnalyticOnNhdClosedBallCondition T' (finrankInProof_2 U c) := by
  classical
  set K : Set (Space N × (Fin (n + 1) → Space C.P)) :=
    {p | ‖p.1‖ ≤ T ∧ ‖p.2‖ ≤ T ∧ ∑ a, p.2 0 a * MvPolynomial.eval p.1 (C.euler a) = 1}
  have hK0 : ∀ p ∈ K, p.1 ≠ 0 := by
    rintro p ⟨-, -, hp⟩ h0
    rw [h0] at hp
    simp only [mvPolynomialEqCoeff_10 (C.degrees.2.2 _), mul_zero, Finset.sum_const_zero] at hp
    exact zero_ne_one hp
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have h1 : Continuous fun p : Space N × (Fin (n + 1) → Space C.P) => ‖p.1‖ := continuous_norm.comp continuous_fst
      have h2 : Continuous fun p : Space N × (Fin (n + 1) → Space C.P) => ‖p.2‖ := continuous_norm.comp continuous_snd
      have h3 : Continuous fun p : Space N × (Fin (n + 1) → Space C.P) =>
          ∑ a, p.2 0 a * MvPolynomial.eval p.1 (C.euler a) :=
        continuous_finsetSum _ fun a _ => by
          have he := (contDiffGtEval (C.euler a)).continuous
          fun_prop
      exact (isClosed_le h1 continuous_const).inter ((isClosed_le h2 continuous_const).inter
        (isClosed_eq h3 continuous_const))
    · refine isBounded_iff_forall_norm_le.2 ⟨T, fun p hp => ?_⟩
      rw [Prod.norm_def]
      exact max_le hp.1 hp.2.1
  have hsmImpl : ∀ p ∈ K, ContDiffAt ℝ 2 (detIdentityMatrix C.value h β) p := fun p hp =>
    contDiffAtInProof_8 C.value h β (hK0 p hp)
  obtain ⟨M₀, hOneBound_23⟩ := hKc.exists_bound_of_continuousOn (f := detIdentityMatrix C.value h β)
    fun p hp => (hsmImpl p hp).continuousAt.continuousWithinAt
  obtain ⟨c₀, hc₀, hMulNeZeroDistinct_2⟩ := FderivApplyOneEqDerivIntegralUndefTheory.closedBallLeBall hL hKc hsmImpl
  set M := Real.sqrt (max M₀ 0)
  refine ⟨max (n * M * T) (2 * T ^ 2 * (n * n) * (c₀ * (2 * T)) + 2 * n ^ 2 * M ^ 2 * T), ?_⟩
  intro X c L U hX hX1 hU hSphereMembership_3 hle
  have hT : 0 ≤ T := (norm_nonneg _).trans (hX.2.1.2.1 0 (by simp))
  have uniformPoints_20 : ∀ z ∈ closedBall (0 : ℂ) 1, (X z, L z) ∈ K := by
    intro z hz
    refine ⟨hX.2.1.2.1 z hz, hX.2.2.2.2.1 z hz, ?_⟩
    have hd := (hX.1 z hz).2 0 0
    simpa [Pair.finrankEqLogHeight, dotProduct] using hd
  have hAnalyticAtIdentity_12 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j a, AnalyticAt ℂ (fun t => U t j a) z := fun z hz j a =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (hU z hz) j) a
  have hOneLePow : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ a, AnalyticAt ℂ (fun t => c t a) z := fun z hz a =>
    analyticAt_pi_iff.1 (hX.2.2.1.1 z hz) a
  have hMatrixEqSum : ∀ z, ((Matrix.of (U z)).conjTranspose * Matrix.of (U z)).trace.re = ∑ a, ∑ j, ‖U z j a‖ ^ 2 := by
    intro z
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
    norm_cast
  have htwImpl : ∀ z, detIdentityMatrix C.value h β (X z, L z) =
      detIdentity (X z) ^ β * (Matrix.of (valueConjTranspose C.value h L X z)).trace.re := fun z => rfl
  have encardEuclideanGeometry : ∀ z ∈ sphere (0 : ℂ) 1, ∑ a, ∑ j, ‖U z j a‖ ^ 2 = detIdentityMatrix C.value h β (X z, L z) := by
    intro z hz
    rw [htwImpl, hX1 z hz, one_pow, one_mul, ← hSphereMembership_3 z hz, hMatrixEqSum]
  have hUbImpl : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j a, ‖U z j a‖ ≤ M := by
    intro z hz j a
    have hd : DiffContOnCl ℂ (fun t => U t j a) (ball 0 1) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact fun t ht => (hAnalyticAtIdentity_12 t ht j a).differentiableAt.differentiableWithinAt
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (fun t ht => ?_)
      (by rwa [closure_ball (0 : ℂ) one_ne_zero])
    rw [frontier_ball (0 : ℂ) one_ne_zero] at ht
    have h1 : ‖U t j a‖ ^ 2 ≤ ∑ a, ∑ j, ‖U t j a‖ ^ 2 :=
      calc ‖U t j a‖ ^ 2 ≤ ∑ j, ‖U t j a‖ ^ 2 :=
            Finset.single_le_sum (f := fun j => ‖U t j a‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ j)
        _ ≤ _ := Finset.single_le_sum (f := fun a => ∑ j, ‖U t j a‖ ^ 2) (fun a _ => by positivity)
            (Finset.mem_univ a)
    have h2 : ∑ a, ∑ j, ‖U t j a‖ ^ 2 ≤ max M₀ 0 := by
      have := hOneBound_23 _ (uniformPoints_20 t (sphere_subset_closedBall ht))
      rw [Real.norm_eq_abs] at this
      rw [encardEuclideanGeometry t ht]
      exact (le_abs_self _).trans (this.trans (le_max_left _ _))
    exact (le_abs_self _).trans (Real.abs_le_sqrt (h1.trans h2))
  have hM0Impl : 0 ≤ M := Real.sqrt_nonneg _
  have hb : AnalyticOnNhd ℂ (finrankInProof_2 U c) (closedBall 0 1) := by
    intro z hz
    refine analyticAt_pi_iff.2 fun j => ?_
    show AnalyticAt ℂ (fun t => ∑ a, U t j a • c t a) z
    exact Finset.analyticAt_fun_sum _ fun a _ => (hAnalyticAtIdentity_12 z hz j a).smul (hOneLePow z hz a)
  have hbnImpl : ∀ z ∈ closedBall (0 : ℂ) 1, ‖finrankInProof_2 U c z‖ ≤ n * M * T := by
    intro z hz
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    calc ‖finrankInProof_2 U c z j‖ ≤ ∑ a, ‖U z j a • c z a‖ := norm_sum_le _ _
      _ ≤ ∑ _a : Fin n, M * T := Finset.sum_le_sum fun a _ => by
          rw [norm_smul]
          exact mul_le_mul (hUbImpl z hz j a) ((norm_le_pi_norm (c z) a).trans (hX.2.2.1.2.1 z hz)) (norm_nonneg _) hM0Impl
      _ = n * M * T := by simp [Finset.sum_const, mul_assoc]
  set e : Fin (n * n) ≃ Fin n × Fin n := finProdFinEquiv.symm
  set F : ℂ → Space (n * n) := fun t m => U t (e m).1 (e m).2 with hArgIdentity
  have hF : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ F z := fun z hz =>
    analyticAt_pi_iff.2 fun m => hAnalyticAtIdentity_12 z hz _ _
  have hflatImpl : ∀ f : Fin n → Fin n → ℝ, ∑ m, f (e m).1 (e m).2 = ∑ a, ∑ j, f j a := by
    intro f
    rw [e.sum_comp (fun p => f p.1 p.2), Fintype.sum_prod_type, Finset.sum_comm]
  have hDetIdentityEqHflat : ∀ t, detIdentity (F t) = ∑ a, ∑ j, ‖U t j a‖ ^ 2 := fun t => hflatImpl fun j a => ‖U t j a‖ ^ 2
  have hHcoordEachIdentity : ∀ z ∈ closedBall (0 : ℂ) 1,
      detIdentity (deriv F z) = ∑ a, ∑ j, ‖deriv (fun t => U t j a) z‖ ^ 2 := by
    intro z hz
    rw [deriv_pi fun m => (hAnalyticAtIdentity_12 z hz _ _).differentiableAt]
    exact hflatImpl fun j a => ‖deriv (fun t => U t j a) z‖ ^ 2
  set g : ℂ → Space N × (Fin (n + 1) → Space C.P) := fun t => (X t, L t) with hgdef
  have hg : AnalyticOnNhd ℂ g (closedBall 0 1) := fun z hz => (hX.2.1.1 z hz).prod (hX.2.2.2.1 z hz)
  have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => detIdentity (F t)) z := fun z hz =>
    (contDiffGt.contDiffAt.of_le withTopBound_3).comp z ((hF z hz).contDiffAt.restrict_scalars ℝ)
  have hw : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => detIdentityMatrix C.value h β (g t)) z := fun z hz =>
    (hsmImpl _ (uniformPoints_20 z hz)).comp z ((hg z hz).contDiffAt.restrict_scalars ℝ)
  have logbInProof_3 : ∀ z a, distBound_4 (Matrix.of (valueConjTranspose C.value h L X z)) (Pi.single a 1) =
      (Matrix.of (valueConjTranspose C.value h L X z) a a).re := by
    intro z a
    simp [distBound_4, Matrix.mulVec, dotProduct, Pi.single_apply]
  have algebraMapInProof_147 : ∀ z a, detIdentity ((Matrix.of (U z)).mulVec (Pi.single a 1)) = ∑ j, ‖U z j a‖ ^ 2 := by
    intro z a
    simp [detIdentity, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hwu : ∀ z ∈ ball (0 : ℂ) 1, detIdentityMatrix C.value h β (g z) ≤ detIdentity (F z) := by
    intro z hz
    rw [hgdef, htwImpl, hDetIdentityEqHflat, Matrix.trace, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Matrix.diag_apply, ← logbInProof_3, ← algebraMapInProof_147]
    exact hle z (ball_subset_closedBall hz) _
  have hI := IsLocalMinOnHasFDerivWithinAtTheory.ballBound hG hu hw hwu fun z hz => by rw [hDetIdentityEqHflat]; exact encardEuclideanGeometry z hz
  have hIEqIdeal := hMulNeZeroDistinct_2 g hg uniformPoints_20
  have hgd : ∫ z in ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 ≤ 2 * T := by
    have singleInProof_50 := integrableOnGtDeriv_3 hX.2.1.1
    have isIntegralInProof_182 := integrableOnGtDeriv_3 hX.2.2.2.1
    have hp : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 ≤ ‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2 := by
      intro z hz
      have hz' := ball_subset_closedBall hz
      have hd : deriv g z = (deriv X z, deriv L z) :=
        ((hX.2.1.1 z hz').differentiableAt.hasDerivAt.prodMk (hX.2.2.2.1 z hz').differentiableAt.hasDerivAt).deriv
      rw [hd, Prod.norm_def]
      rcases le_total ‖deriv X z‖ ‖deriv L z‖ with h | h
      · rw [max_eq_right h]; nlinarith [sq_nonneg ‖deriv X z‖]
      · rw [max_eq_left h]; nlinarith [sq_nonneg ‖deriv L z‖]
    have derivInProof_3 : IntegrableOn (fun z => ‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2) (ball 0 1) := singleInProof_50.add isIntegralInProof_182
    calc ∫ z in ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 ≤ ∫ z in ball (0 : ℂ) 1, (‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2) :=
          setIntegral_mono_on (integrableOnGtDeriv_3 hg) derivInProof_3 measurableSet_ball hp
      _ = (∫ z in ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2) + ∫ z in ball (0 : ℂ) 1, ‖deriv L z‖ ^ 2 :=
          integral_add singleInProof_50 isIntegralInProof_182
      _ ≤ T + T := add_le_add hX.2.1.2.2 hX.2.2.2.2.2
      _ = 2 * T := by ring
  have hMap_2 : ∫ z in ball (0 : ℂ) 1, detIdentity (deriv F z) ≤ c₀ * (2 * T) := by
    rw [setIntegral_congr_fun measurableSet_ball fun z hz =>
      (FderivApplyOneEqDerivIntegralUndefTheory.fderivEqDetIdentity hL (hF z (ball_subset_closedBall hz))).symm]
    exact hI.trans (hIEqIdeal.trans (mul_le_mul_of_nonneg_left hgd hc₀))
  have hptImpl : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv (finrankInProof_2 U c) z‖ ^ 2 ≤
      2 * T ^ 2 * (n * n) * detIdentity (deriv F z) + 2 * n ^ 2 * M ^ 2 * ‖deriv c z‖ ^ 2 := by
    intro z hz
    have hz' := ball_subset_closedBall hz
    have hBd : HasDerivAt c (deriv c z) z := (hX.2.2.1.1 z hz').differentiableAt.hasDerivAt
    have hd : HasDerivAt (finrankInProof_2 U c)
        (fun j => ∑ a, (U z j a • deriv c z a + deriv (fun t => U t j a) z • c z a)) z := by
      refine hasDerivAt_pi.2 fun j => ?_
      exact HasDerivAt.fun_sum fun a _ =>
        ((hAnalyticAtIdentity_12 z hz' j a).differentiableAt.hasDerivAt).smul (hasDerivAt_pi.1 hBd a)
    rw [hd.deriv]
    set D := ∑ a, ∑ j, ‖deriv (fun t => U t j a) z‖
    have hD0 : 0 ≤ D := by positivity
    have hj : ∀ j, ‖∑ a, (U z j a • deriv c z a + deriv (fun t => U t j a) z • c z a)‖ ≤
        n * M * ‖deriv c z‖ + T * D := by
      intro j
      calc _ ≤ ∑ a, ‖U z j a • deriv c z a + deriv (fun t => U t j a) z • c z a‖ := norm_sum_le _ _
        _ ≤ ∑ a, (M * ‖deriv c z‖ + T * ‖deriv (fun t => U t j a) z‖) := Finset.sum_le_sum fun a _ => by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_smul]
              exact mul_le_mul (hUbImpl z hz' j a) (norm_le_pi_norm _ a) (norm_nonneg _) hM0Impl
            · rw [norm_smul, mul_comm]
              exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm (c z) a).trans (hX.2.2.1.2.1 z hz'))
                (norm_nonneg _)
        _ = n * M * ‖deriv c z‖ + T * ∑ a, ‖deriv (fun t => U t j a) z‖ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum]
            ring
        _ ≤ n * M * ‖deriv c z‖ + T * D := by
            have hs : ∑ a, ‖deriv (fun t => U t j a) z‖ ≤ D := Finset.sum_le_sum fun a _ =>
              Finset.single_le_sum (f := fun j => ‖deriv (fun t => U t j a) z‖) (fun _ _ => norm_nonneg _)
                (Finset.mem_univ j)
            nlinarith [mul_le_mul_of_nonneg_left hs hT]
    have hnorm : ‖(fun j => ∑ a, (U z j a • deriv c z a + deriv (fun t => U t j a) z • c z a) :
        Fin n → Space C.R)‖ ≤ n * M * ‖deriv c z‖ + T * D :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 hj
    have hMatrixIdentity_48 : D ^ 2 ≤ (n * n : ℝ) * detIdentity (deriv F z) := by
      rw [hHcoordEachIdentity z hz']
      exact sumBound_95 fun a j => ‖deriv (fun t => U t j a) z‖
    have h2 := mul_le_mul_of_nonneg_left hMatrixIdentity_48 (by positivity : (0 : ℝ) ≤ 2 * T ^ 2)
    calc _ ≤ (n * M * ‖deriv c z‖ + T * D) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ 2 * (T ^ 2 * D ^ 2) + 2 * (n ^ 2 * M ^ 2 * ‖deriv c z‖ ^ 2) := by
          nlinarith [sq_nonneg (n * M * ‖deriv c z‖ - T * D)]
      _ ≤ _ := by nlinarith
  have hA := (IntegrableOnCompactContinuousTheory.integrableOnGtDetIdentity (fun z hz => hF z hz)).const_mul (2 * T ^ 2 * (n * n : ℝ))
  have hB := (integrableOnGtDeriv_3 hX.2.2.1.1).const_mul (2 * (n : ℝ) ^ 2 * M ^ 2)
  have hI2 : ∫ z in ball (0 : ℂ) 1, (2 * T ^ 2 * (n * n : ℝ) * detIdentity (deriv F z) +
      2 * (n : ℝ) ^ 2 * M ^ 2 * ‖deriv c z‖ ^ 2) = 2 * T ^ 2 * (n * n : ℝ) * (∫ z in ball (0 : ℂ) 1, detIdentity (deriv F z)) +
      2 * (n : ℝ) ^ 2 * M ^ 2 * ∫ z in ball (0 : ℂ) 1, ‖deriv c z‖ ^ 2 := by
    rw [integral_add hA hB]
    rw [integral_const_mul, integral_const_mul]
  refine ⟨hb, fun z hz => (hbnImpl z hz).trans (le_max_left _ _), le_trans ?_ (le_max_right _ _)⟩
  have hAB : IntegrableOn (fun z => 2 * T ^ 2 * (n * n : ℝ) * detIdentity (deriv F z) +
      2 * (n : ℝ) ^ 2 * M ^ 2 * ‖deriv c z‖ ^ 2) (ball 0 1) := hA.add hB
  refine (setIntegral_mono_on (integrableOnGtDeriv_3 hb) hAB measurableSet_ball hptImpl).trans ?_
  rw [hI2]
  have h1 : 0 ≤ 2 * T ^ 2 * (n * n : ℝ) := by positivity
  have h2 : 0 ≤ 2 * (n : ℝ) ^ 2 * M ^ 2 := by positivity
  exact add_le_add (mul_le_mul_of_nonneg_left hMap_2 h1) (mul_le_mul_of_nonneg_left hX.2.2.1.2.2 h2)

end Arithmetic.Hyperbolic.Log.ContDiffAtFstDerivPiTheory
