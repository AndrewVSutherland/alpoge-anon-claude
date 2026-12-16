import P.ArithmeticHyperbolicity.LogGeneralType.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.LogGeneralType.BallLogIdentity
import P.ArithmeticHyperbolicity.LogGeneralType.SpaceLeBallLog

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic.Log.CircleAverageFunSumCircleAverageTheory_2

open Arithmetic.Hyperbolic Arithmetic.Hyperbolic.DerivSmulDerivPiTheory

variable {N n : ℕ}

private lemma mvPolynomialIdentity_5 {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) (a : ℂ)
    (y : Space N) : MvPolynomial.eval (a • y) p = a ^ d * MvPolynomial.eval y p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hsum : ∑ i ∈ m.support, m i = d := (hp.degree_eq_sum_deg_support hm).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
  ring

private lemma normIdentity_3 (a : ℂ) (y : Space N) : detIdentity (a • y) = ‖a‖ ^ 2 * detIdentity y := by
  simp only [detIdentity, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma normIdentity_17 {k : ℕ} (l : Fin k → ℂ) (B : Fin k → Space N) :
    cardEqT (fun i => l i • B i) = (∏ i, ‖l i‖ ^ 2) * cardEqT B := by
  have hM : (Matrix.of fun a b => star (l a • B a) ⬝ᵥ (l b • B b)) =
      Matrix.diagonal (fun a => star (l a)) * (Matrix.of fun a b => star (B a) ⬝ᵥ B b) * Matrix.diagonal l := by
    ext a b
    simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, star_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring
  unfold cardEqT
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  have h : (∏ a, star (l a)) * (Matrix.of fun a b => star (B a) ⬝ᵥ B b).det * ∏ a, l a =
      ((∏ i, ‖l i‖ ^ 2 : ℝ) : ℂ) * (Matrix.of fun a b => star (B a) ⬝ᵥ B b).det := by
    rw [mul_comm _ (∏ a, l a), ← mul_assoc, ← Finset.prod_mul_distrib]
    push_cast
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.star_def]
    exact Complex.mul_conj' _
  rw [h, Complex.re_ofReal_mul]

theorem arithmeticHyperbolic_11 {C : Pair N n} {T T' : ℝ} {X : ℂ → Space N} {c : ℂ → Fin n → Space C.R}
    {L : ℂ → Fin (n + 1) → Space C.P} (h : C.ClosedBallPtsCondition T X c L) (hT : T ≤ T') : C.ClosedBallPtsCondition T' X c L :=
  ⟨h.1, arithmeticHyperbolic_2 h.2.1 hT, arithmeticHyperbolic_2 h.2.2.1 hT, arithmeticHyperbolic_2 h.2.2.2 hT⟩

theorem analyticOnNhdClosedBallGt {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {T : ℝ} {b : ℂ → ι → E} (hb : AnalyticOnNhdClosedBallCondition T b) (i : ι) :
    AnalyticOnNhdClosedBallCondition T (fun z => b z i) := by
  have hbiImpl : AnalyticOnNhd ℂ (fun z => b z i) (closedBall 0 1) := fun z hz => analyticAt_pi_iff.1 (hb.1 z hz) i
  refine ⟨hbiImpl, fun z hz => (norm_le_pi_norm (b z) i).trans (hb.2.1 z hz), ?_⟩
  have hptImpl : ∀ w ∈ ball (0 : ℂ) 1, ‖deriv (fun z => b z i) w‖ ^ 2 ≤ ‖deriv b w‖ ^ 2 := fun w hw => by
    have hw' := ball_subset_closedBall hw
    have hderImpl : deriv (fun z => b z i) w = deriv b w i :=
      (congrFun (deriv_pi fun i => (analyticAt_pi_iff.1 (hb.1 w hw') i).differentiableAt) i).symm
    rw [hderImpl]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) 2
  have hi1 : IntegrableOn (fun w => ‖deriv (fun z => b z i) w‖ ^ 2) (ball (0 : ℂ) 1) :=
    ((hbiImpl.deriv.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  have hi2Impl : IntegrableOn (fun w => ‖deriv b w‖ ^ 2) (ball (0 : ℂ) 1) :=
    ((hb.1.deriv.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  exact (setIntegral_mono_on hi1 hi2Impl measurableSet_ball hptImpl).trans hb.2.2

theorem analyticOnNhdGt_9 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) {s : Set ℂ}
    {X : ℂ → Space N} {w : ℂ → Space R} (hX : AnalyticOnNhd ℂ X s) (hw : AnalyticOnNhd ℂ w s) :
    AnalyticOnNhd ℂ (fun z => sumEqRange σ (X z) (w z)) s := by
  intro z hz
  refine analyticAt_pi_iff.2 fun l => ?_
  simp only [sumEqRange]
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  have hp := AnalyticAt.aeval_mvPolynomial (𝕜 := ℂ) (A := ℂ) (B := ℂ) (f := X) (z := z)
    (fun j => analyticAt_pi_iff.1 (hX z hz) j) (σ i l)
  exact (analyticAt_pi_iff.1 (hw z hz) i).mul (by simpa only [MvPolynomial.aeval_eq_eval] using hp)

theorem derivIdentity_10 {w : ℂ → Space N} (hw : DifferentiableAt ℂ w 0) :
    deriv (fun z => z • w z) 0 = w 0 := by
  have h : HasDerivAt (fun z => z • w z) ((0 : ℂ) • deriv w 0 + (1 : ℂ) • w 0) 0 :=
    (hasDerivAt_id' 0).smul hw.hasDerivAt
  rw [h.deriv, zero_smul, one_smul, zero_add]

theorem degreesSpace {C : Pair N n} {x : Space N} {v : ℝ} (h : C.MatrixSubCondition x v) {a : ℂ} (ha : a ≠ 0) :
    C.MatrixSubCondition (a • x) v := by
  intro c
  obtain ⟨hf, hvImpl, heuImpl⟩ := C.degrees
  set d : Fin n → Space C.R := fun j => a ^ C.e • c j with hd
  have hlinImpl : ∀ {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : Space N) (w : Space R) (t : ℂ),
      sumEqRange σ y (t • w) = t • sumEqRange σ y w := by
    intro R P σ y w t
    funext l
    simp only [sumEqRange, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hfieldImpl : ∀ w : Space C.R, sumEqRange C.field (a • x) w = a ^ C.e • sumEqRange C.field x w := by
    intro w
    funext l
    simp only [sumEqRange, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mvPolynomialIdentity_5 (hf i l)]
    ring
  have hvalImpl : ∀ w : Space C.R, sumEqRange C.value (a • x) w = a ^ (C.e + C.k) • sumEqRange C.value x w := by
    intro w
    funext l
    simp only [sumEqRange, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mvPolynomialIdentity_5 (hvImpl i l)]
    ring
  have hV : C.finrankEqLogHeight (a • x) c =
      fun i => (Fin.cons (a ^ (C.k + 1)) (fun _ => a ^ C.k) : Fin (n + 1) → ℂ) i • C.finrankEqLogHeight x d i := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · funext l
      simp only [Pair.finrankEqLogHeight, Fin.cons_zero, Pi.smul_apply, smul_eq_mul]
      exact mvPolynomialIdentity_5 (heuImpl l) a x
    · simp only [Pair.finrankEqLogHeight, Fin.cons_succ, hvalImpl, hd, hlinImpl, smul_smul, pow_add]
      ring_nf
  have hF : (Fin.cons (a • x) (fun j => sumEqRange C.field (a • x) (c j)) : Fin (n + 1) → Space N) =
      fun i => (Fin.cons a (fun _ => 1) : Fin (n + 1) → ℂ) i •
        (Fin.cons x (fun j => sumEqRange C.field x (d j)) : Fin (n + 1) → Space N) i := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [hfieldImpl, hd, hlinImpl]
  rw [hV, normIdentity_17, hF, normIdentity_17, normIdentity_3]
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, norm_one, one_pow, Finset.prod_const_one,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_pow, mul_one]
  have h1 := h d
  have hP : 0 ≤ (‖a‖ ^ (C.k + 1)) ^ 2 * ((‖a‖ ^ C.k) ^ 2) ^ n := by positivity
  calc (‖a‖ ^ (C.k + 1)) ^ 2 * ((‖a‖ ^ C.k) ^ 2) ^ n * cardEqT (C.finrankEqLogHeight x d)
      ≤ (‖a‖ ^ (C.k + 1)) ^ 2 * ((‖a‖ ^ C.k) ^ 2) ^ n * (Real.exp v * detIdentity x ^ ((n + 1) * C.k) *
          cardEqT (Fin.cons x fun j => sumEqRange C.field x (d j) : Fin (n + 1) → Space N)) :=
        mul_le_mul_of_nonneg_left h1 hP
    _ = _ := by ring

private lemma continuousDetIdentity : Continuous (detIdentity : Space N → ℝ) := by
  unfold detIdentity
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2

private lemma arithmeticPos_2 {y : Space N} (hy : y ≠ 0) : 0 < detIdentity y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg ‖y j‖) (Finset.mem_univ i))

private lemma distBoundIdentity {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (c : ℂ) (V : Space k) :
    distBound_4 H (c • V) = ‖c‖ ^ 2 * distBound_4 H V := by
  unfold distBound_4
  rw [star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  have : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [show star c = (starRingEnd ℂ) c from rfl, RCLike.mul_conj]; push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

private lemma spaceGtDistBound {k : ℕ} :
    Continuous fun p : (Fin k → Fin k → ℂ) × Space k => distBound_4 (Matrix.of p.1) p.2 := by
  unfold distBound_4
  refine Complex.continuous_re.comp ?_
  refine Continuous.dotProduct (by fun_prop) ?_
  exact Continuous.matrix_mulVec (by exact continuous_fst) continuous_snd

private lemma subEqDistBound (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ : Space N → ℝ) (y V : Space N) :
    C.natDegreeIdentity δ φ y V - C.natDegreeIdentity 0 φ y V = δ * (distBound_4 (Matrix.of (C.algebraicIndependentIdentity y)) V + measurableEqCons y V) := by
  unfold ConeSpaceToConeEqnData.natDegreeIdentity
  ring

private lemma continuousOnGtDeriv (formHeightImpl : SpaceContinuousOnCondition) (C : ConeSpaceToConeEqnData N n) (δ : ℝ) {φ : Space N → ℝ}
    (hφ : ContDiffOnCondition φ) {X : ℂ → Space N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.pts) :
    ContinuousOn (fun z => C.natDegreeIdentity δ φ (X z) (deriv X z)) (closedBall 0 1) := by
  obtain ⟨H, hHc, polynomialEval_20⟩ := (formHeightImpl N n C δ φ hφ).1
  have hcomp : ContinuousOn (fun z => H (X z)) (closedBall 0 1) := hHc.comp hX.continuousOn hXC
  refine (spaceGtDistBound.comp_continuousOn (hcomp.prodMk hX.deriv.continuousOn)).congr fun z hz => ?_
  exact ((polynomialEval_20 (X z) (hXC z hz)).2 (deriv X z))

private lemma integrableOnGtLog_6 (formHeightImpl : SpaceContinuousOnCondition) (closedBallInProof_4 : ClosedBallContDiffAtCondition) (C : ConeSpaceToConeEqnData N n) (δ : ℝ)
    {φ : Space N → ℝ} (hφ : ContDiffOnCondition φ) {X : ℂ → Space N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.pts) :
    IntegrableOn (fun z => 2 / Real.pi * (-Real.log ‖z‖) * C.natDegreeIdentity δ φ (X z) (deriv X z)) (ball 0 1) := by
  have hc := continuousOnGtDeriv formHeightImpl C δ hφ hX hXC
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc
  refine (CircleAverageNonnegOfNonnegFderivTheory.integrableOnGtLog_3 closedBallInProof_4).mul_bdd
    ((hc.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) (c := M) ?_
  exact (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun z hz => hM z (ball_subset_closedBall hz))

theorem ballLogIdentity (formHeightImpl : SpaceContinuousOnCondition) (fderivInProof_19 : DepLamAllDepData) (hclosedInProof_3 : ConeIsCompactCondition) (sigmaInProof_5 : PairPtsCondition) (C : ConeSpaceToConeEqnData N n)
    {δ : ℝ} {φ : Space N → ℝ} (hφ : ContDiffOnCondition φ) {Y : ℂ → Space N} {e : ℂ → ℂ}
    (hY : AnalyticOnNhd ℂ Y (closedBall 0 1)) (he : AnalyticOnNhd ℂ e (closedBall 0 1))
    (he0 : ∀ z ∈ closedBall (0 : ℂ) 1, e z ≠ 0) (hClosedBallMembership_2 : ∀ z ∈ closedBall (0 : ℂ) 1, Y z ∈ C.pts)
    (hBallMembership_6 : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ C.valuationBound_6) :
    (∀ x, (∃ c : ℂ, Y 0 = c • x) → C.NatAbsMinCondition x (fun z => e z • Y z)) ∧
    C.ballLog δ φ (fun z => e z • Y z) = C.ballLog δ φ Y ∧
    measurableEqCons (e 0 • Y 0) (deriv (fun z => e z • Y z) 0) = measurableEqCons (Y 0) (deriv Y 0) := by
  have hZImpl : AnalyticOnNhd ℂ (fun z => e z • Y z) (closedBall 0 1) := he.smul hY
  have hZC : ∀ z ∈ closedBall (0 : ℂ) 1, e z • Y z ∈ C.pts := fun z hz =>
    (((hclosedInProof_3 N n C.toCone).2.2 (Y z) (hClosedBallMembership_2 z hz)).1 (e z) (he0 z hz)).1
  have hAlgebraicIndependentGt : ∀ z ∈ ball (0 : ℂ) 1, e z • Y z ∈ C.valuationBound_6 := fun z hz =>
    ((sigmaInProof_5 N n C.toPair (Y z) (hClosedBallMembership_2 z (ball_subset_closedBall hz))).2.2.1 (hBallMembership_6 z hz)).1 (e z)
      (he0 z (ball_subset_closedBall hz))
  have hd : ∀ z ∈ closedBall (0 : ℂ) 1,
      deriv (fun z => e z • Y z) z = e z • deriv Y z + deriv e z • Y z := fun z hz =>
    deriv_smul (he z hz).differentiableAt (hY z hz).differentiableAt
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  refine ⟨fun x ⟨c, hc⟩ => ⟨⟨fun z hz => (hZImpl z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt,
      hAlgebraicIndependentGt⟩, ⟨e 0 * c, by simp [hc, mul_smul]⟩, ?_⟩, ?_, ?_⟩
  · have hcont : ContinuousOn (fun z => detIdentity (deriv (fun z => e z • Y z) z) / detIdentity (e z • Y z)) (closedBall 0 1) :=
      (continuousDetIdentity.comp_continuousOn hZImpl.deriv.continuousOn).div
        (continuousDetIdentity.comp_continuousOn hZImpl.continuousOn) fun z hz => (arithmeticPos_2 (hZC z hz).1).ne'
    exact (hcont.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  · obtain ⟨b, hb⟩ := (formHeightImpl N n C δ φ hφ).2.1
    unfold ConeSpaceToConeEqnData.ballLog
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hz' := ball_subset_closedBall hz
    simp only
    rw [hd z hz', ((hb (Y z) (hClosedBallMembership_2 z hz')).2 (deriv Y z)).2.2 (e z) (deriv e z) (he0 z hz')]
  · rw [hd 0 h0]
    exact (((fderivInProof_19 N 0).2 (Y 0) (hClosedBallMembership_2 0 h0).1).2 (deriv Y 0)).2.2.2 (e 0) (deriv e 0) (he0 0 h0)

theorem circleAverageLeN (formHeightImpl : SpaceContinuousOnCondition) (C : ConeSpaceToConeEqnData N n) {δ : ℝ} {φ : Space N → ℝ}
    (hφ : ContDiffOnCondition φ) {X : ℂ → Space N} {b : ℂ → Fin n → Space N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (hb : AnalyticOnNhd ℂ b (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.pts)
    (hs : ∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.natDegreeIdentity δ φ (X z) (b z j) ≤ n) :
    ∑ j, Real.circleAverage (fun z => C.natDegreeIdentity δ φ (X z) (z • b z j)) 0 1 ≤ n := by
  obtain ⟨H, hHc, hH⟩ := (formHeightImpl N n C δ φ hφ).1
  have hSphereMembership_2 : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  have hcont : ∀ j, ContinuousOn (fun z => C.natDegreeIdentity δ φ (X z) (z • b z j)) (sphere (0 : ℂ) 1) := by
    intro j
    have hXc : ContinuousOn X (closedBall (0 : ℂ) 1) := fun z hz => (hX z hz).continuousAt.continuousWithinAt
    have hbc : ContinuousOn b (closedBall (0 : ℂ) 1) := fun z hz => (hb z hz).continuousAt.continuousWithinAt
    have hHLeAdd : ContinuousOn (fun z => H (X z)) (closedBall (0 : ℂ) 1) := hHc.comp hXc fun z hz => hXC z hz
    have hV : ContinuousOn (fun z : ℂ => z • b z j) (closedBall (0 : ℂ) 1) :=
      continuousOn_id.smul (continuous_apply j |>.comp_continuousOn hbc)
    have hQ := (spaceGtDistBound (k := N)).comp_continuousOn (hHLeAdd.prodMk hV)
    refine (hQ.mono hSphereMembership_2).congr fun z hz => ?_
    rw [(hH (X z) (hXC z (hSphereMembership_2 hz))).2]
    rfl
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      CircleIntegrable (fun z => C.natDegreeIdentity δ φ (X z) (z • b z j)) 0 1 :=
    fun j _ => (hcont j).circleIntegrable zero_le_one
  rw [← Real.circleAverage_fun_sum hint]
  refine Real.circleAverage_mono_on_of_le_circle ?_ fun z hz => ?_
  · exact (continuousOn_finsetSum _ fun j _ => hcont j).circleIntegrable zero_le_one
  · rw [abs_one] at hz
    have hz1Impl : ‖z‖ = 1 := by simpa using hz
    have hValueEqZero_22 := hXC z (hSphereMembership_2 hz)
    calc ∑ j, C.natDegreeIdentity δ φ (X z) (z • b z j) = ∑ j, C.natDegreeIdentity δ φ (X z) (b z j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [(hH (X z) hValueEqZero_22).2, (hH (X z) hValueEqZero_22).2, distBoundIdentity, hz1Impl, one_pow, one_mul]
      _ ≤ n := hs z hz

theorem ballLogBound (formHeightImpl : SpaceContinuousOnCondition) (fderivInProof_19 : DepLamAllDepData) (closedBallInProof_4 : ClosedBallContDiffAtCondition) (C : ConeSpaceToConeEqnData N n)
    {δ : ℝ} (hδ : 0 ≤ δ) {φ : Space N → ℝ} (hφ : ContDiffOnCondition φ) {X : ℂ → Space N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.pts) :
    C.ballLog 0 φ X ≤ C.ballLog δ φ X := by
  unfold ConeSpaceToConeEqnData.ballLog
  refine setIntegral_mono_on (integrableOnGtLog_6 formHeightImpl closedBallInProof_4 C 0 hφ hX hXC)
    (integrableOnGtLog_6 formHeightImpl closedBallInProof_4 C δ hφ hX hXC) measurableSet_ball fun z hz => ?_
  have differentiableOnEqExp : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) (le_of_lt (by simpa using hz))
  have hw : 0 ≤ 2 / Real.pi * (-Real.log ‖z‖) := mul_nonneg (by positivity) (by linarith)
  have hy := hXC z (ball_subset_closedBall hz)
  have hq : 0 ≤ distBound_4 (Matrix.of (C.algebraicIndependentIdentity (X z))) (deriv X z) :=
    (Complex.nonneg_iff.1 ((C.fieldIdentityInl.2.1 (X z) hy).1.dotProduct_mulVec_nonneg (deriv X z))).1
  have hf : 0 ≤ measurableEqCons (X z) (deriv X z) := (((fderivInProof_19 N 0).2 (X z) hy.1).2 (deriv X z)).2.1
  have hd := subEqDistBound C δ φ (X z) (deriv X z)
  have h2 : C.natDegreeIdentity 0 φ (X z) (deriv X z) ≤ C.natDegreeIdentity δ φ (X z) (deriv X z) := by
    nlinarith [mul_nonneg hδ (add_nonneg hq hf)]
  exact mul_le_mul_of_nonneg_left h2 hw

theorem spaceLeBallLog (formHeightImpl : SpaceContinuousOnCondition) (C : ConeSpaceToConeEqnData N n) {φ : Space N → ℝ} (hφ : ContDiffOnCondition φ)
    {X : ℂ → Space N} {c : ℂ → Fin n → Space C.R} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hc : AnalyticOnNhd ℂ c (closedBall 0 1)) (hB : ∀ z ∈ closedBall (0 : ℂ) 1, C.BijectiveOfRealCondition (X z) (c z))
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, detIdentity (X z) = 1 ∧ Real.exp (-φ (X z)) ≤ cardEqT (C.finrankEqLogHeight (X z) (c z))) :
    -Real.log (cardEqT (C.finrankEqLogHeight (X 0) (c 0))) + (n + 1) * (C.k + 1) * Real.log (detIdentity (X 0)) ≤
      φ (X 0) + C.ballLog 0 φ X := by
  have hchar := (formHeightImpl N n C 0 φ hφ).2.2.2 X c hX hc hB
  have hP : ∀ z ∈ sphere (0 : ℂ) |1|, 0 ≤ C.logDetIdentity 0 φ (X z) (c z) := by
    intro z hz
    rw [abs_one] at hz
    obtain ⟨h1, h2⟩ := hS z hz
    have hg : 0 < cardEqT (C.finrankEqLogHeight (X z) (c z)) := lt_of_lt_of_le (Real.exp_pos _) h2
    have : -φ (X z) ≤ Real.log (cardEqT (C.finrankEqLogHeight (X z) (c z))) := (Real.le_log_iff_exp_le hg).2 h2
    simp only [Pair.logDetIdentity, h1, Real.log_one]
    linarith
  have hav := Real.circleAverage_nonneg_of_nonneg hP
  rw [hchar]
  simp only [Pair.logDetIdentity, add_zero, one_mul, sub_zero] at hav ⊢
  linarith

end Arithmetic.Hyperbolic.Log.CircleAverageFunSumCircleAverageTheory_2
