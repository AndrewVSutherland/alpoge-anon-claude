import P.ArithmeticHyperbolicity.LogGeneralType.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.LogGeneralType.LogLeCircleAverage

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic.Log

open Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_6.MeromorphicTrailingCoeffAtOfNeZeroTheory

private theorem valueNonneg_9 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ detIdentity v :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem continuousDetIdentity {ι : Type} [Fintype ι] : Continuous fun v : ι → ℂ => detIdentity v := by
  unfold detIdentity; fun_prop

private theorem spaceGt {N k : ℕ} : Continuous fun B : Fin k → Space N => cardEqT B := by
  unfold cardEqT
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_matrix fun a b => ?_
  simp only [Matrix.of_apply, dotProduct]
  fun_prop

private theorem contDiffGt {ι : Type} [Fintype ι] : ContDiff ℝ ∞ (fun y : ι → ℂ => detIdentity y) := by
  unfold detIdentity
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem arithmeticPos_2 {ι : Type} [Fintype ι] {y : ι → ℂ} (hy : y ≠ 0) : 0 < detIdentity y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  have hi' : y i ≠ 0 := by simpa using hi
  unfold detIdentity
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi') 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private theorem analyticAtGt_12 {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → ι → E} {z : ℂ} (hf : AnalyticAt ℂ f z) (i : ι) : AnalyticAt ℂ (fun w => f w i) z :=
  analyticAt_pi_iff.1 hf i

private theorem analyticAtGtMvPolynomial {N : ℕ} {X : ℂ → Space N} {z : ℂ} (hX : AnalyticAt ℂ X z)
    (Q : MvPolynomial (Fin N) ℂ) : AnalyticAt ℂ (fun w => MvPolynomial.eval (X w) Q) z := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p i hp => simpa using hp.fun_mul (analyticAtGt_12 hX i)

private theorem analyticAtGt_7 {N k : ℕ} {B : ℂ → Fin k → Space N} {z : ℂ} (hB : AnalyticAt ℂ B z)
    (α : Fin k → Fin N) : AnalyticAt ℂ (fun w => adjugateEqPerm (B w) α) z := by
  have h : (fun w => adjugateEqPerm (B w) α) =
      fun w => ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℂ) * ∏ i, B w (σ i) (α i) := by
    funext w
    simp [adjugateEqPerm, Matrix.det_apply']
  rw [h]
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ => ?_)
  exact analyticAtGt_12 (analyticAtGt_12 hB (σ i)) (α i)

private theorem analyticAtGt_5 {N n : ℕ} (C : Pair N n) {X : ℂ → Space N} {c : ℂ → Fin n → Space C.R}
    {z : ℂ} (hX : AnalyticAt ℂ X z) (hc : AnalyticAt ℂ c z) : AnalyticAt ℂ (fun w => C.finrankEqLogHeight (X w) (c w)) z := by
  refine AnalyticAt.pi fun b => ?_
  cases b using Fin.cases with
  | zero =>
    simp only [Pair.finrankEqLogHeight, Fin.cons_zero]
    exact AnalyticAt.pi fun a => analyticAtGtMvPolynomial hX _
  | succ j =>
    simp only [Pair.finrankEqLogHeight, Fin.cons_succ]
    exact AnalyticAt.pi fun l => Finset.analyticAt_fun_sum _ fun i _ =>
      (analyticAtGt_12 (analyticAtGt_12 hc j) i).mul (analyticAtGtMvPolynomial hX _)

private theorem logLeCircleAverage_2 (hL : SpaceContDiffAtCondition) (hD : ClosedBallContDiffAtCondition) (hG : DepLamAllDepData) {N : ℕ}
    {w : ℂ → Space N} (hw : AnalyticOnNhd ℂ w (closedBall 0 1)) (hNeInProof : ∀ z ∈ closedBall (0 : ℂ) 1, w z ≠ 0) :
    Real.log (detIdentity (w 0)) ≤ Real.circleAverage (fun z => Real.log (detIdentity (w z))) 0 1 := by
  have hf : ∀ y : Space N, y ≠ 0 → ContDiffAt ℝ 2 (fun y : Space N => Real.log (detIdentity y)) y := fun y hy =>
    (contDiffGt.contDiffAt.of_le (by norm_cast)).log (arithmeticPos_2 hy).ne'
  have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun z => Real.log (detIdentity (w z))) z := fun z hz =>
    (hf (w z) (hNeInProof z hz)).comp z ((hw z hz).contDiffAt.restrict_scalars ℝ)
  have hContDiffAt := hD.1 _ hu
  have hint : 0 ≤ ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) *
      fderivInProof (fun z => Real.log (detIdentity (w z))) z 1 := by
    refine setIntegral_nonneg measurableSet_ball fun z hz => ?_
    have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    have hBallMembership_4 : fderivInProof (fun z => Real.log (detIdentity (w z))) z 1 =
        fderivInProof (fun y : Space N => Real.log (detIdentity y)) (w z) (fderiv ℂ w z 1) :=
      hL.2.1 ℂ (Space N) (fun y => Real.log (detIdentity y)) w z 1 (hf (w z) (hNeInProof z hz')) (hw z hz')
    have hBallMembership_7 := ((hG N 0).2 (w z) (hNeInProof z hz')).2 (fderiv ℂ w z 1)
    have differentiableOnEqExp : 0 ≤ -Real.log ‖z‖ :=
      neg_nonneg.2 (Real.log_nonpos (norm_nonneg z) (by simpa using (mem_ball_zero_iff.1 hz).le))
    rw [hBallMembership_4, hBallMembership_7.1]
    exact mul_nonneg (mul_nonneg (by positivity) differentiableOnEqExp) hBallMembership_7.2.1
  linarith

private theorem logLeCircleAverage_3 (hL : SpaceContDiffAtCondition) (hD : ClosedBallContDiffAtCondition) (hG : DepLamAllDepData) {N k : ℕ}
    {B : ℂ → Fin k → Space N} (hB : AnalyticOnNhd ℂ B (closedBall 0 1))
    (hNeInProof : ∀ z ∈ closedBall (0 : ℂ) 1, LinearIndependent ℂ (B z)) :
    Real.log (cardEqT (B 0)) ≤ Real.circleAverage (fun z => Real.log (cardEqT (B z))) 0 1 := by
  set eqv := Fintype.equivFin (Fin k → Fin N)
  set w : ℂ → Space (Fintype.card (Fin k → Fin N)) := fun z β => adjugateEqPerm (B z) (eqv.symm β)
  have transvectionInProof_6 : ∀ z, (k.factorial : ℝ) * cardEqT (B z) = detIdentity (w z) := fun z => by
    have hContDiffEqContDiffId : detIdentity (w z) = detIdentity (adjugateEqPerm (B z)) := by
      unfold detIdentity
      exact Fintype.sum_equiv eqv.symm _ _ fun β => rfl
    rw [hContDiffEqContDiffId]
    exact ((hG N k).1 (B z)).1
  have hpos : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < cardEqT (B z) := fun z hz => ((hG N k).1 (B z)).2.1.2 (hNeInProof z hz)
  have hfac : (0 : ℝ) < k.factorial := by positivity
  have hw : AnalyticOnNhd ℂ w (closedBall 0 1) := fun z hz =>
    AnalyticAt.pi fun β => analyticAtGt_7 (hB z hz) _
  have hPosIffNeZeroIdentity : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < detIdentity (w z) := fun z hz => by
    rw [← transvectionInProof_6 z]
    exact mul_pos hfac (hpos z hz)
  have hwne : ∀ z ∈ closedBall (0 : ℂ) 1, w z ≠ 0 := fun z hz h => by
    have h1 := hPosIffNeZeroIdentity z hz
    rw [h] at h1
    simp [detIdentity] at h1
  have differentiableOnEqExp : ∀ z ∈ closedBall (0 : ℂ) 1,
      Real.log (cardEqT (B z)) = Real.log (detIdentity (w z)) - Real.log k.factorial := fun z hz => by
    rw [← transvectionInProof_6 z, Real.log_mul hfac.ne' (hpos z hz).ne']
    ring
  have hcont : ContinuousOn (fun z => Real.log (detIdentity (w z))) (sphere 0 1) := fun z hz =>
    have hz' : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    ((contDiffGt.continuous.continuousAt.comp (hw z hz').continuousAt).log (hPosIffNeZeroIdentity z hz').ne').continuousWithinAt
  have key := logLeCircleAverage_2 hL hD hG hw hwne
  rw [differentiableOnEqExp 0 (by simp), Real.circleAverage_congr_sphere (f₂ := fun z => Real.log (detIdentity (w z)) - Real.log k.factorial)
    (fun z hz => differentiableOnEqExp z (sphere_subset_closedBall (by simpa using hz))),
    Real.circleAverage_fun_sub (hcont.circleIntegrable zero_le_one) (circleIntegrable_const _ _ _),
    Real.circleAverage_const]
  linarith

private theorem analyticAtGtConjIdentity {N k P : ℕ} (l : Fin N → (Fin k → Fin P) → ℂ) {X : ℂ → Space N}
    {B : ℂ → Fin k → Space P} {z : ℂ} (hX : AnalyticAt ℂ X z) (hB : AnalyticAt ℂ B z) :
    AnalyticAt ℂ (fun w => conjIdentity l (X w) (B w)) z := by
  unfold conjIdentity
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun α _ => ?_
  exact analyticAt_const.mul ((analyticAtGt_12 hX i).mul (analyticAtGt_7 hB α))

private theorem mvPolynomialIdentity_5 {N e : ℕ} {Q : MvPolynomial (Fin N) ℂ} (hQ : Q.IsHomogeneous e)
    (c : ℂ) (y : Space N) : MvPolynomial.eval (c • y) Q = c ^ e * MvPolynomial.eval y Q := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : e = ∑ i, d i := by
    rw [hQ.degree_eq_sum_deg_support hd]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simpa using hi
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hdegImpl]
  ring

private theorem normIdentity_3 {N : ℕ} (c : ℂ) (y : Space N) : detIdentity (c • y) = ‖c‖ ^ 2 * detIdentity y := by
  simp only [detIdentity, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem matrixIdentityEqOne_4 {M n : ℕ} {C : Pair (M + 1) n} {Z : UniformlyEncardCondition n} (u : ConeNumPolynomialNumData C Z) {p : Space n × ℂ}
    (hp : p ∈ Z.pts) : Z.matrixIdentity_3 u.num 1 p 0 = 1 := by
  have h := hp.2
  simp only [UniformlyEncardCondition.matrixIdentity_3, u.num_zero, derivationInProof_2]
  rw [Polynomial.eval₂_C, map_pow]
  exact div_self (pow_ne_zero _ h)

private theorem sumEqDet_7 {N k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (F : Fin k → Space N) (α : Fin k → Fin N) :
    adjugateEqPerm (fun a => ∑ b, A a b • F b) α = A.det * adjugateEqPerm F α := by
  unfold adjugateEqPerm
  rw [← Matrix.det_mul]
  congr 1
  ext a c
  simp [Matrix.mul_apply, Finset.sum_apply]

private theorem conjIdentityEqDet_2 {N k P : ℕ} (l : Fin N → (Fin k → Fin P) → ℂ) (y : Space N)
    (A : Matrix (Fin k) (Fin k) ℂ) (F : Fin k → Space P) :
    conjIdentity l y (fun a => ∑ b, A a b • F b) = A.det * conjIdentity l y F := by
  simp only [conjIdentity, sumEqDet_7, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem conjIdentityIdentity {N k P : ℕ} (l : Fin N → (Fin k → Fin P) → ℂ) (c : ℂ) (y : Space N)
    (F : Fin k → Space P) : conjIdentity l (c • y) F = c * conjIdentity l y F := by
  simp only [conjIdentity, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem detIdentityLeConjIdentity_2 (hG : DepLamAllDepData) (hPL : PairPtsCondition) {M n : ℕ} {C : Pair (M + 1) n} {Z : UniformlyEncardCondition n}
    (u : ConeNumPolynomialNumData C Z) {Bc : ℝ}
    (hBc : ∀ p ∈ Z.pts, ∀ W, W = C.finrankEqLogHeight (Z.matrixIdentity_3 u.num 1 p) (fun j => Z.matrixIdentity_3 (u.lift j) 1 p) →
      detIdentity (Z.matrixIdentity_3 u.num 1 p) * cardEqT W ≤ Bc * (‖conjIdentity u.coeff (Z.matrixIdentity_3 u.num 1 p) W‖ ^ 2 * (1 + detIdentity p.1)) ∧
      ‖conjIdentity u.coeff (Z.matrixIdentity_3 u.num 1 p) W‖ ^ 2 * (1 + detIdentity p.1) ≤ Bc * (detIdentity (Z.matrixIdentity_3 u.num 1 p) * cardEqT W))
    {y : Space (M + 1)} {c : Fin n → Space C.R} (hy : C.BijectiveOfRealCondition y c) {q : Space n × ℂ}
    (hq : q ∈ Z.pts) (hyqImpl : y = y 0 • Z.matrixIdentity_3 u.num 1 q) :
    detIdentity y * cardEqT (C.finrankEqLogHeight y c) ≤ Bc * (‖conjIdentity u.coeff y (C.finrankEqLogHeight y c)‖ ^ 2 * (1 + detIdentity q.1)) ∧
      ‖conjIdentity u.coeff y (C.finrankEqLogHeight y c)‖ ^ 2 * (1 + detIdentity q.1) ≤ Bc * (detIdentity y * cardEqT (C.finrankEqLogHeight y c)) := by
  obtain ⟨hyp, -⟩ := hy
  set x := Z.matrixIdentity_3 u.num 1 q with hxdef
  set L : Fin n → Space C.R := fun j => Z.matrixIdentity_3 (u.lift j) 1 q with hLdef
  set F := C.finrankEqLogHeight x L with hArgIdentity
  have hxb : C.BijectiveOfRealCondition x L := (u.basis q hq).2
  have hl : y 0 ≠ 0 := fun h => hyp.1 (by rw [hyqImpl, h, zero_smul])
  have hscImpl : ∀ {d : ℕ} {Q : MvPolynomial (Fin (M + 1)) ℂ}, Q.IsHomogeneous d →
      MvPolynomial.eval y Q = y 0 ^ d * MvPolynomial.eval x Q := fun hQ => by
    rw [show MvPolynomial.eval y _ = MvPolynomial.eval (y 0 • x) _ from congrArg (MvPolynomial.eval · _) hyqImpl]
    exact mvPolynomialIdentity_5 hQ _ _
  have hF0 : F 0 = fun a => MvPolynomial.eval x (C.euler a) := by simp [hArgIdentity, Pair.finrankEqLogHeight]
  have hValueEqBy : ∀ b, sumEqRange C.value x b ∈ Submodule.span ℂ (Set.range F) := by
    intro b
    obtain ⟨a₀, a, h1, -⟩ := ((hPL _ _ C x hxb.1).2.1 L hxb).1 b
    rw [h1]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, ?_⟩))
    simp [hArgIdentity, hLdef, Pair.finrankEqLogHeight]
  have hspanImpl : ∀ b, C.finrankEqLogHeight y c b ∈ Submodule.span ℂ (Set.range F) := by
    intro b
    cases b using Fin.cases with
    | zero =>
      have h : C.finrankEqLogHeight y c 0 = y 0 ^ (C.k + 1) • F 0 := by
        rw [hF0]; funext a; simp [Pair.finrankEqLogHeight, hscImpl (C.degrees.2.2 a)]
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    | succ j =>
      have h : C.finrankEqLogHeight y c j.succ = y 0 ^ (C.e + C.k) • sumEqRange C.value x (c j) := by
        funext l
        simp only [Pair.finrankEqLogHeight, Fin.cons_succ, sumEqRange, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hscImpl (C.degrees.2.1 i l)]; ring
      rw [h]
      exact Submodule.smul_mem _ _ (hValueEqBy _)
  choose A hA using fun a => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hspanImpl a)
  have hB : C.finrankEqLogHeight y c = fun a => ∑ b, A a b • F b := funext fun a => (hA a).symm
  have transvectionInProof_6 : cardEqT (C.finrankEqLogHeight y c) = ‖(Matrix.of A).det‖ ^ 2 * cardEqT F := by
    rw [hB]
    exact ((hG C.P (n + 1)).1 F).2.2 (Matrix.of A)
  have pairInProof_27 : conjIdentity u.coeff y (C.finrankEqLogHeight y c) = (Matrix.of A).det * (y 0 * conjIdentity u.coeff x F) := by
    have h := conjIdentityEqDet_2 u.coeff y (Matrix.of A) F
    simp only [Matrix.of_apply] at h
    rw [hB, h]
    congr 1
    rw [← conjIdentityIdentity, ← hyqImpl]
  have hn : detIdentity y = ‖y 0‖ ^ 2 * detIdentity x := by
    calc detIdentity y = detIdentity (y 0 • x) := congrArg detIdentity hyqImpl
      _ = _ := normIdentity_3 _ _
  obtain ⟨h1, h2⟩ := hBc q hq F rfl
  have hP : ‖conjIdentity u.coeff y (C.finrankEqLogHeight y c)‖ ^ 2 =
      (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * ‖conjIdentity u.coeff x F‖ ^ 2 := by
    rw [pairInProof_27, norm_mul, norm_mul]
    ring
  have hL : 0 ≤ ‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2 := by positivity
  constructor
  · calc detIdentity y * cardEqT (C.finrankEqLogHeight y c) = (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (detIdentity x * cardEqT F) := by
          rw [hn, transvectionInProof_6]; ring
      _ ≤ (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (Bc * (‖conjIdentity u.coeff x F‖ ^ 2 * (1 + detIdentity q.1))) :=
        mul_le_mul_of_nonneg_left h1 hL
      _ = Bc * (‖conjIdentity u.coeff y (C.finrankEqLogHeight y c)‖ ^ 2 * (1 + detIdentity q.1)) := by rw [hP]; ring
  · calc ‖conjIdentity u.coeff y (C.finrankEqLogHeight y c)‖ ^ 2 * (1 + detIdentity q.1)
        = (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (‖conjIdentity u.coeff x F‖ ^ 2 * (1 + detIdentity q.1)) := by rw [hP]; ring
      _ ≤ (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (Bc * (detIdentity x * cardEqT F)) := mul_le_mul_of_nonneg_left h2 hL
      _ = Bc * (detIdentity y * cardEqT (C.finrankEqLogHeight y c)) := by rw [hn, transvectionInProof_6]; ring

private theorem mvPolynomialBound_56 (hG : DepLamAllDepData) (hPL : PairPtsCondition) {M n e m j : ℕ} {C : Pair (M + 1) n}
    {Z : UniformlyEncardCondition n} (u : ConeNumPolynomialNumData C Z) {A B : MvPolynomial (Fin (M + 1)) ℂ} {c Bc : ℝ}
    (hA : A.IsHomogeneous e) (hB : B.IsHomogeneous e) (hc : 0 ≤ c)
    (hBc : ∀ p ∈ Z.pts, ∀ W, W = C.finrankEqLogHeight (Z.matrixIdentity_3 u.num 1 p) (fun j => Z.matrixIdentity_3 (u.lift j) 1 p) →
      detIdentity (Z.matrixIdentity_3 u.num 1 p) * cardEqT W ≤ Bc * (‖conjIdentity u.coeff (Z.matrixIdentity_3 u.num 1 p) W‖ ^ 2 * (1 + detIdentity p.1)) ∧
      ‖conjIdentity u.coeff (Z.matrixIdentity_3 u.num 1 p) W‖ ^ 2 * (1 + detIdentity p.1) ≤ Bc * (detIdentity (Z.matrixIdentity_3 u.num 1 p) * cardEqT W))
    (hcov : ∀ y ∈ C.pts, MvPolynomial.eval y B ≠ 0 → ∃ p ∈ Z.pts, y = y 0 • Z.matrixIdentity_3 u.num 1 p)
    (hbound : ∀ p ∈ Z.pts, ‖MvPolynomial.eval (Z.matrixIdentity_3 u.num 1 p) A‖ ^ 2 *
        detIdentity (Z.matrixIdentity_3 u.num 1 p) ^ (((n + 1) * (C.k + 1) + 1) * m) ≤
      c * ‖MvPolynomial.eval (Z.matrixIdentity_3 u.num 1 p) B‖ ^ 2 * (1 + detIdentity p.1) ^ j)
    {y : Space (M + 1)} {b : Fin n → Space C.R} (hy : C.BijectiveOfRealCondition y b) (hBy : MvPolynomial.eval y B ≠ 0) :
    ‖MvPolynomial.eval y A‖ ^ 2 * ‖conjIdentity u.coeff y (C.finrankEqLogHeight y b)‖ ^ (2 * j) *
        detIdentity y ^ (((n + 1) * (C.k + 1) + 1) * m) ≤
      c * Bc ^ j * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * (((n + 1) * (C.k + 1) + 1) * m)) *
        (detIdentity y * cardEqT (C.finrankEqLogHeight y b)) ^ j := by
  obtain ⟨q, hq, hyqImpl⟩ := hcov y hy.1 hBy
  set x := Z.matrixIdentity_3 u.num 1 q with hxdef
  set E := ((n + 1) * (C.k + 1) + 1) * m with hE
  have hAy : MvPolynomial.eval y A = y 0 ^ e * MvPolynomial.eval x A := by
    rw [show MvPolynomial.eval y A = MvPolynomial.eval (y 0 • x) A from congrArg (MvPolynomial.eval · A) hyqImpl]
    exact mvPolynomialIdentity_5 hA _ _
  have hMvPolynomialIdentity_45 : MvPolynomial.eval y B = y 0 ^ e * MvPolynomial.eval x B := by
    rw [show MvPolynomial.eval y B = MvPolynomial.eval (y 0 • x) B from congrArg (MvPolynomial.eval · B) hyqImpl]
    exact mvPolynomialIdentity_5 hB _ _
  have hn : detIdentity y = ‖y 0‖ ^ 2 * detIdentity x := by
    calc detIdentity y = detIdentity (y 0 • x) := congrArg detIdentity hyqImpl
      _ = _ := normIdentity_3 _ _
  have hb := hbound q hq
  have hpc := (detIdentityLeConjIdentity_2 hG hPL u hBc hy hq hyqImpl).2
  have hs : 0 ≤ ‖conjIdentity u.coeff y (C.finrankEqLogHeight y b)‖ ^ 2 * (1 + detIdentity q.1) := by
    have := valueNonneg_9 q.1
    positivity
  calc ‖MvPolynomial.eval y A‖ ^ 2 * ‖conjIdentity u.coeff y (C.finrankEqLogHeight y b)‖ ^ (2 * j) * detIdentity y ^ E
      = ((‖y 0‖ ^ e) ^ 2 * (‖y 0‖ ^ 2) ^ E * ‖conjIdentity u.coeff y (C.finrankEqLogHeight y b)‖ ^ (2 * j)) *
          (‖MvPolynomial.eval x A‖ ^ 2 * detIdentity x ^ E) := by
        rw [hAy, hn, norm_mul, norm_pow]
        ring
    _ ≤ ((‖y 0‖ ^ e) ^ 2 * (‖y 0‖ ^ 2) ^ E * ‖conjIdentity u.coeff y (C.finrankEqLogHeight y b)‖ ^ (2 * j)) *
          (c * ‖MvPolynomial.eval x B‖ ^ 2 * (1 + detIdentity q.1) ^ j) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = c * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * E) *
          (‖conjIdentity u.coeff y (C.finrankEqLogHeight y b)‖ ^ 2 * (1 + detIdentity q.1)) ^ j := by
        rw [hMvPolynomialIdentity_45, norm_mul, norm_pow, mul_pow (‖conjIdentity u.coeff y (C.finrankEqLogHeight y b)‖ ^ 2), ← pow_mul]
        ring
    _ ≤ c * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * E) * (Bc * (detIdentity y * cardEqT (C.finrankEqLogHeight y b))) ^ j := by
        gcongr
    _ = c * Bc ^ j * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * E) * (detIdentity y * cardEqT (C.finrankEqLogHeight y b)) ^ j := by
        rw [mul_pow]
        ring

private theorem addBound_635 {m j δ K t E κ logBound_710 logBound_712 logBound_709 logBound_711 logBound_707 logBound_708 a P b c q : ℝ} (hE : E = (K + 1) * m)
    (ht : t = (1 + δ) * m - j) (ht0Impl : 0 ≤ t) (hj : 0 ≤ j) (hJImpl : logBound_708 ≤ logBound_709) (hS : logBound_708 = a + j * P - b)
    (hP : logBound_712 + logBound_710 ≤ c + 2 * P + q) (hg : logBound_710 ≤ logBound_711) (hn : logBound_712 ≤ logBound_707) :
    m * ((1 + δ) * logBound_710 - (K - δ) * logBound_712) - (-E * logBound_712 + j * (c + q) - 2 * a + 2 * b + κ) ≤
      2 * logBound_709 + t * (logBound_711 + logBound_707) - κ := by
  subst hE ht
  linarith [mul_le_mul_of_nonneg_left hP hj, mul_le_mul_of_nonneg_left (add_le_add hg hn) ht0Impl]

set_option maxHeartbeats 400000 in
theorem hboundCompare : ArithmeticHyperbolicCondition_6 := by
  intro hL hD hG hPL M n e m j C Z u A B δ c hA hB hm hj hcov hbound p hp hAB
  obtain ⟨Bc, hBc⟩ := u.compare
  set x := Z.matrixIdentity_3 u.num 1 p with hxdef
  have hxb : C.BijectiveOfRealCondition x fun j => Z.matrixIdentity_3 (u.lift j) 1 p := (u.basis p hp).2
  have hx0 : x 0 = 1 := matrixIdentityEqOne_4 u hp
  rw [map_mul] at hAB
  obtain ⟨hAx, hordle⟩ := mul_ne_zero_iff.1 hAB
  have hnx : 0 < detIdentity x := arithmeticPos_2 hxb.1.1
  have hgp : 0 < cardEqT (C.finrankEqLogHeight x fun j => Z.matrixIdentity_3 (u.lift j) 1 p) := ((hG _ _).1 _).2.1.2 hxb.2
  have hnp : 0 < 1 + detIdentity p.1 := by linarith [valueNonneg_9 p.1]
  set E := ((n + 1) * (C.k + 1) + 1) * m with hE
  have hc : 0 < c := by
    have h1 := hbound p hp
    have h2 : 0 < ‖MvPolynomial.eval x A‖ ^ 2 * detIdentity x ^ E := mul_pos (by positivity) (pow_pos hnx _)
    by_contra hc
    push Not at hc
    have : c * ‖MvPolynomial.eval x B‖ ^ 2 * (1 + detIdentity p.1) ^ j ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc (by positivity)) (pow_nonneg hnp.le _)
    linarith
  have hByIdentity_59 : 0 < Bc := by
    have h1 := (hBc p hp _ rfl).1
    by_contra h
    push Not at h
    have : Bc * (‖conjIdentity u.coeff x (C.finrankEqLogHeight x fun j => Z.matrixIdentity_3 (u.lift j) 1 p)‖ ^ 2 * (1 + detIdentity p.1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h (mul_nonneg (by positivity) hnp.le)
    linarith [mul_pos hnx hgp]
  set κ := c * Bc ^ j with hκ
  have hLtOfLtOfLeIdentity_5 : 0 < κ := mul_pos hc (pow_pos hByIdentity_59 _)
  set A₁ := -(E : ℝ) * Real.log (detIdentity x) + j * (Real.log Bc + Real.log (1 + detIdentity p.1)) -
    2 * Real.log ‖MvPolynomial.eval x A‖ + 2 * Real.log ‖MvPolynomial.eval x B‖ + Real.log κ with hA₁
  refine ⟨A₁ / m, ?_⟩
  intro X cbImpl hX hcb hClosedBallMembership eqnsInProof_3
  have hclImpl : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 := fun z hz => (eqnsInProof_3 z hz).1.1
  set W : ℂ → Fin (n + 1) → Space C.P := fun z => C.finrankEqLogHeight (X z) (cbImpl z) with hWdef
  have hW : AnalyticOnNhd ℂ W (closedBall 0 1) := fun z hz => analyticAtGt_5 C (hX z hz) (hcb z hz)
  have hLinearIndependentIdentity_5 : ∀ z ∈ closedBall (0 : ℂ) 1, LinearIndependent ℂ (W z) := fun z hz => (eqnsInProof_3 z hz).2
  have hXc : ContinuousOn X (closedBall 0 1) := hX.continuousOn
  have hWcImpl : ContinuousOn W (closedBall 0 1) := hW.continuousOn
  have hSphereMembership_2 : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  set S : ℂ → ℂ := fun z => MvPolynomial.eval (X z) A * conjIdentity u.coeff (X z) (W z) ^ j /
    (MvPolynomial.eval (X z) B * X z 0 ^ E) with hS
  have hnum : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (X z) A * conjIdentity u.coeff (X z) (W z) ^ j)
      (closedBall 0 1) := fun z hz =>
    (analyticAtGtMvPolynomial (hX z hz) A).mul ((analyticAtGtConjIdentity u.coeff (hX z hz) (hW z hz)).pow j)
  have hden : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (X z) B * X z 0 ^ E) (closedBall 0 1) := fun z hz =>
    (analyticAtGtMvPolynomial (hX z hz) B).mul ((analyticAtGt_12 (hX z hz) 0).pow E)
  have hValuationIdentity_2 : MeromorphicOn S (closedBall 0 1) := fun z hz =>
    (hnum z hz).meromorphicAt.div (hden z hz).meromorphicAt
  have hP0 := detIdentityLeConjIdentity_2 hG hPL u hBc (y := X 0) (c := cbImpl 0) (eqnsInProof_3 0 (by simp)) hp
    (by rw [hClosedBallMembership, hx0, one_smul])
  rw [hClosedBallMembership] at hP0
  have hg0 : 0 < cardEqT (C.finrankEqLogHeight x (cbImpl 0)) := by
    have h := ((hG _ _).1 _).2.1.2 (eqnsInProof_3 0 (by simp)).2
    rwa [hClosedBallMembership] at h
  have hPNeBot : conjIdentity u.coeff x (C.finrankEqLogHeight x (cbImpl 0)) ≠ 0 := by
    intro h0
    have := hP0.1
    rw [h0, norm_zero, zero_pow two_ne_zero, zero_mul, mul_zero] at this
    linarith [mul_pos hnx hg0]
  have hden0Impl : MvPolynomial.eval (X 0) B * X 0 0 ^ E ≠ 0 := by
    rw [hClosedBallMembership, hx0, one_pow, mul_one]; exact hordle
  have hS0 : AnalyticAt ℂ S 0 := (hnum 0 (by simp)).div (hden 0 (by simp)) hden0Impl
  have hCircleAverage : S 0 ≠ 0 := by
    simp only [hS, hWdef, hClosedBallMembership]
    refine div_ne_zero (mul_ne_zero hAx (pow_ne_zero _ hPNeBot)) ?_
    rw [hx0, one_pow, mul_one]; exact hordle
  set Φ : ℂ → ℝ := fun z => κ * (detIdentity (X z) * cardEqT (W z)) ^ j / detIdentity (X z) ^ E with hΦ
  have hNormEqBy_6 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖S z‖ ^ 2 ≤ Φ z := by
    intro z hz
    have hnz : 0 < detIdentity (X z) := arithmeticPos_2 (hclImpl z hz)
    have hgzImpl : 0 < cardEqT (W z) := ((hG _ _).1 _).2.1.2 (hLinearIndependentIdentity_5 z hz)
    have hCircleAverage_3 : 0 ≤ Φ z := by positivity
    by_cases hunitInProof_5 : MvPolynomial.eval (X z) B = 0
    · simp [hS, hunitInProof_5, hCircleAverage_3]
    obtain ⟨q, hq, hyqImpl⟩ := hcov (X z) (eqnsInProof_3 z hz).1 hunitInProof_5
    have hCircleAverage_2 : X z 0 ≠ 0 := by
      intro h0; apply hclImpl z hz; rw [hyqImpl, h0, zero_smul]
    have hsbImpl := mvPolynomialBound_56 hG hPL u hA hB hc.le hBc hcov hbound (eqnsInProof_3 z hz) hunitInProof_5
    have hDPos : 0 < ‖MvPolynomial.eval (X z) B * X z 0 ^ E‖ ^ 2 := by
      have : MvPolynomial.eval (X z) B * X z 0 ^ E ≠ 0 := mul_ne_zero hunitInProof_5 (pow_ne_zero _ hCircleAverage_2)
      positivity
    simp only [hS, hΦ, norm_div, div_pow]
    rw [div_le_div_iff₀ hDPos (pow_pos hnz _)]
    calc ‖MvPolynomial.eval (X z) A * conjIdentity u.coeff (X z) (W z) ^ j‖ ^ 2 * detIdentity (X z) ^ E
        = ‖MvPolynomial.eval (X z) A‖ ^ 2 * ‖conjIdentity u.coeff (X z) (W z)‖ ^ (2 * j) * detIdentity (X z) ^ E := by
          rw [norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm j 2]
      _ ≤ c * Bc ^ j * ‖MvPolynomial.eval (X z) B‖ ^ 2 * ‖X z 0‖ ^ (2 * E) * (detIdentity (X z) * cardEqT (W z)) ^ j := hsbImpl
      _ = κ * (detIdentity (X z) * cardEqT (W z)) ^ j * ‖MvPolynomial.eval (X z) B * X z 0 ^ E‖ ^ 2 := by
          rw [hκ, norm_mul, norm_pow]; ring
  set sublatticeSub_2 : ℂ → ℝ := fun z => Real.log ‖S z‖ with hBallMembership
  set submoduleInProof_23 : ℂ → ℝ := fun z => Real.log (cardEqT (W z)) with hAddLeL
  set addSubgroupInProof : ℂ → ℝ := fun z => Real.log (detIdentity (X z)) with hOneLeLog_2
  have hClosedBall : ∀ z ∈ closedBall (0 : ℂ) 1, S z ≠ 0 →
      2 * sublatticeSub_2 z ≤ Real.log κ + j * (addSubgroupInProof z + submoduleInProof_23 z) - E * addSubgroupInProof z := by
    intro z hz hLogLeZ
    have hnz : 0 < detIdentity (X z) := arithmeticPos_2 (hclImpl z hz)
    have hgzImpl : 0 < cardEqT (W z) := ((hG _ _).1 _).2.1.2 (hLinearIndependentIdentity_5 z hz)
    have h1 := Real.log_le_log (by positivity) (hNormEqBy_6 z hz)
    rw [Real.log_pow, hΦ, Real.log_div (by positivity) (by positivity), Real.log_mul hLtOfLtOfLeIdentity_5.ne' (by positivity),
      Real.log_pow, Real.log_pow, Real.log_mul hnz.ne' hgzImpl.ne'] at h1
    simp only [hBallMembership, hOneLeLog_2, hAddLeL]
    push_cast at h1 ⊢
    linarith
  have hContinuousOnIdentity_4 : ContinuousOn submoduleInProof_23 (closedBall 0 1) := fun z hz =>
    (spaceGt.continuousAt.comp_continuousWithinAt (hWcImpl z hz)).log
      (((hG _ _).1 _).2.1.2 (hLinearIndependentIdentity_5 z hz)).ne'
  have hContinuousOnIdentity_2 : ContinuousOn addSubgroupInProof (closedBall 0 1) := fun z hz =>
    (continuousDetIdentity.continuousAt.comp_continuousWithinAt (hXc z hz)).log (arithmeticPos_2 (hclImpl z hz)).ne'
  have hCircleIntegrableEqMono : CircleIntegrable submoduleInProof_23 0 1 := (hContinuousOnIdentity_4.mono hSphereMembership_2).circleIntegrable zero_le_one
  have hCircleIntegrableEqMono_2 : CircleIntegrable addSubgroupInProof 0 1 := (hContinuousOnIdentity_2.mono hSphereMembership_2).circleIntegrable zero_le_one
  have hCircleIntegrableIdentity_2 : CircleIntegrable sublatticeSub_2 0 1 :=
    MeromorphicOn.circleIntegrable_log_norm fun z hz => hValuationIdentity_2 z (hSphereMembership_2 (by simpa using hz))
  set K : ℝ := ((n : ℝ) + 1) * ((C.k : ℝ) + 1) with hK
  have hLamIdentity_8 : (fun z => C.logDetIdentity δ 0 (X z) (cbImpl z)) = fun z => (1 + δ) * submoduleInProof_23 z - (K - δ) * addSubgroupInProof z := by
    funext z; simp [Pair.logDetIdentity, hAddLeL, hOneLeLog_2, hWdef, hK]
  have hCircleIntegrableEqBy_2 : CircleIntegrable (fun z => C.logDetIdentity δ 0 (X z) (cbImpl z)) 0 1 := by
    rw [hLamIdentity_8]
    exact (ContinuousOn.sub (continuousOn_const.mul hContinuousOnIdentity_4) (continuousOn_const.mul hContinuousOnIdentity_2)).mono hSphereMembership_2
      |>.circleIntegrable zero_le_one
  set t : ℝ := (1 + δ) * m - j with ht
  have ht0Impl : 0 ≤ t := by rw [ht]; linarith
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hEcImpl : (E : ℝ) = (K + 1) * m := by simp only [hE, hK]; push_cast; ring
  set R : ℂ → ℝ := fun z => (2 * sublatticeSub_2 z + t * (submoduleInProof_23 z + addSubgroupInProof z) - Real.log κ) / m with hR
  have iR : CircleIntegrable R 0 1 := by
    have a1 : IntervalIntegrable (fun θ => sublatticeSub_2 (circleMap 0 1 θ)) volume 0 (2 * Real.pi) := hCircleIntegrableIdentity_2
    have a2 : IntervalIntegrable (fun θ => submoduleInProof_23 (circleMap 0 1 θ)) volume 0 (2 * Real.pi) := hCircleIntegrableEqMono
    have a3 : IntervalIntegrable (fun θ => addSubgroupInProof (circleMap 0 1 θ)) volume 0 (2 * Real.pi) := hCircleIntegrableEqMono_2
    exact (((a1.const_mul 2).add ((a2.add a3).const_mul t)).sub intervalIntegrable_const).div_const m
  have factorialInProof_189 : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) 1), R z ≤ C.logDetIdentity δ 0 (X z) (cbImpl z) := by
    have hH : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (X z) (A * B)) (closedBall 0 1) := fun z hz =>
      analyticAtGtMvPolynomial (hX z hz) _
    have hH0 : MvPolynomial.eval (X 0) (A * B) ≠ 0 := by rw [hClosedBallMembership, map_mul]; exact mul_ne_zero hAx hordle
    filter_upwards [valueNeZero_102 hH hH0, self_mem_codiscreteWithin (sphere (0 : ℂ) 1)] with z hz hzs
    have hzb : z ∈ closedBall (0 : ℂ) 1 := hSphereMembership_2 hzs
    rw [map_mul] at hz
    obtain ⟨mvPolynomialCastRingHom_6, hunitInProof_5⟩ := mul_ne_zero_iff.1 hz
    obtain ⟨q, hq, hyqImpl⟩ := hcov (X z) (eqnsInProof_3 z hzb).1 hunitInProof_5
    have hCircleAverage_2 : X z 0 ≠ 0 := by
      intro h0; apply hclImpl z hzb; rw [hyqImpl, h0, zero_smul]
    have hPz : conjIdentity u.coeff (X z) (W z) ≠ 0 := by
      have hc1 := (detIdentityLeConjIdentity_2 hG hPL u hBc (eqnsInProof_3 z hzb) hq hyqImpl).1
      intro h0
      rw [show W z = C.finrankEqLogHeight (X z) (cbImpl z) from rfl] at h0
      rw [h0, norm_zero, zero_pow two_ne_zero, zero_mul, mul_zero] at hc1
      linarith [mul_pos (arithmeticPos_2 (hclImpl z hzb)) (((hG _ _).1 _).2.1.2 (hLinearIndependentIdentity_5 z hzb))]
    have hLogLeZ : S z ≠ 0 :=
      div_ne_zero (mul_ne_zero mvPolynomialCastRingHom_6 (pow_ne_zero _ hPz)) (mul_ne_zero hunitInProof_5 (pow_ne_zero _ hCircleAverage_2))
    have h1 := hClosedBall z hzb hLogLeZ
    have h2 : C.logDetIdentity δ 0 (X z) (cbImpl z) = (1 + δ) * submoduleInProof_23 z - (K - δ) * addSubgroupInProof z := congrFun hLamIdentity_8 z
    rw [h2, hR, div_le_iff₀ hmpos]
    rw [hEcImpl] at h1
    linarith
  have spanUniv_33 := circleAverageBound iR hCircleIntegrableEqBy_2 factorialInProof_189
  have hR' : Real.circleAverage R 0 1 = (2 * Real.circleAverage sublatticeSub_2 0 1 +
      t * (Real.circleAverage submoduleInProof_23 0 1 + Real.circleAverage addSubgroupInProof 0 1) - Real.log κ) / m :=
    circleAverageIdentity hCircleIntegrableIdentity_2 hCircleIntegrableEqMono hCircleIntegrableEqMono_2 2 t (Real.log κ) m
  have hnc : ContinuousOn (fun z => detIdentity (X z)) (closedBall 0 1) := continuousDetIdentity.comp_continuousOn hXc
  have hgcImpl : ContinuousOn (fun z => cardEqT (W z)) (closedBall 0 1) := spaceGt.comp_continuousOn hWcImpl
  have coeffInProof_58 : ContinuousOn Φ (closedBall 0 1) :=
    (continuousOn_const.mul ((hnc.mul hgcImpl).pow j)).div (hnc.pow E) fun z hz =>
      pow_ne_zero _ (arithmeticPos_2 (hclImpl z hz)).ne'
  obtain ⟨K', hK'⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn coeffInProof_58
  have hSb : ∃ K, ∀ z ∈ closedBall (0 : ℂ) 1, ‖S z‖ ≤ K := by
    refine ⟨max 1 K', fun z hz => ?_⟩
    by_cases h1 : ‖S z‖ ≤ 1
    · exact h1.trans (le_max_left _ _)
    · have h2 := hNormEqBy_6 z hz
      have h3 := (Real.le_norm_self (Φ z)).trans (hK' z hz)
      nlinarith [le_max_right 1 K']
  have hJImpl : Real.log ‖S 0‖ ≤ Real.circleAverage sublatticeSub_2 0 1 := logLeCircleAverage hValuationIdentity_2 hS0 hCircleAverage hSb
  have hPolynomialDvdG : addSubgroupInProof 0 ≤ Real.circleAverage addSubgroupInProof 0 1 := logLeCircleAverage_2 hL hD hG hX hclImpl
  have hFInProof : submoduleInProof_23 0 ≤ Real.circleAverage submoduleInProof_23 0 1 := logLeCircleAverage_3 hL hD hG hW hLinearIndependentIdentity_5
  have hAddSubgroupEqLog : addSubgroupInProof 0 = Real.log (detIdentity x) := by simp only [hOneLeLog_2, hClosedBallMembership]
  have hLogIdentity_67 : Real.log ‖S 0‖ = Real.log ‖MvPolynomial.eval x A‖ +
      j * Real.log ‖conjIdentity u.coeff x (C.finrankEqLogHeight x (cbImpl 0))‖ - Real.log ‖MvPolynomial.eval x B‖ := by
    have hMvPolynomialIdentity_57 : S 0 = MvPolynomial.eval x A * conjIdentity u.coeff x (C.finrankEqLogHeight x (cbImpl 0)) ^ j / MvPolynomial.eval x B := by
      simp only [hS, hWdef, hClosedBallMembership, hx0, one_pow, mul_one]
    have hA0Impl : ‖MvPolynomial.eval x A‖ ≠ 0 := norm_ne_zero_iff.2 hAx
    have hB0 : ‖MvPolynomial.eval x B‖ ≠ 0 := norm_ne_zero_iff.2 hordle
    have hCoeffNePowNeZero : ‖conjIdentity u.coeff x (C.finrankEqLogHeight x (cbImpl 0))‖ ^ j ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hPNeBot)
    rw [hMvPolynomialIdentity_57, norm_div, norm_mul, norm_pow, Real.log_div (mul_ne_zero hA0Impl hCoeffNePowNeZero) hB0, Real.log_mul hA0Impl hCoeffNePowNeZero,
      Real.log_pow]
  have hLogBound_60 : Real.log (detIdentity x) + Real.log (cardEqT (C.finrankEqLogHeight x (cbImpl 0))) ≤
      Real.log Bc + 2 * Real.log ‖conjIdentity u.coeff x (C.finrankEqLogHeight x (cbImpl 0))‖ + Real.log (1 + detIdentity p.1) := by
    have h1 := Real.log_le_log (mul_pos hnx hg0) hP0.1
    rw [Real.log_mul hnx.ne' hg0.ne', Real.log_mul hByIdentity_59.ne' (by positivity),
      Real.log_mul (by positivity) hnp.ne', Real.log_pow] at h1
    push_cast at h1
    linarith
  have hSubmoduleEqLogNonneg : submoduleInProof_23 0 = Real.log (cardEqT (C.finrankEqLogHeight x (cbImpl 0))) := by simp only [hAddLeL, hWdef, hClosedBallMembership]
  have hSubmoduleIdentity_27 : C.logDetIdentity δ 0 x (cbImpl 0) = (1 + δ) * submoduleInProof_23 0 - (K - δ) * addSubgroupInProof 0 := by
    rw [← hClosedBallMembership]; exact congrFun hLamIdentity_8 0
  have key : m * ((1 + δ) * submoduleInProof_23 0 - (K - δ) * addSubgroupInProof 0) - A₁ ≤
      2 * Real.circleAverage sublatticeSub_2 0 1 + t * (Real.circleAverage submoduleInProof_23 0 1 + Real.circleAverage addSubgroupInProof 0 1) -
        Real.log κ := by
    rw [hA₁, ← hAddSubgroupEqLog]
    rw [← hAddSubgroupEqLog, ← hSubmoduleEqLogNonneg] at hLogBound_60
    exact addBound_635 hEcImpl ht ht0Impl (Nat.cast_nonneg j) hJImpl hLogIdentity_67 hLogBound_60 hFInProof hPolynomialDvdG
  rw [hSubmoduleIdentity_27]
  calc (1 + δ) * submoduleInProof_23 0 - (K - δ) * addSubgroupInProof 0 - A₁ / m
      = (m * ((1 + δ) * submoduleInProof_23 0 - (K - δ) * addSubgroupInProof 0) - A₁) / m := by
        rw [sub_div, mul_div_cancel_left₀ _ hmpos.ne']
    _ ≤ (2 * Real.circleAverage sublatticeSub_2 0 1 + t * (Real.circleAverage submoduleInProof_23 0 1 + Real.circleAverage addSubgroupInProof 0 1) -
        Real.log κ) / m := div_le_div_of_nonneg_right key hmpos.le
    _ = Real.circleAverage R 0 1 := hR'.symm
    _ ≤ _ := spanUniv_33

end Arithmetic.Hyperbolic.Log
