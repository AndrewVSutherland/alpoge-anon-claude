import P.InvariantKernelsAndNorms.InvariantDistanceBounds.InfDistIsBounded
import P.PureShimuraVarieties.HermitianSymmetricDomains.EvaluatedMatrixDeterminant
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.TendstoUniformlyOnHasSum
import P.PureShimuraVarieties.GaloisActionOnPoints.GrindMatchScalars

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.J
open Matrix Complex Filter Topology Metric SymplecticEmbeddingZilberPink.B PureShimura.AutomorphicForms PureShimura.AutomorphicForms.P PureShimura.AdelicGaloisAction.Ab PureShimura.HeckeWronskians.P
open PureShimura.W (pderivEqTotalDegree existsFderivContDiff Int)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open PureShimura.AdelicGaloisAction.EvalZeroDenseComplSingletonTheory (jt)
open PureShimura.N.AddEqOfEqSubTransposePowTheory (subalgebraInProof_14)
open MvPolynomial (eval aeval)

section
variable {X : Type} {ν : X → ℝ} {a b n : ℕ} {φ ψ : X → ℂ} {A B : X → FlipCondition n ℂ}
def ConstNormNonnegCondition (ν : X → ℝ) (a : ℕ) (φ : X → ℂ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖φ x‖ ≤ C * (1 + |ν x|) ^ a
theorem ConstNormNonnegCondition.const (z : ℂ) : ConstNormNonnegCondition ν a fun _ => z :=
  ⟨‖z‖, norm_nonneg z, fun _ => le_mul_of_one_le_right (norm_nonneg z) (one_le_pow₀ (by simp))⟩
theorem ConstNormNonnegCondition.add : ConstNormNonnegCondition ν a φ → ConstNormNonnegCondition ν a ψ → ConstNormNonnegCondition ν a fun x => φ x + ψ x
  | ⟨C, p, h⟩, ⟨C', p', h'⟩ => ⟨C + C', add_nonneg p p', fun x => (norm_add_le_of_le (h x) (h' x)).trans_eq (add_mul _ _ _).symm⟩
theorem ConstNormNonnegCondition.mul : ConstNormNonnegCondition ν a φ → ConstNormNonnegCondition ν b ψ → ConstNormNonnegCondition ν (a + b) fun x => φ x * ψ x
  | ⟨C, p, h⟩, ⟨C', p', h'⟩ => ⟨C * C', mul_nonneg p p', fun x => (norm_mul_le_of_le (h x) (h' x)).trans_eq (by ring)⟩
theorem ConstNormNonnegCondition.mprInProof {ι : Type} {f : ι → X → ℂ} (h : ∀ i, ConstNormNonnegCondition ν a (f i)) (s : Finset ι) : ConstNormNonnegCondition ν a fun x => ∑ i ∈ s, f i x :=
  Finset.sum_fn s f ▸ Finset.sum_induction f _ (fun _ _ => ConstNormNonnegCondition.add) (ConstNormNonnegCondition.const 0) fun i _ => h i
theorem ConstNormNonnegCondition.inlMemInr {ι : Type} {f : ι → X → ℂ} (h : ∀ i, ConstNormNonnegCondition ν a (f i)) (s : Finset ι) : ConstNormNonnegCondition ν (s.card * a) fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ConstNormNonnegCondition.const 1
  | insert i s hi ih => simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_one_mul, mul_comm (f i _)]
                        exact ih.mul (h i)
def EvalElimCondition_2 (ν : X → ℝ) (a : ℕ) (A : X → FlipCondition n ℂ) : Prop := ∀ i j, ConstNormNonnegCondition ν a fun x => A x i j
theorem EvalElimCondition_2.const (M : FlipCondition n ℂ) : EvalElimCondition_2 ν a fun _ => M := fun _ _ => ConstNormNonnegCondition.const _
theorem EvalElimCondition_2.add (h : EvalElimCondition_2 ν a A) (k : EvalElimCondition_2 ν a B) : EvalElimCondition_2 ν a fun x => A x + B x := fun i j => (h i j).add (k i j)
theorem EvalElimCondition_2.mul (h : EvalElimCondition_2 ν a A) (k : EvalElimCondition_2 ν b B) : EvalElimCondition_2 ν (a + b) fun x => A x * B x :=
  fun i j => ConstNormNonnegCondition.mprInProof (fun l => (h i l).mul (k l j)) _
theorem EvalElimCondition_2.smul (h : EvalElimCondition_2 ν a A) (b : ℕ) (z : ℂ) : EvalElimCondition_2 ν (b + a) fun x => z • A x := fun i j => (ConstNormNonnegCondition.const z).mul (h i j)
theorem EvalElimCondition_2.det (h : EvalElimCondition_2 ν a A) : ConstNormNonnegCondition ν (0 + n * a) fun x => (A x).det := by
  simp only [det_apply']
  exact ConstNormNonnegCondition.mprInProof (fun σ => (ConstNormNonnegCondition.const _).mul (by simpa using ConstNormNonnegCondition.inlMemInr (fun i => h (σ i) i) Finset.univ)) _
variable {D : Dt} {v : X → MatrixMvPolynomialCondition D.n ℂ} (h : ∀ i, ConstNormNonnegCondition ν a fun x => v x i)
include h
theorem EvalElimCondition_2.ad : EvalElimCondition_2 ν a fun x => ad D.L ℂ (v x) := fun p q => by
  simp only [PureShimura.ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact ConstNormNonnegCondition.mprInProof (fun i => (h i).mul (ConstNormNonnegCondition.const (a := 0) _)) _
theorem EvalElimCondition_2.e2 : EvalElimCondition_2 ν (a + a) fun x => D.e2 (v x) := by
  have := ((EvalElimCondition_2.const 1).add ((EvalElimCondition_2.ad h).smul a 1)).add (zero_add (a + a) ▸ ((EvalElimCondition_2.ad h).mul (EvalElimCondition_2.ad h)).smul 0 2⁻¹)
  simp only [one_smul, ← sq] at this
  exact this
end

def MatrixSubmoduleCondition_2 : Prop := ∀ (D : Dt) (a : D.IsCompactIndLinearIndependentYData), ∃ C : ℝ, ∀ y ∈ D.X, ∀ γ, ArithmeticActionCondition_2 D.L D.y₀ γ → arithmeticAction γ y ∈ a.set →
  ‖arithmeticAction γ y‖ ≤ C * (1 + ‖y‖)
theorem idealLeValuationBound {g g' : ℝ} {j : ℂ} (a : 0 < g) (b : g ≤ 1) (c : g' ≤ 1) (e : g' * ‖j‖ ^ 2 = g) : g ≤ ‖j‖ :=
  abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖j‖]) (norm_nonneg j) |>.2
variable {D : Dt} {M k : ℕ} {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} {y : MatrixMvPolynomialCondition D.n ℝ}
theorem toFinsetBotLe (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ D.X, 1 ≤ cardEqT D y * (C * (1 + ‖y‖) ^ (D.n * 2)) := by
  have o : EvalElimCondition_2 (fun y : MatrixMvPolynomialCondition D.n ℝ => ‖y‖) 1 D.ofRealIdentity_2 := EvalElimCondition_2.ad fun i => ⟨1, zero_le_one, fun y => by
    simpa [comapIdentity] using (norm_le_pi_norm y i).trans (le_add_of_nonneg_left zero_le_one)⟩
  have a : EvalElimCondition_2 (fun y : MatrixMvPolynomialCondition D.n ℝ => ‖y‖) 2 D.natDegreeNeEval_2 := by
    have := (((o.smul 1 I).add (o.mul o)).smul 0 2⁻¹).smul 0 (-1)
    simp only [neg_smul, one_smul, ← sq] at this
    exact this
  obtain ⟨C, p, h⟩ := ((((EvalElimCondition_2.const (a := 0) (D.natDegreeNeEval_2 D.y₀)).mul a).mul (EvalElimCondition_2.const (a := 0) (D.natDegreeNeEval_2 D.y₀))).add
    (EvalElimCondition_2.const (1 - D.natDegreeNeEval_2 D.y₀))).det
  simp only [abs_norm, zero_add, add_zero] at h
  exact ⟨C, p, fun y m => (detEqOne_5 ch auImpl m).ge.trans (mul_le_mul_of_nonneg_left (h y) (norm_nonneg _))⟩
theorem castGtLeC (cn : BasisAevalIdentityCondition) : ∃ C : ℝ, 0 ≤ C ∧ ∀ Z, ∀ x ∈ D.X, ‖D.castGt (D.e2 Z) x‖ ≤ C * (1 + ‖Z‖) ^ (D.n * 2) := by
  obtain ⟨C₀, _, c0, -⟩ := (cn D).2.2.2.2
  have a : EvalElimCondition_2 (fun q : MatrixMvPolynomialCondition D.n ℂ × D.X => ‖q.1‖) (1 + 1) fun q => D.e2 q.1 := EvalElimCondition_2.e2 fun i => ⟨1, zero_le_one, fun q => by
    simpa using (norm_le_pi_norm q.1 i).trans (le_add_of_nonneg_left zero_le_one)⟩
  have b : EvalElimCondition_2 (fun q : MatrixMvPolynomialCondition D.n ℂ × D.X => ‖q.1‖) (0 + 0) fun q => D.e2 (D.co D.y₀ q.2) := EvalElimCondition_2.e2 fun i => ⟨|C₀|, abs_nonneg _,
    fun q => (norm_le_pi_norm _ i).trans ((c0 _ q.2.2).2.2.2.2.trans (by simpa using le_abs_self C₀))⟩
  obtain ⟨C, p, h⟩ := (((((EvalElimCondition_2.const (a := 0) (D.natDegreeNeEval_2 D.y₀)).mul a).mul b).mul (EvalElimCondition_2.const (a := 0) (D.natDegreeNeEval_2 D.y₀))).add
    (EvalElimCondition_2.const (1 - D.natDegreeNeEval_2 D.y₀))).det
  simp only [abs_norm, zero_add, add_zero, Nat.reduceAdd] at h
  exact ⟨C, p, fun Z x m => h (Z, ⟨x, m⟩)⟩
theorem mulLePow_47 (ch : N.EqvSymCondition) (cn : BasisAevalIdentityCondition) (matrixInProof_30 : IsCompactIsOpenCondition) (p : 0 < M) (h : D.subringInProof_4 M k f) (a : D.IsCompactIndLinearIndependentYData) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ a.set, ‖f y‖ ≤ C * (1 + ‖y‖) ^ (D.n * 2 * k) := by
  obtain ⟨η, hValuePos_3, O, -, o', -, H⟩ := matrixInProof_30 D M a a.K p a.existsValuationSubringAlgebraMap.1 a.existsValuationSubringAlgebraMap.2
  obtain ⟨Θ, a1, a2, -⟩ := H k f h
  obtain ⟨C, hC⟩ := ((isCompact_closedBall _ 1).prod (a.existsValuationSubringAlgebraMap.1.image_of_continuousOn (((ch D).1 _ mvPolynomialEqSum).1.mono a.existsValuationSubringAlgebraMap.2))
    ).exists_bound_of_continuousOn (a1.continuousOn.mono (Set.prod_mono (IntermediateFieldAdjoinCondition.intermediateFieldGt p hValuePos_3) o'))
  obtain ⟨B, hB⟩ := a.valuationLePow
  obtain ⟨C₂, p₂, g2⟩ := castGtLeC (D := D) cn
  refine ⟨|C| * (C₂ * (2 * |B| + 2) ^ (D.n * 2)) ^ k, by positivity, fun y ⟨t, t0, x, hx, tr⟩ => ?_⟩
  have z : ∀ j, 0 ≤ (I * t j).im := fun j => by simp [t0 j]
  have b : ‖a.subringExt fun j => I * t j‖ ≤ 2 * (|B| + ‖y‖) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => by
    have b1Impl := (norm_le_pi_norm _ l).trans ((congrArg norm (add_sub_cancel_left y _).symm).trans_le
      (norm_sub_le_of_le (hB t t0 x hx _ tr) le_rfl))
    rw [show (a.subringExt fun j => I * t j) l = 2 * I * ((∑ j, (t j / 2) • fun i => (a.N j i : ℝ)) l : ℝ) by
      simp only [Dt.IsCompactIndLinearIndependentYData.subringExt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ofReal_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by push_cast; ring, norm_mul, norm_mul, norm_I, norm_real, Complex.norm_two]
    linarith [le_abs_self B]
  have n1 := (hC (_, D.co D.y₀ x) ⟨IntermediateFieldAdjoinCondition.qParamIff p z, x, hx, rfl⟩).trans (le_abs_self C)
  have n2Impl := (g2 _ x (a.existsValuationSubringAlgebraMap.2 hx)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show 1 + ‖a.subringExt fun j => I * t j‖ ≤ (2 * |B| + 2) * (1 + ‖y‖) by nlinarith [abs_nonneg B, norm_nonneg y]) _) p₂)
  rw [← a2 x (a.existsValuationSubringAlgebraMap.2 hx) (o' ⟨x, hx, rfl⟩) _ _ (fun j => (neg_lt_zero.2 hValuePos_3).trans_le (z j)) tr, norm_mul, norm_pow]
  refine (mul_le_mul n1 (pow_le_pow_left₀ (norm_nonneg _) n2Impl k) (by positivity) (abs_nonneg C)).trans_eq ?_
  generalize 2 * |B| + 2 = u, 1 + ‖y‖ = v
  ring
theorem matrixEqFinitePlace (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) (cn : BasisAevalIdentityCondition) (matrixInProof_30 : IsCompactIsOpenCondition) (comapIffValuation : IntermediateFieldAdjoinCondition.SubMembershipArithmeticAction) (subIsSymm : MatrixSubmoduleCondition_2) (p : 0 < M) (d : 3 ∣ M) (h : D.subringInProof_4 M k f) :
    ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ (4 * D.n * k) := by
  obtain ⟨C₀, _, c0, -⟩ := (cn D).2.2.2.2
  obtain ⟨C₁, p₁, g1⟩ := toFinsetBotLe (D := D) ch auImpl
  obtain ⟨𝒞, f1, f2, -⟩ := comapIffValuation D M p d
  choose C C0 hC using mulLePow_47 ch cn matrixInProof_30 p h
  choose S hS using subIsSymm D
  obtain ⟨C', hC'⟩ := (f1.image fun a => C a * (1 + S a) ^ (D.n * 2 * k)).bddAbove
  refine ⟨C' * C₁ ^ k, fun y m => ?_⟩
  obtain ⟨γ, i, a, ha, q⟩ := f2 y m
  have g := MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg i
  have b : ‖f (arithmeticAction γ y)‖ ≤ C' * (1 + ‖y‖) ^ (D.n * 2 * k) := (hC a _ q).trans (le_trans (by
    beta_reduce
    rw [mul_assoc (C a), ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith [hS a y m γ g q, logBound_2 y]) _) (C0 a))
      (mul_le_mul_of_nonneg_right (hC' ⟨a, ha, rfl⟩) (by positivity)))
  have decayLog := (g1 y m).trans (mul_le_mul_of_nonneg_right (idealLeValuationBound (c0 y m).1 (c0 y m).2.1 (c0 _ (arithmeticActionMembership g m)).2.1 (valuationSubringValuation cn g m).2.2)
    (by positivity))
  rw [h.2 γ i y m, norm_mul, norm_pow, ← adjoinEqA] at b
  refine (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ decayLog (n := k))).trans ?_
  rw [mul_pow, mul_right_comm]
  exact (mul_le_mul_of_nonneg_right b (by positivity)).trans_eq (by ring)

variable (c : MatrixIsOpenConvexIsConnectedData D) (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition)
theorem colEqFderiv (h : D.OpensDifferentiableAtToMulData f) (hy : y ∈ D.X) (w : Fin c.N → ℂ) : pderivEqTotalDegree D (c.B *ᵥ w) f y = fderiv ℂ (fun v => f (c.pt v)) (c.cd y) w := by
  obtain ⟨m, -, e⟩ := c.bij.2 y hy
  rw [← (((pullIff c).1 h).differentiableAt (c.op.1.mem_nhds m)).lineDeriv_eq_fderiv]
  refine EventuallyEq.deriv_eq (((Continuous.tendsto' (f := fun s : ℂ => c.cd y + s • w) (by fun_prop) 0 _ (by simp)).eventually
    (c.op.1.eventually_mem m)).mono fun s q => congrArg f ?_)
  rw [← e, ← mulVec_smul, ← mulVec_add, ← MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.submatrixEqMatrix c q]
  exact Set.InjOn.leftInvOn_invFunOn (fun a p b q r => by
    rw [← (c.bij.2 a p).2.1, c.op.2.2.2.1 ((c.bij.2 a p).2.2.trans (r.trans (c.bij.2 b q).2.2.symm)), (c.bij.2 b q).2.1])
      (c.bij.1 _ q).1
variable (y) in
def subringIdentity : Set (Fin c.N → ℂ) := (c.cd y + ·) ⁻¹' c.Ω
variable (y) in
def natDegreeEqQ (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) (z : Fin c.N → ℂ) : ℂ := f (c.pt (c.cd y + z))
variable (y) in
def existsCastSubmatrix (G : (Fin c.N → ℂ) → ℂ) (x : MatrixMvPolynomialCondition D.n ℝ) : ℂ := G (c.cd x - c.cd y)
theorem isOpenMemSubringIdentity (hy : y ∈ D.X) : IsOpen (subringIdentity y c) ∧ Convex ℝ (subringIdentity y c) ∧ Bornology.IsBounded (subringIdentity y c) ∧ 0 ∈ subringIdentity y c :=
  ⟨c.op.1.preimage (by fun_prop), c.op.2.1.translate_preimage_right _,
    (isometry_add_left _).antilipschitz.isBounded_preimage c.op.2.2.1, show c.cd y + 0 ∈ c.Ω by rw [add_zero]; exact (c.bij.2 y hy).1⟩
theorem subringIdentityIdentity_11 {x : MatrixMvPolynomialCondition D.n ℝ} (hx : x ∈ D.X) : c.cd x - c.cd y ∈ subringIdentity y c ∧ natDegreeEqQ y c f (c.cd x - c.cd y) = f x := by
  rw [subringIdentity, natDegreeEqQ, Set.mem_preimage, add_sub_cancel, (c.bij.2 x hx).2.1]; exact ⟨(c.bij.2 x hx).1, rfl⟩
theorem bijAddSubCancelLeftEq {G : (Fin c.N → ℂ) → ℂ} {z} (h : z ∈ subringIdentity y c) : natDegreeEqQ y c (existsCastSubmatrix y c G) z = G z := by
  rw [natDegreeEqQ, existsCastSubmatrix, (c.bij.1 _ h).2, add_sub_cancel_left]
theorem fderivIdentity_16 (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) : fderiv ℂ (natDegreeEqQ y c f) 0 = fderiv ℂ (fun v => f (c.pt v)) (c.cd y) :=
  (fderiv_comp_add_left (f := fun v => f (c.pt v)) (c.cd y)).trans (by rw [add_zero])
theorem differentiableOnSubringIdentity (h : D.OpensDifferentiableAtToMulData f) : DifferentiableOn ℂ (natDegreeEqQ y c f) (subringIdentity y c) := ((pullIff c).1 h).comp (by fun_prop) fun _ h => h
theorem pullIffFunProp {G : (Fin c.N → ℂ) → ℂ} (h : DifferentiableOn ℂ G (subringIdentity y c)) : D.OpensDifferentiableAtToMulData (existsCastSubmatrix y c G) := (pullIff c).2
  ((h.comp (f := (· - c.cd y)) (by fun_prop) fun v m => show c.cd y + (v - c.cd y) ∈ c.Ω by rwa [add_sub_cancel]).congr
    fun v m => by rw [existsCastSubmatrix, (c.bij.1 v m).2]; rfl)
theorem subringIffValuation (finsuppAntidiagIffDegree : MonodromyFramework.CharZeroCardCondition) (hy : y ∈ D.X) {G : (Fin c.N → ℂ) → ℂ} (h : DifferentiableOn ℂ G (subringIdentity y c)) : AnalyticAt ℂ G 0 := by
  obtain ⟨-, -, -, -, m⟩ := finsuppAntidiagIffDegree D c
  exact (((m _).1 (pullIffFunProp c h) _ (isOpenMemSubringIdentity c hy).2.2.2).comp (f := (c.cd y + ·)) (analyticAt_const.add analyticAt_id)).congr
    (((isOpenMemSubringIdentity c hy).1.eventually_mem (isOpenMemSubringIdentity c hy).2.2.2).mono fun _ => bijAddSubCancelLeftEq c)
include hc ce
theorem submoduleCompletionSubringIdentity (hy : y ∈ D.X) (h : D.OpensDifferentiableAtToMulData f) {C : ℝ} {a : ℕ} (b : ∀ x ∈ D.X, ‖f x‖ ≤ C * (1 + ‖x‖) ^ a) : submoduleCompletion (subringIdentity y c) a (natDegreeEqQ y c f) := by
  obtain ⟨C₁, C0, h1⟩ := MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.up D.mem (hc _ D.L D.y₀ D.mem).2.2.1
  obtain ⟨R, intermediateFieldFrame, hR⟩ := c.op.2.2.1.exists_pos_norm_le
  obtain ⟨S, hS⟩ := (isOpenMemSubringIdentity c hy).2.2.1.isCompact_closure.exists_bound_of_continuousOn (continuous_infDist_pt (subringIdentity y c)ᶜ).continuousOn
  refine ⟨differentiableOnSubringIdentity c h, |C| * (S + C₁ * (R + S)) ^ a, fun z m => ?_⟩
  have s1 := (le_abs_self _).trans (hS z (subset_closure m))
  have s0 : 0 ≤ infDist z (subringIdentity y c)ᶜ := infDist_nonneg
  have s2 := ball_infDist_subset_compl (x := z) (s := (subringIdentity y c)ᶜ)
  generalize infDist z (subringIdentity y c)ᶜ = r at *
  refine (mul_le_mul_of_nonneg_right ((b _ (c.bij.1 _ m).1).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
    (by positivity)).trans ?_
  rw [mul_assoc, ← mul_pow, add_mul, one_mul]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add s1 ?_) a) (abs_nonneg C)
  rcases s0.eq_or_lt with rfl | p
  · rw [mul_zero]; positivity
  have q : 0 < R + S := by linarith
  have := h1 _ (MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.subringIdentity c hc ce m).1 (r / (R + S)) (by positivity) ((div_le_one q).2 (by linarith)) (by
    rw [← map_smul, ← mulVec_smul, add_smul, one_smul, add_assoc]
    refine (MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.subringIdentity c hc ce (not_not.1 (s2 ?_))).1
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ q]
    exact mul_lt_mul_of_pos_left ((hR _ m).trans_lt (by linarith)) p)
  rwa [(MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.subringIdentity c hc ce m).2, ← div_le_iff₀ q, mul_comm, ← div_mul_eq_mul_div]
omit hc ce in
theorem zIdentity_22 (hy : y ∈ D.X) (fractionRingAlgebraMap : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ v ∈ c.Ω, ball v (δ / (1 + ‖c.pt v‖)) ⊆ c.Ω) {G} {a : ℕ}
    (h : submoduleCompletion (subringIdentity y c) a G) : ∃ C : ℝ, ∀ x ∈ D.X, ‖existsCastSubmatrix y c G x‖ ≤ C * (1 + ‖x‖) ^ a := by
  obtain ⟨g, C, hC⟩ := h
  rcases (subringIdentity y c)ᶜ.eq_empty_or_nonempty with e | e
  · obtain ⟨S, hS⟩ := (isCompact_of_isClosed_isBounded (isOpen_compl_iff.1 (e ▸ isOpen_empty))
      (isOpenMemSubringIdentity c hy).2.2.1).exists_bound_of_continuousOn g.continuousOn
    exact ⟨|S|, fun x m => ((hS _ (subringIdentityIdentity_11 c (f := 0) m).1).trans (le_abs_self S)).trans
      (le_mul_of_one_le_right (abs_nonneg S) (one_le_pow₀ (logBound_2 x)))⟩
  obtain ⟨δ, δ0, -, hδ⟩ := fractionRingAlgebraMap
  refine ⟨C / δ ^ a, fun x m => ?_⟩
  have := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ((le_infDist e (r := δ / (1 + ‖x‖))).2 fun u q => not_lt.1
    fun l => q (hδ _ (c.bij.2 x m).1 (by
      rwa [(c.bij.2 x m).2.1, mem_ball', dist_eq_norm, ← sub_sub, ← dist_eq_norm]))) a) (norm_nonneg _)).trans
        (hC _ (subringIdentityIdentity_11 c (f := 0) m).1)
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), ← le_div_iff₀ (by positivity)] at this
  exact this.trans_eq (by ring)

end PureShimura.InvariantKernel.J
