import P.PureShimuraVarieties.GaloisActionOnPoints.FContractibleSpace
import P.PureShimuraVarieties.HermitianSymmetricDomains.SurjectiveOfInjectiveSubMulVec
import P.PureShimuraVarieties.HermitianSymmetricDomains.InjMatrix
import P.PureShimuraVarieties.HermitianSymmetricDomains.SummableGtExp
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.SingleMemSubmodule
set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.PosSemidefTraceSmulTheory
open Matrix Filter Topology PureShimura.L NormedSpace
variable {n : ℕ} {L : LieLattice n} {x y Y Y' : Fin n → ℝ} {Q T : FlipCondition n ℝ} {s t : ℝ}
theorem traceMemSpan (h : Q.PosDef) (h' : (Q * T).PosSemidef) : 0 ≤ T.trace := by
  obtain ⟨c⟩ := mulEqOneCommMatrix h (T := T) (by
    have : (Q * T)ᵀ = Q * T := h'.1
    rwa [transpose_mul, show Qᵀ = Q from h.1] at this)
  refine (c.tr id fun a m => ?_).trans_eq (congrArg trace c.id)
  obtain ⟨v, z, e⟩ := c.mulEqDiagonal_2 a m
  have := h'.dotProduct_mulVec_nonneg v
  rw [← mulVec_mulVec, e, mulVec_smul, dotProduct_smul] at this
  exact (mul_nonneg_iff_of_pos_right (h.dotProduct_mulVec_pos z)).1 this
theorem traceBound_2 (c : subalgebraValuationSubring Q T) {u v : ℝ → ℝ} (h : ∀ a b, 0 ≤ (u a - u b) * (v a - v b)) :
    (c.F u).trace * (c.F v).trace ≤ n * (c.F (u * v)).trace := by
  have k : ∀ p q r s : ℝ, (∀ a, 0 ≤ p * (u a * v a) - q * u a - r * v a + s * 1) →
      0 ≤ p * (c.F (u * v)).trace - q * (c.F u).trace - r * (c.F v).trace + s * n := fun p q r s h => by
    simpa only [map_add, map_sub, map_smul, map_one, trace_add, trace_sub, trace_smul, trace_one, Fintype.card_fin,
      smul_eq_mul] using c.tr (p • (u * v) - q • u - r • v + s • 1) fun a _ => h a
  linarith [k n (c.F v).trace (c.F u).trace (c.F (u * v)).trace fun a => by
    linarith [k 1 (v a) (u a) (u a * v a) fun b => by linarith [h a b]]]
theorem isHermitianPosDef {X : Type} [TopologicalSpace X] {M : X → FlipCondition n ℝ} (c : Continuous M) {a : X} (h : (M a).PosDef) :
    ∀ᶠ b in 𝓝 a, (M b).IsHermitian → (M b).PosDef := by
  refine ((isCompact_sphere (0 : MatrixMvPolynomialCondition n ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun x v => 0 < v ⬝ᵥ M x *ᵥ v) fun v s => (isOpen_lt continuous_const (by fun_prop)).mem_nhds
      (h.dotProduct_mulVec_pos (Metric.ne_of_mem_sphere s one_ne_zero))).mono fun x a p =>
        .of_dotProduct_mulVec_pos p fun v d => ?_
  have := a _ (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) d))
  have k : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 d)
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul] at this
  exact (mul_pos_iff_of_pos_left k).1 ((mul_pos_iff_of_pos_left k).1 this)
theorem expEqMatrix_2 (h : y ∈ pts L) (v : MatrixMvPolynomialCondition n ℝ) : exp (ad L ℝ (Real.pi • y)) *ᵥ v = matrixInProof_21 L y *ᵥ v := by
  have h1 := congrArg (· *ᵥ v) h.1
  simp only [pow_three, ← mulVec_mulVec, neg_mulVec] at h1
  rw [matrixMapSmulEq, matrixInProof_21, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
  generalize ad L ℝ y = A at h1
  refine dotProduct_eq _ _ fun u => ?_
  have d := fun t => ((AutomorphicForms.G.hasDerivAtGtNormedSpace A u v t).fun_add (((Real.hasDerivAt_sin t).fun_mul
    (AutomorphicForms.G.hasDerivAtGtNormedSpace A u (A *ᵥ v) t)).fun_add (((Real.hasDerivAt_cos t).const_add 1).fun_mul
      (AutomorphicForms.G.hasDerivAtGtNormedSpace A u (A *ᵥ A *ᵥ v) t)))).congr_deriv (g' := 0) (by rw [h1, mulVec_neg, dotProduct_neg]; ring)
  have := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) Real.pi 0
  simp only [Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero, zero_smul, NormedSpace.exp_zero, one_mulVec] at this
  rw [dotProduct_comm _ u, dotProduct_comm _ u, dotProduct_add, dotProduct_smul, smul_eq_mul]
  linarith
variable (L) in
def addSubmonoidOneBound (x y : MatrixMvPolynomialCondition n ℝ) : ℝ := (matrixInProof_21 L x * matrixInProof_21 L y).trace
variable (L) in
def oneLeFinrank (y Y : MatrixMvPolynomialCondition n ℝ) : MatrixMvPolynomialCondition n ℝ := exp (ad L ℝ Y) *ᵥ y
def eeImpl (t a : ℝ) : ℝ := Real.exp (-2 * t * a)
theorem singleIdentity_9 (s t : ℝ) : eeImpl s * eeImpl t = eeImpl (s + t) := funext fun a => (Real.exp_add _ _).symm.trans (by
  unfold eeImpl
  ring_nf)
theorem valuationIdentityIff_5 : oneLeFinrank L y 0 = y := by rw [oneLeFinrank, valueEqZero, NormedSpace.exp_zero, one_mulVec]
theorem traceMulCommMulVecSmulEq : addSubmonoidOneBound L x y = addSubmonoidOneBound L y x := trace_mul_comm _ _
theorem submoduleSystemMembership_4 (p : PpImpl L y Y) (t : ℝ) : PpImpl L y (t • Y) := by rw [PpImpl, mulVec_smul, p, smul_neg]
theorem atTopElim (h : x ∈ pts L) : matrixInProof_17 L x * (matrixInProof_21 L x * matrixInProof_21 L y) = matrixInProof_17 L y := by
  rw [matrixInProof_17, matrixInProof_17, neg_mul, mul_assoc, ← mul_assoc (matrixInProof_21 L x), matrixEqOne_6 h.1, one_mul]
variable (h : y ∈ pts L) (p : PpImpl L y Y)
include h
theorem nIdentity_16 : addSubmonoidOneBound L y y = n := by rw [addSubmonoidOneBound, matrixEqOne_6 h.1, trace_one, Fintype.card_fin]
include p
theorem aMemIntermediateField (c : subalgebraValuationSubring (matrixInProof_17 L y) (ad L ℝ Y)) (t : ℝ) : matrixInProof_21 L (oneLeFinrank L y (t • Y)) = matrixInProof_21 L y * c.F (eeImpl t) := by
  have := (submoduleSystemMembership_4 p t).sNeMass h rfl
  rw [show -ad L ℝ (t • Y) = c.F ((-t) • id) by rw [map_smul, c.id, matrixMapSmulEq, neg_smul], c.exp, ← map_mul] at this
  rw [← one_mul (matrixInProof_21 L _), ← matrixEqOne_6 h.1, mul_assoc, oneLeFinrank, this]
  exact congrArg (fun f => matrixInProof_21 L y * c.F f) (funext fun a => (Real.exp_add _ _).symm.trans (congrArg Real.exp (by
    simp only [Pi.smul_apply, id, smul_eq_mul]
    ring)))
theorem matrixEqMul_6 (c : subalgebraValuationSubring (matrixInProof_17 L y) (ad L ℝ Y)) (s t : ℝ) : addSubmonoidOneBound L (oneLeFinrank L y (s • Y)) (oneLeFinrank L y (t • Y)) = (c.F (eeImpl (t - s))).trace := by
  rw [addSubmonoidOneBound, aMemIntermediateField h p c t, show eeImpl t = eeImpl s * eeImpl (t - s) by rw [singleIdentity_9, add_sub_cancel], map_mul, ← mul_assoc (matrixInProof_21 L y),
    ← aMemIntermediateField h p, ← mul_assoc, show matrixInProof_21 L (oneLeFinrank L y (s • Y)) * _ = 1 from matrixEqOne_6 ((submoduleSystemMembership_4 p s).expMemPts h).1, one_mul]
theorem conv (hx : x ∈ pts L) {r : ℝ} (a : addSubmonoidOneBound L x y < r) (b : addSubmonoidOneBound L x (oneLeFinrank L y Y) < r) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    addSubmonoidOneBound L x (oneLeFinrank L y (t • Y)) < r := by
  obtain ⟨c⟩ := mulEqOneCommMatrix (matrixPosDef h) (p.sym h)
  have h1 : ∀ f : ℝ → ℝ, (∀ a, 0 ≤ f a) → 0 ≤ (matrixInProof_21 L x * matrixInProof_21 L y * c.F f).trace := fun f hf => traceMemSpan (matrixPosDef hx) (by
    convert (matrixPosDef h).posSemidef.conjTranspose_mul_mul_same (c.F (Real.sqrt ∘ f)) using 1
    rw [conjTranspose_eq_transpose_of_trivial, c.sym, mul_assoc (matrixInProof_17 L y), ← map_mul, ← mul_assoc, atTopElim hx]
    exact congrArg (fun f => matrixInProof_17 L y * c.F f) (funext fun a => (Real.mul_self_sqrt (hf a)).symm))
  have h2 := h1 ((1 - t) • 1 + t • eeImpl 1 - eeImpl t) fun a => by
    have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-2 * 1 * a)) (sub_nonneg.2 t1) t0 (sub_add_cancel _ _)
    rw [Real.exp_zero, show (1 - t) • (0 : ℝ) + t • (-2 * 1 * a) = -2 * t * a by simp only [smul_eq_mul]; ring] at this
    exact sub_nonneg.2 this
  simp only [map_add, map_sub, map_smul, map_one, mul_add, mul_sub, mul_smul_comm, mul_one, mul_assoc, ← aMemIntermediateField h p c,
    trace_add, trace_sub, trace_smul, one_smul] at h2
  exact (sub_nonneg.1 h2).trans_lt (convex_Iio r a b (sub_nonneg.2 t1) t0 (sub_add_cancel _ _))
theorem mulBoundInProof_179 (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    addSubmonoidOneBound L y (oneLeFinrank L y (s • Y)) * addSubmonoidOneBound L (oneLeFinrank L y (s • Y)) (oneLeFinrank L y Y) ≤ n * addSubmonoidOneBound L y (oneLeFinrank L y Y) := by
  obtain ⟨c⟩ := mulEqOneCommMatrix (matrixPosDef h) (p.sym h)
  have k : ∀ t, 0 ≤ t → Antitone (eeImpl t) := fun t t0 a b l =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left l (by linarith))
  have := traceBound_2 c (u := eeImpl (s - 0)) (v := eeImpl (1 - s)) fun a b => (le_total a b).elim
    (fun l => mul_nonneg (sub_nonneg.2 (k _ (by linarith) l)) (sub_nonneg.2 (k _ (by linarith) l)))
    fun l => mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (k _ (by linarith) l)) (sub_nonpos.2 (k _ (by linarith) l))
  rwa [singleIdentity_9, show s - 0 + (1 - s) = 1 - 0 by ring, ← matrixEqMul_6 h p, ← matrixEqMul_6 h p, ← matrixEqMul_6 h p, zero_smul, one_smul, valuationIdentityIff_5] at this
theorem low : n + Y ⬝ᵥ matrixInProof_17 L y *ᵥ Y ≤ addSubmonoidOneBound L y (oneLeFinrank L y Y) := by
  obtain ⟨c⟩ := mulEqOneCommMatrix (matrixPosDef h) (p.sym h)
  have k : ∀ x : ℝ, 0 ≤ x → 2 + x ^ 2 / 2 ≤ Real.exp x + Real.exp (-x) := fun x x0 => by
    linarith [Real.quadratic_le_exp_of_nonneg x0, Real.add_one_le_exp (-x)]
  have := c.tr (eeImpl (1 - 0) + eeImpl (0 - 1) - (2 : ℝ) • 1 - (2 : ℝ) • (id * id)) fun a _ => by
    show 0 ≤ Real.exp _ + Real.exp _ - 2 * 1 - 2 * (a * a)
    rw [show -2 * (1 - 0) * a = -(2 * a) by ring, show -2 * (0 - 1) * a = 2 * a by ring]
    rcases le_total 0 a with l | l
    · linarith [k (2 * a) (by linarith)]
    · have := k (-(2 * a)) (by linarith)
      rw [neg_neg] at this
      linarith
  simp only [map_add, map_sub, map_smul, map_one, map_mul, c.id, trace_add, trace_sub, trace_smul, trace_one,
    Fintype.card_fin, smul_eq_mul, ← matrixEqMul_6 h p c, zero_smul, one_smul, valuationIdentityIff_5, ← traceIdentity] at this
  rw [traceMulCommMulVecSmulEq (y := y)] at this
  rw [matrixInProof_17, neg_mulVec, ← mulVec_mulVec, p, mulVec_neg, neg_neg]
  linarith
theorem inj (p' : PpImpl L y Y') (e : oneLeFinrank L y Y = oneLeFinrank L y Y') : Y = Y' := by
  obtain ⟨d⟩ := mulEqOneCommMatrix (matrixPosDef h) (T := matrixInProof_21 L y * matrixInProof_21 L (oneLeFinrank L y Y)) (by
    rw [← show (matrixInProof_17 L y)ᵀ = matrixInProof_17 L y from (matrixPosDef h).1, ← transpose_mul, atTopElim h, show (matrixInProof_17 L y)ᵀ = matrixInProof_17 L y from (matrixPosDef h).1, atTopElim h]
    exact (matrixPosDef (p.expMemPts h)).1)
  have k : ∀ Z, PpImpl L y Z → oneLeFinrank L y Y = oneLeFinrank L y Z → d.F Real.log = ad L ℝ ((-2 : ℝ) • Z) := fun Z q e => by
    obtain ⟨c⟩ := mulEqOneCommMatrix (matrixPosDef h) (q.sym h)
    have := aMemIntermediateField h q c 1
    rw [one_smul] at this
    refine c.ext' fun a _ v hvImpl => ?_
    rw [d.eNNRealIdentity (a := eeImpl 1 a) (by rw [e, this, ← mul_assoc, matrixEqOne_6 h.1, one_mul, c.eNNRealIdentity hvImpl]), eeImpl, Real.log_exp, matrixMapSmulEq,
      smul_mulVec, hvImpl, smul_smul, mul_one]
  exact smul_right_injective _ (by norm_num) (injectiveLieAlgebra h ((k Y p rfl).symm.trans (k Y' p' e)))
end PureShimura.GaloisActionOnPoints.PosSemidefTraceSmulTheory
