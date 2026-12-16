import P.PureShimuraVarieties.SiegelSets.BijLie

set_option autoImplicit false
noncomputable section
namespace PureShimura.MonodromyFramework.ExistsGtDetOneAddMulCommTheory
open Matrix Complex Filter Topology SymplecticEmbeddingZilberPink.B PureShimura.MonodromyFramework.AlgImpl PureShimura.MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory PureShimura.MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory

section
variable {N : ℕ}
def detEqFromCols (a : ℂ) (r : Fin N → ℂ) (M : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  of (Fin.cons (Fin.cons a r) fun p => Fin.cons 0 (M p))
lemma detEqMatrix_3 (a : ℂ) (r : Fin N → ℂ) (M : Matrix (Fin N) (Fin N) ℂ) : (detEqFromCols a r M).det = a * M.det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun p _ => by
    rw [show detEqFromCols a r M p.succ 0 = 0 from rfl, mul_zero, zero_mul], add_zero]
  exact congrArg (· * M.det) (one_mul a)
def pderivDivisibility (x : Fin (N + 1) → ℂ) (l : Fin (N + 1) → (Fin N → ℂ) →L[ℂ] ℂ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  of fun i => Fin.cons (x i) fun p => l i (Pi.single p 1)
lemma pderivDivisibilityEqCons (x : Fin (N + 1) → ℂ) (l : Fin (N + 1) → (Fin N → ℂ) →L[ℂ] ℂ) (a : ℂ) (r : Fin N → ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) :
    pderivDivisibility x l * detEqFromCols a r M = of fun i => Fin.cons (x i * a) fun q => x i * r q + l i (M *ᵥ Pi.single q 1) := by
  ext i j
  rw [mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ((congrArg _ (Finset.sum_eq_zero fun p _ => mul_zero _)).trans (add_zero _))
    (fun q => congrArg (x i * r q + ·) ?_) j
  rw [pi_eq_sum_univ' (M *ᵥ Pi.single q 1), map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, mulVec_single_one]
  exact mul_comm _ _
lemma consEqSucc {x x' : Fin (N + 1) → ℂ} {l l' : Fin (N + 1) → (Fin N → ℂ) →L[ℂ] ℂ} {s : ℂ} {μ : (Fin N → ℂ) → ℂ}
    {M : Matrix (Fin N) (Fin N) ℂ} (a : ∀ i, x' i = s * x i) (b : ∀ i w, l' i (M *ᵥ w) = s * l i w + x i * μ w) :
    (pderivDivisibility x' l').det * M.det = s ^ (N + 1) * (pderivDivisibility x l).det := by
  have : pderivDivisibility x' l' * detEqFromCols 1 0 M = pderivDivisibility x l * detEqFromCols s (fun q => μ (Pi.single q 1)) (s • 1) := by
    rw [pderivDivisibilityEqCons, pderivDivisibilityEqCons]
    refine congrArg of (funext fun i => congrArg₂ _ (by rw [a, mul_one, mul_comm]) (funext fun q => ?_))
    rw [b, smul_mulVec, one_mulVec, map_smul, Pi.zero_apply, mul_zero, zero_add, add_comm, smul_eq_mul]
  have := congrArg det this
  rw [det_mul, det_mul, detEqMatrix_3, detEqMatrix_3, one_mul, det_smul, det_one, mul_one, Fintype.card_fin] at this
  rw [this]; ring
end

variable {D : Dt}
variable (D) in
def lamNeZero_2 : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] ℂ := toBilin' (isKillingDistinct D.L ℂ)
lemma mulIdentity_136 (S T : FlipCondition D.n ℂ) (x y : MatrixMvPolynomialCondition D.n ℂ) : lamNeZero_2 D (S *ᵥ x) (T *ᵥ y) = x ⬝ᵥ (Sᵀ * isKillingDistinct D.L ℂ * T) *ᵥ y := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  exact toBilin'_apply' _ _ _
lemma mulIdentityOneMulVecEq (a x y : MatrixMvPolynomialCondition D.n ℂ) : lamNeZero_2 D x (ad D.L ℂ a *ᵥ y) = -lamNeZero_2 D (ad D.L ℂ a *ᵥ x) y := by
  have e := mulIdentity_136 1 (ad D.L ℂ a) x y
  have e' := mulIdentity_136 (ad D.L ℂ a) 1 x y
  rw [one_mulVec] at e e'
  rw [e, e', transpose_one, one_mul, mul_one, eq_neg_of_add_eq_zero_left (addEqZero a), neg_mulVec, dotProduct_neg, neg_neg]
lemma mapSmulMapSubEq (y : MatrixMvPolynomialCondition D.n ℝ) (x x' : MatrixMvPolynomialCondition D.n ℂ) : lamNeZero_2 D x (D.pm y *ᵥ x') = lamNeZero_2 D (D.natDegreeNeEval_2 y *ᵥ x) x' := by
  simp only [ofRealIdentity_9, addIdentity_116, Dt.ofRealIdentity_2, map_smul, map_sub, map_add, map_neg, mulIdentityOneMulVecEq, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.neg_apply, smul_eq_mul]
  ring
lemma comapIdentityEqIdealIdentity (γ : memPts D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : comapIdentity (idealIdentity ℝ γ *ᵥ y) = idealIdentity ℂ γ *ᵥ comapIdentity y := funext fun i => by
  simp [comapIdentity, mulVec, dotProduct]
lemma powGtMem {f f' : MatrixMvPolynomialCondition D.n ℝ → ℂ} (h : f ∈ D.castGtDet) (e : ∀ y ∈ D.X, f' y = f y) : f' ∈ D.castGtDet :=
  let ⟨⟨φ, a, b⟩, C, k, d⟩ := h
  ⟨⟨φ, a, fun y hy => (e y hy).trans (b y hy)⟩, C, k, fun y hy => e y hy ▸ d y hy⟩

variable (c : MatrixIsOpenConvexIsConnectedData D) (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition)
lemma mulVecMulVecMemEq (w : Fin c.N → ℂ) : D.ofRealIdentity_2 D.y₀ *ᵥ c.B *ᵥ w = -I • c.B *ᵥ w := by
  rw [← c.op.2.2.2.2, ← mulVec_mulVec]; exact mulVecSmulMulVecSubEq D.mem _
include hc ce

lemma isUnitGtElim (x : MatrixMvPolynomialCondition D.n ℂ) : ∃ w, c.B *ᵥ w = D.pm D.y₀ *ᵥ x := by
  have e := mulVecSmulMulVecSubEq D.mem x
  generalize D.pm D.y₀ *ᵥ x = ξ at *
  obtain ⟨t, t0, h⟩ := ((show Tendsto (fun t : ℝ => t • reLmCompLeft _ ξ) (𝓝 0) (𝓝 0) from
    Continuous.tendsto' (by fun_prop) _ _ (zero_smul _ _)).eventually (bMemLie D.mem (zeroMemLie D.mem))).exists_gt
  have h := h (Submodule.smul_mem _ _ (lieIdentity_3 e).1)
  have := (c.bij.2 _ ((hc _ D.L D.y₀ D.mem).1.mapsTo h)).2.2.trans ((ce D _ memConnectedComponentInMemMem).2.2 _ h).1
  rw [← map_smul, (lieIdentity_3 (L := D.L) (J := D.y₀) (ξ := t • ξ) (by
    rw [mulVec_smul, show ad D.L ℂ (comapIdentity D.y₀) *ᵥ ξ = _ from e, smul_comm])).2] at this
  exact ⟨t⁻¹ • _, by rw [mulVec_smul, this, inv_smul_smul₀ t0.ne']⟩

variable {v : Fin c.N → ℂ} (h : v ∈ c.Ω)
include h
lemma evalEqZero {u : MatrixMvPolynomialCondition D.n ℂ} (e : D.ofRealIdentity_2 (c.pt v) *ᵥ u = I • u) (w : Fin c.N → ℂ) :
    lamNeZero_2 D u (comapIdentity (fderiv ℝ c.pt v w)) = I * lamNeZero_2 D u (c.B *ᵥ w) := by
  have k := congrArg (lamNeZero_2 D u) (aevalDistinct hc ce c.B (c.analyticAtGtPolynomial.1 v h).differentiableAt
    ((c.op.1.eventually_mem h).mono fun x hx => ⟨(c.bij.1 x hx).1, submatrixEqMatrix c hx⟩) rfl w)
  have r := (rel hc ce memConnectedComponentInMemMem (c.bij.1 v h).1).2
  rw [submatrixEqMatrix c h] at r
  have z : ad D.L ℂ _ *ᵥ u = 0 := finsuppStrictBound (E := (D.ofRealIdentity_2 (c.pt v)).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I
    (expIdentity (yMemPts_2 (c.bij.1 v h).1)) (shift r) e
  have e : ad D.L ℂ (comapIdentity (c.pt v)) *ᵥ u = I • u := e
  rw [matrixIdentity_13, map_sub, sub_mulVec, ← matrixIdentity_13, ← matrixIdentity_13, e, sub_eq_zero] at z
  rw [mulVecDotProductEq (c.B *ᵥ w)] at k
  simp only [map_add, map_sub, map_neg, map_smul, mulIdentityOneMulVecEq, ← z, e, LinearMap.smul_apply, smul_eq_mul] at k
  linear_combination (I / 2) * k + (lamNeZero_2 D u (comapIdentity (fderiv ℝ c.pt v w)) - I * lamNeZero_2 D u (c.B *ᵥ w)) * I_mul_I

lemma fieldIdentity {η : MatrixMvPolynomialCondition D.n ℂ} (e : D.ofRealIdentity_2 D.y₀ *ᵥ η = I • η) :
    D.ofRealIdentity_2 (c.pt v) *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η = I • D.e2 (c.B *ᵥ v) *ᵥ η := by
  have r := (rel hc ce memConnectedComponentInMemMem (c.bij.1 v h).1).2
  rw [submatrixEqMatrix c h] at r
  have s := shift (mulVecMulVecMemEq c v)
  have z : ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ η = 0 :=
    submoduleExpSym (E := (D.ofRealIdentity_2 D.y₀).mulVecLin) (W := (ad D.L ℂ (c.B *ᵥ v)).mulVecLin) memOfValuationLeOne_2 (expIdentity D.mem) s η
  have e : ad D.L ℂ (comapIdentity D.y₀) *ᵥ η = I • η := e
  refine k1Impl (E := (D.ofRealIdentity_2 (c.pt v)).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (expIdentity (yMemPts_2 (c.bij.1 v h).1))
    (shift r) ?_
  rw [mulVecLin_apply, mulVecLin_apply, matrixIdentity_13 (_ - _), map_sub, map_add, map_smul, sub_mulVec, add_mulVec, smul_mulVec]
  refine congrArg (HSub.hSub (D.ofRealIdentity_2 (c.pt v) *ᵥ _)) ?_
  simp only [← matrixIdentity_13, Dt.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_add, mulVec_smul, s, e, z]
  module

theorem arithmeticEqMvPolynomial {γ : memPts D.n} (g : ArithmeticActionCondition_2 D.L D.y₀ γ) : D.castGt (idealIdentity ℂ γ) (c.pt v) *
    (LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (arithmeticAction γ (c.pt v))) v).toLinearMap).det = 1 := by
  obtain ⟨m1, prodEqMul, -⟩ := c.bij.2 _ (arithmeticActionMembership g (c.bij.1 v h).1)
  have e1 := (HasFDerivAt.comp (g := c.pt) (f := fun v => c.cd (arithmeticAction γ (c.pt v))) v
    (c.analyticAtGtPolynomial.1 _ m1).differentiableAt.hasFDerivAt
    ((c.differentiableAtGtTop γ g v h).differentiableAt.hasFDerivAt.restrictScalars ℝ)).unique
      (((LinearMap.toContinuousLinearMap (idealIdentity ℝ γ).mulVecLin).hasFDerivAt.comp v
        (c.analyticAtGtPolynomial.1 v h).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
          ((c.op.1.eventually_mem h).mono fun x hx => (c.bij.2 _ (arithmeticActionMembership g (c.bij.1 x hx).1)).2.1))
  generalize hA : LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (arithmeticAction γ (c.pt v))) v).toLinearMap = A
  have e2 : ∀ w, fderiv ℝ c.pt (c.cd (arithmeticAction γ (c.pt v))) (A *ᵥ w) = idealIdentity ℝ γ *ᵥ fderiv ℝ c.pt v w := fun w => by
    rw [← hA, LinearMap.toMatrix'_mulVec]; exact congrArg (· w) e1
  have e3Impl : ∀ η w, D.ofRealIdentity_2 D.y₀ *ᵥ η = I • η →
      lamNeZero_2 D (idealIdentity ℂ γ *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (c.B *ᵥ A *ᵥ w) = lamNeZero_2 D η (c.B *ᵥ w) := fun η w e => by
    have f := fieldIdentity c hc ce h e
    have p := evalEqZero c hc ce m1 (u := idealIdentity ℂ γ *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (by
      rw [prodEqMul, Dt.ofRealIdentity_2, arithmeticAction, comapIdentityEqIdealIdentity, mulVec_mulVec, ← idealIdentityIdentity_3 g, ← mulVec_mulVec, ← mulVec_smul]
      exact congrArg _ f) (A *ᵥ w)
    have z : ad D.L ℂ (c.B *ᵥ v) *ᵥ c.B *ᵥ w = 0 := finsuppStrictBound (E := (D.ofRealIdentity_2 D.y₀).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) memOfValuationLeOne_2
      (expIdentity D.mem) (shift (mulVecMulVecMemEq c v)) (mulVecMulVecMemEq c w)
    have z' : ∀ x, lamNeZero_2 D (ad D.L ℂ (c.B *ᵥ v) *ᵥ x) (c.B *ᵥ w) = 0 := fun x => by
      rw [← neg_eq_zero, ← mulIdentityOneMulVecEq, z, map_zero]
    rw [e2, comapIdentityEqIdealIdentity, mulIdentity_136, idealIdentityIdentity_4 g, ← toBilin'_apply'] at p
    rw [← mul_left_cancel₀ I_ne_zero ((evalEqZero c hc ce h f w).symm.trans p)]
    simp only [Dt.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, z', smul_zero, add_zero]
  obtain ⟨F, hF, -⟩ := left c
  obtain ⟨G, hG⟩ : ∃ G, G = LinearMap.toMatrix' F * D.pm D.y₀ := ⟨_, rfl⟩
  have g1 : c.B * G = D.pm D.y₀ := ext_iff_mulVec.2 fun x => by
    obtain ⟨w, e⟩ := isUnitGtElim c hc ce x
    rw [hG, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← e, hF]
  have g2 : G * c.B = 1 := ext_iff_mulVec.2 fun x => by
    rw [hG, Matrix.mul_assoc, c.op.2.2.2.2, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, hF, one_mulVec]
  have d : (1 + c.B * ((A - 1) * G)).det = A.det := by
    rw [det_one_add_mul_comm, Matrix.mul_assoc, g2, mul_one, add_sub_cancel]
  have k : (D.natDegreeNeEval_2 D.y₀ * idealIdentity ℂ γ * D.e2 (c.B *ᵥ v) * D.natDegreeNeEval_2 D.y₀ + (1 - D.natDegreeNeEval_2 D.y₀))ᵀ * isKillingDistinct D.L ℂ *
      (1 + c.B * ((A - 1) * G)) = isKillingDistinct D.L ℂ := mvPolynomialIdentity_4 fun u x => by
    have b : ∀ s w, lamNeZero_2 D (D.natDegreeNeEval_2 D.y₀ *ᵥ s) (c.B *ᵥ w) = lamNeZero_2 D s (c.B *ᵥ w) := fun s w => by
      rw [← mapSmulMapSubEq, xIdentity_16 (mulVecMulVecMemEq c w)]
    have a := e3Impl _ (G *ᵥ x) (addIdentityMulVecNegEq D.mem u)
    rw [mulVec_mulVec x c.B, g1] at a
    rw [← mulIdentity_136, ← toBilin'_apply', Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, g1]
    change _ = lamNeZero_2 D u x
    simp only [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply, b, a, mapSmulMapSubEq, vIdentity_6 (addIdentityMulVecNegEq D.mem _)]
    ring
  have := congrArg det k
  rw [det_mul, det_mul, det_transpose, d, mul_right_comm] at this
  rw [Dt.castGt, submatrixEqMatrix c h]
  exact mul_right_cancel₀ (detNeZero D.mem) (this.trans (one_mul _).symm)

omit h c in
theorem analyticAtLeTrans (minpolyIdentity : CharZeroCardCondition) : SubringMatrixCondition := fun D c M k f hf => by
  obtain ⟨𝓗, h1, h2, -, h3⟩ := minpolyIdentity D c
  have m : ∀ i, (fun v => f i (c.pt v)) ∈ 𝓗 := fun i =>
    (h1 _).2 (powGtMem (hf i).1 fun y hy => congrArg (f i) (c.bij.2 y hy).2.1)
  have analyticAtGtPolynomial : ∀ i, AnalyticOnNhd ℂ (fun v => f i (c.pt v)) c.Ω := fun i => (h3 _).1 (hf i).1.1
  refine ⟨?_, fun γ hγ y hy => ?_⟩
  · let W : Matrix (Fin (c.N + 1)) (Fin (c.N + 1)) 𝓗 :=
      of fun i => Fin.cons ⟨_, m i⟩ fun p => ⟨_, h2 _ (m i) (Pi.single p 1)⟩
    refine powGtMem ((h1 _).1 W.det.2) fun y hy => Eq.trans (congrArg det (Matrix.ext fun i j => ?_))
      (RingHom.map_det ((Pi.evalRingHom _ (c.cd y)).comp 𝓗.val.toRingHom) W).symm
    exact Fin.cases (congrArg (f i) (c.bij.2 y hy).2.1.symm) (fun _ => rfl) j
  have g := canonicalHeightsMulNonneg hγ
  obtain ⟨v, h, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y := ⟨_, (c.bij.2 y hy).1, (c.bij.2 y hy).2.1⟩
  have evalFderiv : AnalyticAt ℂ (fun v => D.castGt (idealIdentity ℂ γ) (c.pt v) ^ k) v := by
    have a : AnalyticAtAnalyticAtFunSumCondition ℂ (fun v => ad D.L ℂ (c.B *ᵥ v)) v := .ad D.L (natDegreeNeEval c.B.mulVecLin v)
    refine ((((((AnalyticAtAnalyticAtFunSumCondition.const (D.natDegreeNeEval_2 D.y₀ * idealIdentity ℂ γ)).mul (((AnalyticAtAnalyticAtFunSumCondition.const 1).add a).add (a.sNeMass.smul (2 : ℂ)⁻¹))).mul
      (.const (D.natDegreeNeEval_2 D.y₀))).add (.const (1 - D.natDegreeNeEval_2 D.y₀))).det.congr
        ((c.op.1.eventually_mem h).mono fun x hx => ?_)).pow k :)
    beta_reduce
    rw [Dt.castGt, submatrixEqMatrix c hx, Dt.e2]
  have e := consEqSucc (x := fun i => f i (c.pt v)) (x' := fun i => f i (arithmeticAction γ (c.pt v)))
    (l := fun i => fderiv ℂ (fun v => f i (c.pt v)) v)
    (l' := fun i => fderiv ℂ (fun v => f i (c.pt v)) (c.cd (arithmeticAction γ (c.pt v))))
    (μ := fderiv ℂ (fun v => D.castGt (idealIdentity ℂ γ) (c.pt v) ^ k) v)
    (M := LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (arithmeticAction γ (c.pt v))) v).toLinearMap)
    (fun i => (hf i).2 γ hγ _ hy) fun i w => by
      rw [LinearMap.toMatrix'_mulVec]
      exact congrArg (· w) ((HasFDerivAt.comp (g := fun v => f i (c.pt v)) (f := fun v => c.cd (arithmeticAction γ (c.pt v))) v
        (analyticAtGtPolynomial i _ (c.bij.2 _ (arithmeticActionMembership g hy)).1).differentiableAt.hasFDerivAt
        (c.differentiableAtGtTop γ g v h).differentiableAt.hasFDerivAt).unique
          ((evalFderiv.differentiableAt.hasFDerivAt.mul (analyticAtGtPolynomial i v h).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
            ((c.op.1.eventually_mem h).mono fun x hx => (congrArg (f i) (c.bij.2 _ (arithmeticActionMembership g (c.bij.1 x hx).1)).2.1).trans
              ((hf i).2 γ hγ _ (c.bij.1 x hx).1))))
  have j := arithmeticEqMvPolynomial c hc ce h g
  beta_reduce
  rw [(c.bij.1 v h).2, pow_succ', mul_comm (c.N + 1), pow_mul, mul_assoc]
  exact ((congrArg _ e.symm).trans ((mul_left_comm _ _ _).trans ((congrArg _ j).trans (mul_one _)))).symm

end PureShimura.MonodromyFramework.ExistsGtDetOneAddMulCommTheory
