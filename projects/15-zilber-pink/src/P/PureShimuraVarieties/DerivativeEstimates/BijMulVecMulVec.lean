import P.PureShimuraVarieties.GeneralPosition.YU
import P.PureShimuraVarieties.DerivativeEstimates.BijDifferentiableOn
import P.PureShimuraVarieties.DerivativeEstimates.LamNeZero
import P.PureShimuraVarieties.HermitianSymmetricDomains.InjMatrix

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdelicGaloisAction.Ab
open Matrix Complex Filter Topology SymplecticEmbeddingZilberPink.B PureShimura.AutomorphicForms PureShimura.AutomorphicForms.P
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
variable {D : Dt} (c : MatrixIsOpenConvexIsConnectedData D) (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) {y : MatrixMvPolynomialCondition D.n ℝ} {g : FlipCondition D.n ℝ} {v : Fin c.N → ℂ}

theorem algOfRealEq (h : y ∈ D.X) (x : MatrixMvPolynomialCondition D.n ℂ) : D.pm y *ᵥ D.pm y *ᵥ x = D.pm y *ᵥ x := MonodromyFramework.AlgImpl.xIdentity_16 (MonodromyFramework.AlgImpl.mulVecSmulMulVecSubEq (mvPolynomialEqAeval h) x)
theorem ofRealIdentity_22 (a : N.IsUnitCondition D g) (y : MatrixMvPolynomialCondition D.n ℝ) : g.map ofReal * D.ofRealIdentity_2 y = D.ofRealIdentity_2 (g *ᵥ y) * g.map ofReal := by
  have := congrArg ofRealHom.mapMatrix (a.2 y)
  rw [map_mul, map_mul] at this
  rw [Dt.ofRealIdentity_2, Dt.ofRealIdentity_2, L.comapIdentityEqOfRealHom, L.comapIdentityEqOfRealHom]
  exact this
theorem ofRealInProof_3 (a : N.IsUnitCondition D g) : N.IsUnitCondition D (g.map ofReal) :=
  ⟨(isUnit_iff_isUnit_det _).1 (((isUnit_iff_isUnit_det g).2 a.1).map ofRealHom.mapMatrix), fun x => by
    rw [MonodromyFramework.AlgImpl.xEqComapIdentity x, mulVec_add, mulVec_smul, ← L.comapIdentityEqOfReal, ← L.comapIdentityEqOfReal, matrixIdentity_13, matrixIdentity_13, map_add, map_add, map_smul, map_smul,
      mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg₂ (· + I • ·) (ofRealIdentity_22 a _) (ofRealIdentity_22 a _)⟩
theorem ofRealIdentity_15 (a : N.IsUnitCondition D g) (y : MatrixMvPolynomialCondition D.n ℝ) : g.map ofReal * D.pm y = D.pm (g *ᵥ y) * g.map ofReal := by
  simp only [Dt.pm, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, ofRealIdentity_22 a, (SemiconjBy.pow_right (ofRealIdentity_22 a y) 2).eq]
theorem idealIdentityCast_2 (R : Type) [Field R] [CharZero R] {α : FlipCondition D.n ℚ} {γ δ : memPts D.n} (e : algebraMapIffMul δ * α = α * algebraMapIffMul γ) :
    idealIdentity R δ * α.map (Rat.cast : ℚ → R) = α.map (Rat.cast : ℚ → R) * idealIdentity R γ := by
  have k : ∀ γ : memPts D.n, (Rat.castHom R).mapMatrix (algebraMapIffMul γ) = idealIdentity R γ := fun γ => Matrix.ext fun i j => Rat.cast_intCast _
  have := congrArg (Rat.castHom R).mapMatrix e
  rw [map_mul, map_mul, k, k] at this
  exact this

include hc ce
theorem finrankIdentity (h : y ∈ D.X) : ∃ G : Matrix (Fin c.N) (Fin D.n) ℂ, G * (D.pm y * c.B) = 1 ∧ D.pm y * c.B * G = D.pm y := by
  obtain ⟨F, hF⟩ := (D.pm y * c.B).mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun w e =>
    c.op.2.2.2.1 ((MonodromyFramework.AlgImpl.trans hc ce mvPolynomialEqSum h (MonodromyFramework.ExistsGtDetOneAddMulCommTheory.mulVecMulVecMemEq c w) ((mulVec_mulVec _ _ _).trans e)).trans (mulVec_zero _).symm))
  have e : ∀ w, F (D.pm y *ᵥ c.B *ᵥ w) = w := fun w => by rw [mulVec_mulVec]; exact LinearMap.congr_fun hF w
  refine ⟨LinearMap.toMatrix' F * D.pm y, ext_iff_mulVec.2 fun w => ?_, ext_iff_mulVec.2 fun x => ?_⟩
  · simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, algOfRealEq h, e, one_mulVec]
  · obtain ⟨z, hz⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (MonodromyFramework.AlgImpl.matrixNeZero_3 hc ce mvPolynomialEqSum h).isUnit) x
    obtain ⟨w, a⟩ := MonodromyFramework.ExistsGtDetOneAddMulCommTheory.isUnitGtElim c hc ce z
    have : D.pm y *ᵥ x = D.pm y *ᵥ c.B *ᵥ w := by
      rw [← hz]
      simp only [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_sub, algOfRealEq h, a, sub_self, add_zero]
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, this, e]

theorem lam (h : v ∈ c.Ω) (w : Fin c.N → ℂ) :
    D.pm (c.pt v) *ᵥ comapIdentity (fderiv ℝ c.pt v w) = I • D.pm (c.pt v) *ᵥ c.B *ᵥ w := by
  refine mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnitDet_3 (D := D))) (dotProduct_eq _ _ fun u => ?_)
  rw [dotProduct_comm, dotProduct_comm _ u, ← toBilin'_apply', ← toBilin'_apply']
  change MonodromyFramework.ExistsGtDetOneAddMulCommTheory.lamNeZero_2 D _ _ = MonodromyFramework.ExistsGtDetOneAddMulCommTheory.lamNeZero_2 D _ _
  rw [map_smul, MonodromyFramework.ExistsGtDetOneAddMulCommTheory.mapSmulMapSubEq, MonodromyFramework.ExistsGtDetOneAddMulCommTheory.mapSmulMapSubEq, MonodromyFramework.ExistsGtDetOneAddMulCommTheory.evalEqZero c hc ce h (MonodromyFramework.AlgImpl.addIdentityMulVecNegEq (mvPolynomialEqAeval (c.bij.1 v h).1) u), smul_eq_mul]

theorem aevalEqPolynomial (a : StarCastGtCondition D g) (h : v ∈ c.Ω) {G : Matrix (Fin c.N) (Fin D.n) ℂ} (e : G * (D.pm (g *ᵥ c.pt v) * c.B) = 1) :
    HasFDerivAt (fun v => c.cd (g *ᵥ c.pt v))
      (LinearMap.toContinuousLinearMap (G * (g.map ofReal * (D.pm (c.pt v) * c.B))).mulVecLin) v := by
  obtain ⟨F, -, hF⟩ := MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.left c
  have m := fun x (hx : x ∈ c.Ω) => a.2 _ (c.bij.1 x hx).1
  have o := c.op.1.eventually_mem h
  have d1 := (LinearMap.toContinuousLinearMap g.mulVecLin).hasFDerivAt.comp v (c.analyticAtGtPolynomial.1 v h).differentiableAt.hasFDerivAt
  have d2 : DifferentiableAt ℝ (fun v => c.cd (g *ᵥ c.pt v)) v :=
    (DifferentiableAt.comp (f := fun v => g *ᵥ c.pt v) v ((MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.natDegreeNeEval (F.restrictScalars ℝ) _).comp
      (MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.analyticAtGtSym_2 hc ce mvPolynomialEqSum (m v h))).differentiableAt d1.differentiableAt).congr_of_eventuallyEq
        (o.mono fun x hx => (hF _ (m x hx)).symm)
  obtain ⟨m1, prodEqMul, -⟩ := c.bij.2 _ (m v h)
  have e1 := (HasFDerivAt.comp (g := c.pt) (f := fun v => c.cd (g *ᵥ c.pt v)) v
    (c.analyticAtGtPolynomial.1 _ m1).differentiableAt.hasFDerivAt d2.hasFDerivAt).unique
      (d1.congr_of_eventuallyEq (o.mono fun x hx => (c.bij.2 _ (m x hx)).2.1))
  refine hasFDerivAt_of_restrictScalars ℝ d2.hasFDerivAt (ContinuousLinearMap.ext fun w => ?_)
  have e2 : fderiv ℝ c.pt (c.cd (g *ᵥ c.pt v)) (fderiv ℝ (fun v => c.cd (g *ᵥ c.pt v)) v w) = g *ᵥ fderiv ℝ c.pt v w :=
    congrArg (· w) e1
  have l := lam c hc ce m1 (fderiv ℝ (fun v => c.cd (g *ᵥ c.pt v)) v w)
  rw [e2, prodEqMul, L.comapIdentityEqOfReal, mulVec_mulVec, ← ofRealIdentity_15 a.1, ← mulVec_mulVec, lam c hc ce h, mulVec_smul] at l
  change (G * _) *ᵥ w = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, smul_right_injective _ I_ne_zero l, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc, e, one_mulVec]

theorem aevalDistinct (a : StarCastGtCondition D g) : DifferentiableOn ℂ (fun v => c.cd (g *ᵥ c.pt v)) c.Ω := fun v h =>
  let ⟨_, e, _⟩ := finrankIdentity c hc ce (a.2 _ (c.bij.1 v h).1)
  (aevalEqPolynomial c hc ce a h e).differentiableAt.differentiableWithinAt

include c in
theorem bijMulVecLinMem (h : StarCastGtCondition D g) {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} (m : f ∈ D.castGtDet) : (fun y => f (g *ᵥ y)) ∈ D.castGtDet := by
  obtain ⟨a, C, k, b⟩ := m
  have mm := fun v (hvImpl : v ∈ c.Ω) => c.bij.2 _ (h.2 _ (c.bij.1 v hvImpl).1)
  obtain ⟨A, p, e⟩ := g.mulVecLin.toContinuousLinearMap.bound
  refine ⟨(pullIff c).2 ((((pullIff c).1 a).comp (aevalDistinct c hc ce h) fun v hvImpl => (mm v hvImpl).1).congr
    fun v hvImpl => congrArg f (mm v hvImpl).2.1.symm), |C| * (1 + A) ^ k, k, fun y hy => (b _ (h.2 y hy)).trans ?_⟩
  have : ‖g *ᵥ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg C)

theorem idealInProof (cn : BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) (cm : SubsemiringDepMatrixCondition_4) : SL := fun D α h => by
  have a : StarCastGtCondition D (matrixInProof_4 α) := ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (L.bijectiveSubsetMatrix h).1.1),
    L.matrixIdentity_14 h.2.2⟩, h.2.2.2⟩
  have q : (matrixInProof_4 α).map ofReal = α.map (Rat.cast : ℚ → ℂ) := Matrix.ext fun i j => ofReal_ratCast _
  have u := ofRealInProof_3 a.1
  have z := fun y hy => (cn D).1 _ u y hy _ (((cn D).2.1 _ a).2 y hy)
  rw [q] at u z
  refine ⟨fun M p => ?_, fun c y hy => ⟨(z y hy).1, AnalyticAt.pi fun p => ?_, fun e => ?_⟩⟩
  · obtain ⟨c, -⟩ := addBound_2 D
    obtain ⟨M', p', -, b⟩ := (cm D D α h).2 M p
    refine ⟨M', p', fun k f m => ⟨powGtMem (bijMulVecLinMem c hc ce a ((subalgebraInProof_6 D).mul_mem m.1 ((subalgebraInProof_6 D).pow_mem
      (castGtMembership cn (α.map (Rat.cast : ℚ → ℂ))⁻¹) k))) fun y hy => ?_, fun γ i y hy => ?_⟩⟩
    · have e := (z y hy).2.1 (α.map (Rat.cast : ℚ → ℂ))⁻¹
      rw [nonsing_inv_mul _ u.1, castGtEqOne cn hy] at e
      beta_reduce
      rw [div_eq_mul_inv, ← inv_pow, ← eq_inv_of_mul_eq_one_left e.symm]; rfl
    · obtain ⟨δ, i', e⟩ := b γ i
      have e1 := (z y hy).2.1 (adjoinEqA D δ)
      have e2 : matrixInProof_4 α *ᵥ arithmeticAction γ y = arithmeticAction δ (matrixInProof_4 α *ᵥ y) :=
        (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ y) (idealIdentityCast_2 ℝ e).symm).trans (mulVec_mulVec _ _ _).symm)
      rw [show adjoinEqA D δ * _ = _ * adjoinEqA D γ from idealIdentityCast_2 ℂ e, (valuationSubringValuation cn (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg i) hy).2.1] at e1
      beta_reduce
      rw [e2, m.2 δ i' _ (a.2 y hy), ← adjoinEqA, ← adjoinEqA, ← mul_div_assoc, div_eq_div_iff
        (pow_ne_zero _ (z _ (arithmeticActionMembership (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg i) hy)).1) (pow_ne_zero _ (z y hy).1), mul_right_comm, ← mul_pow, ← e1,
        mul_pow]
      ring
  · obtain ⟨-, -, -, -, m⟩ := minpolyIdentity D c
    exact (m fun y => c.cd (matrixInProof_4 α *ᵥ y) p).1 ((pullIff c).2 (differentiableOn_pi.1 (aevalDistinct c hc ce a) p)) _ (c.bij.2 y hy).1
  · obtain ⟨m1, prodEqMul, -⟩ := c.bij.2 y hy
    obtain ⟨G, g1, g2⟩ := finrankIdentity c hc ce hy
    rw [(aevalEqPolynomial c hc ce a m1 (G := G) (by rw [prodEqMul, e, g1])).fderiv, prodEqMul, q]
    exact Eq.trans (b := (G * (α.map (Rat.cast : ℚ → ℂ) * (D.pm y * c.B))).trace)
      (Finset.sum_congr rfl fun p _ => congrFun (mulVec_single_one _ p) p)
      ((trace_mul_comm _ _).trans (by rw [Matrix.mul_assoc, g2]))

end PureShimura.AdelicGaloisAction.Ab
