import P.IntegralShimuraModels.AutomorphicGradedModel.DomSubgroup
import P.PureShimuraVarieties.HermitianSymmetricDomains.BoundedDegreeRename

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.AutomorphicModel.G
open Matrix Complex Filter Topology PureShimura.AutomorphicForms PureShimura.AutomorphicForms.P PureShimura.AdelicGaloisAction.Ab
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open PureShimura.MonodromyFramework.ExistsGtDetOneAddMulCommTheory (detEqFromCols detEqMatrix_3)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)

def ddImpl {a b : ℕ} {R : Type} [CommRing R] (M : Matrix (Fin a) (Fin b) R) : R := if h : b = a then (M.submatrix (Fin.cast h) id).det else 0
theorem detIdentity_31 {a : ℕ} (M : FlipCondition a ℂ) : ddImpl M = M.det := dif_pos rfl
theorem mulEqEval_4 {a b c : ℕ} (h : a = b) (h' : b = c) (M : Matrix (Fin a) (Fin b) ℂ) (N : Matrix (Fin b) (Fin c) ℂ) :
    ddImpl (M * N) = ddImpl M * ddImpl N := by subst h h'; simp only [detIdentity_31, det_mul]
theorem consIdentity_7 {a b : ℕ} (e : b + 1 = a + 1) (x : Fin (a + 1) → ℂ) (P : Fin (a + 1) → Fin b → ℂ) (M : Matrix (Fin b) (Fin a) ℂ) :
    (of fun i => Fin.cons (x i) (P i ᵥ* M) : FlipCondition (a + 1) ℂ).det =
      (of fun i => Fin.cons (x (Fin.cast e i)) (P (Fin.cast e i)) : FlipCondition (b + 1) ℂ).det * ddImpl M := by
  obtain rfl := Nat.succ.inj e
  rw [detIdentity_31, ← one_mul M.det, ← detEqMatrix_3 1 0, ← det_mul]
  exact congrArg det (Matrix.ext fun i => Fin.cases (by simp [detEqFromCols, Matrix.mul_apply, Fin.sum_univ_succ]) fun p => by
    simp [detEqFromCols, Matrix.mul_apply, Fin.sum_univ_succ, vecMul, dotProduct])
theorem logHeightLeFinrank_2 {a b : ℕ} {M : Matrix (Fin a) (Fin b) ℂ} {N : Matrix (Fin b) (Fin a) ℂ} (h : M * N = 1) : a ≤ b := by
  simpa [h] using (rank_mul_le_left M N).trans M.rank_le_width
variable {D D' E : Dt} (c : MatrixIsOpenConvexIsConnectedData D) (c' : MatrixIsOpenConvexIsConnectedData D') (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {y : MatrixMvPolynomialCondition D.n ℝ}
theorem mulIdentity_6 (β : Matrix (Fin E.n) (Fin D'.n) ℚ) : algebraicIndependentEqZero (β * α) y = algebraicIndependentEqZero β (algebraicIndependentEqZero α y) :=
  (congrArg (· *ᵥ y) (L.mulIdentity_4 β α)).trans (mulVec_mulVec _ _ _).symm
theorem adjoinIff : algebraicIndependentEqZero (D' := D) 1 y = y := (congrArg (· *ᵥ y) L.matrixEqOne).trans (one_mulVec y)
theorem mvPowerSeriesIdentity_3 : D.Hom D 1 := ⟨by simp, fun _ h => (adjoinIff (D := D)).symm.subst (motive := (· ∈ D.X)) h⟩
def Jm (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (y : MatrixMvPolynomialCondition D.n ℝ) : Matrix (Fin c'.N) (Fin c.N) ℂ :=
  LinearMap.toMatrix' (fderiv ℂ (fun v => c'.cd (algebraicIndependentEqZero α (c.pt v))) (c.cd y)).toLinearMap
theorem linearMapIdentity_55 (c₁ : MatrixIsOpenConvexIsConnectedData D) {F : (Fin c.N → ℂ) →ₗ[ℂ] Fin c₁.N → ℂ} (e : ∀ v ∈ c.Ω, c₁.cd (c.pt v) = F v) (h : y ∈ D.X) :
    Jm c c₁ 1 y = LinearMap.toMatrix' F := congrArg (fun A => LinearMap.toMatrix' A.toLinearMap) (F.toContinuousLinearMap.hasFDerivAt.congr_of_eventuallyEq
      ((c.op.1.eventually_mem (c.bij.2 y h).1).mono fun v m => (congrArg _ adjoinIff).trans (e v m))).fderiv
theorem oneIdentity_167 (h : y ∈ D.X) : Jm c c 1 y = 1 := (linearMapIdentity_55 c c (F := .id) (fun v m => (c.bij.1 v m).2) h).trans LinearMap.toMatrix'_id
theorem mulVecLinBijEq (c₁ : MatrixIsOpenConvexIsConnectedData D) (h : y ∈ D.X) : Jm c c₁ 1 y = Jm c c₁ 1 D.y₀ := by
  obtain ⟨⟨F, -, f⟩, G, g, -⟩ := And.intro (MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.left c₁) (MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.left c)
  obtain ⟨T, e⟩ : ∃ T : (Fin c.N → ℂ) →ₗ[ℂ] _, ∀ v ∈ c.Ω, c₁.cd (c.pt v) = T v := ⟨F ∘ₗ c.B.mulVecLin, fun v m =>
    (f _ (c.bij.1 v m).1).symm.trans (congrArg F (MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.submatrixEqMatrix c m))⟩
  rw [linearMapIdentity_55 c c₁ e h, linearMapIdentity_55 c c₁ e mvPolynomialEqSum]
include hc ce
theorem hasFDerivAtGtMatrix (a : D.Hom D' α) {v : Fin c.N → ℂ} (h : v ∈ c.Ω) {G : Matrix (Fin c'.N) (Fin D'.n) ℂ}
    (e : G * (D'.pm (matrixInProof_4 α *ᵥ c.pt v) * c'.B) = 1) : HasFDerivAt (fun v => c'.cd (matrixInProof_4 α *ᵥ c.pt v))
      (LinearMap.toContinuousLinearMap (G * ((matrixInProof_4 α).map ofReal * (D.pm (c.pt v) * c.B))).mulVecLin) v := by
  have a1 : (matrixInProof_4 α).map ofReal * D.ofRealIdentity_2 (c.pt v) = D'.ofRealIdentity_2 (matrixInProof_4 α *ᵥ c.pt v) * (matrixInProof_4 α).map ofReal := by
    rw [Dt.ofRealIdentity_2, Dt.ofRealIdentity_2, L.comapIdentityEqOfRealHom, L.comapIdentityEqOfRealHom]
    exact (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) (L.matrixIdentity_14 a _)).trans (Matrix.map_mul (f := ofRealHom)))
  have a2 : (matrixInProof_4 α).map ofReal * D.pm (c.pt v) = D'.pm (matrixInProof_4 α *ᵥ c.pt v) * (matrixInProof_4 α).map ofReal := by
    simp only [Dt.pm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, sq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, a1, Matrix.mul_assoc, a1]
  have m : ∀ x ∈ c.Ω, matrixInProof_4 α *ᵥ c.pt x ∈ D'.X := fun x hx => a.2 _ (c.bij.1 x hx).1
  generalize matrixInProof_4 α = g at *
  obtain ⟨F, -, hF⟩ := MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.left c'
  have o := c.op.1.eventually_mem h
  have d1 := (LinearMap.toContinuousLinearMap g.mulVecLin).hasFDerivAt.comp v (c.analyticAtGtPolynomial.1 v h).differentiableAt.hasFDerivAt
  have d2 : DifferentiableAt ℝ (fun v => c'.cd (g *ᵥ c.pt v)) v :=
    (DifferentiableAt.comp (f := fun v => g *ᵥ c.pt v) v ((MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.natDegreeNeEval (F.restrictScalars ℝ) _).comp
      (MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.analyticAtGtSym_2 hc ce mvPolynomialEqSum (m v h))).differentiableAt d1.differentiableAt).congr_of_eventuallyEq
        (o.mono fun x hx => (hF _ (m x hx)).symm)
  obtain ⟨m1, prodEqMul, -⟩ := c'.bij.2 _ (m v h)
  have e1 := (HasFDerivAt.comp (g := c'.pt) (f := fun v => c'.cd (g *ᵥ c.pt v)) v
    (c'.analyticAtGtPolynomial.1 _ m1).differentiableAt.hasFDerivAt d2.hasFDerivAt).unique
      (d1.congr_of_eventuallyEq (o.mono fun x hx => (c'.bij.2 _ (m x hx)).2.1))
  refine hasFDerivAt_of_restrictScalars ℝ d2.hasFDerivAt (ContinuousLinearMap.ext fun w => ?_)
  have e2 : fderiv ℝ c'.pt (c'.cd (g *ᵥ c.pt v)) (fderiv ℝ (fun v => c'.cd (g *ᵥ c.pt v)) v w) = g *ᵥ fderiv ℝ c.pt v w :=
    congrArg (· w) e1
  have l := lam c' hc ce m1 (fderiv ℝ (fun v => c'.cd (g *ᵥ c.pt v)) v w)
  rw [e2, prodEqMul, L.comapIdentityEqOfReal, mulVec_mulVec, ← a2, ← mulVec_mulVec, lam c hc ce h, mulVec_smul] at l
  change (G * _) *ᵥ w = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, smul_right_injective _ I_ne_zero l, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc, e, one_mulVec]
theorem discrMemDifferentIdeal (a : D.Hom D' α) {v : Fin c.N → ℂ} (h : v ∈ c.Ω) : DifferentiableAt ℂ (fun v => c'.cd (algebraicIndependentEqZero α (c.pt v))) v :=
  let ⟨_, e, _⟩ := finrankIdentity c' hc ce (a.2 _ (c.bij.1 v h).1)
  (hasFDerivAtGtMatrix c c' hc ce a h e).differentiableAt
theorem differentialEqAevalAeval (a : D.Hom D' α) (h : y ∈ D.X) {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : MatrixMvPolynomialCondition D'.n ℝ → F}
    (d : DifferentiableAt ℂ (fun v => f (c'.pt v)) (c'.cd (algebraicIndependentEqZero α y))) : fderiv ℂ (fun v => f (algebraicIndependentEqZero α (c.pt v))) (c.cd y) =
      (fderiv ℂ (fun v => f (c'.pt v)) (c'.cd (algebraicIndependentEqZero α y))).comp (fderiv ℂ (fun v => c'.cd (algebraicIndependentEqZero α (c.pt v))) (c.cd y)) := by
  obtain ⟨m, e, -⟩ := c.bij.2 y h
  generalize c.cd y = v at m e
  subst e
  exact ((HasFDerivAt.comp v (f := fun v => c'.cd (algebraicIndependentEqZero α (c.pt v))) d.hasFDerivAt (discrMemDifferentIdeal c c' hc ce a m).hasFDerivAt).congr_of_eventuallyEq
    ((c.op.1.eventually_mem m).mono fun u k => congrArg f (c'.bij.2 _ (a.2 _ (c.bij.1 u k).1)).2.1.symm)).fderiv
theorem cIdentity_22 (c'' : MatrixIsOpenConvexIsConnectedData E) {β : Matrix (Fin E.n) (Fin D'.n) ℚ} (a : D.Hom D' α) (b : D'.Hom E β) (h : y ∈ D.X) :
    Jm c c'' (β * α) y = Jm c' c'' β (algebraicIndependentEqZero α y) * Jm c c' α y := by
  simp only [Jm, mulIdentity_6]
  rw [differentialEqAevalAeval c c' hc ce a h (f := fun x => c''.cd (algebraicIndependentEqZero β x)) (discrMemDifferentIdeal c' c'' hc ce b (c'.bij.2 _ (a.2 y h)).1)]
  exact LinearMap.toMatrix'_comp _ _
include c c' in
theorem bijMatrixMem (a : D.Hom D' α) {f : MatrixMvPolynomialCondition D'.n ℝ → ℂ} (m : f ∈ D'.castGtDet) : (fun y => f (algebraicIndependentEqZero α y)) ∈ D.castGtDet := by
  obtain ⟨o, C, k, b⟩ := m
  have mm := fun v (hvImpl : v ∈ c.Ω) => c'.bij.2 _ (a.2 _ (c.bij.1 v hvImpl).1)
  obtain ⟨A, p, e⟩ := (matrixInProof_4 α).mulVecLin.toContinuousLinearMap.bound
  refine ⟨(pullIff c).2 ((((pullIff c').1 o).comp (fun v m => (discrMemDifferentIdeal c c' hc ce a m).differentiableWithinAt) fun v hvImpl => (mm v hvImpl).1).congr
    fun v hvImpl => congrArg f (mm v hvImpl).2.1.symm), |C| * (1 + A) ^ k, k, fun y hy => (b (algebraicIndependentEqZero α y) (a.2 y hy)).trans ?_⟩
  have : ‖algebraicIndependentEqZero α y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity) (abs_nonneg C)
theorem subalgebraMembership_20 (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) (a : D.Hom D' α) (q p) : (fun y => Jm c c' α y q p) ∈ subalgebraInProof_6 D := by
  obtain ⟨⟨H, h1, h2, -⟩, H', h1Impl, -, h3, -⟩ := And.intro (minpolyIdentity D c) (minpolyIdentity D' c')
  exact powGtMem ((h1 _).1 (h2 (fun v => c'.cd (algebraicIndependentEqZero α (c.pt v)) q) ((h1 _).2
    (powGtMem (bijMatrixMem c c' hc ce a ((h1Impl _).1 (h3 q))) fun y h => by rw [(c.bij.2 y h).2.1])) (Pi.single p 1))) fun y h =>
      (DFunLike.congr_fun (fderiv_apply (discrMemDifferentIdeal c c' hc ce a (c.bij.2 y h).1) q) _).symm
theorem subalgebraMembership_34 (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) (a : D.Hom D' α) : (fun y => ddImpl (Jm c c' α y)) ∈ subalgebraInProof_6 D := by
  simp only [ddImpl]
  split_ifs with e
  · simp only [det_apply']
    exact sumIdentity_5 _ fun σ => (subalgebraInProof_6 D).smul_mem (x := fun y => ∏ i, Jm c c' α y (Fin.cast e (σ i)) i)
      (Finset.prod_fn Finset.univ (fun i y => Jm c c' α y (Fin.cast e (σ i)) i) ▸ prod_mem fun i _ => subalgebraMembership_20 c c' hc ce minpolyIdentity a _ i) _
  exact zero_mem _
theorem castGtEqOne_5 {g : FlipCondition D.n ℚ} (a : D.subsemiringDep D g) (h : y ∈ D.X) : D.castGt (idealEqFinrank g) y * ddImpl (Jm c c g y) = 1 := by
  obtain ⟨m, e, -⟩ := c.bij.2 y h
  obtain ⟨G, g1, g2⟩ := finrankIdentity c hc ce (a.2.2.2 y h)
  rw [detIdentity_31, show Jm c c g y = G * ((matrixInProof_4 g).map ofReal * (D.pm (c.pt (c.cd y)) * c.B)) from (congrArg (fun A => LinearMap.toMatrix'
    A.toLinearMap) (hasFDerivAtGtMatrix c c hc ce a.2.2 m (e.symm ▸ g1)).fderiv).trans (LinearMap.toMatrix'_toLin' _), e,
    show idealEqFinrank g = (matrixInProof_4 g).map ofReal from Matrix.ext fun _ _ => (ofReal_ratCast _).symm]
  refine HeckeWronskians.P.arithmeticEqMvPolynomial c hc ce (HeckeWronskians.P.aevalMemSubmodule a) h ((Matrix.mul_assoc _ _ _).symm.trans ((congrArg (· * _) g2).trans ?_))
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact congrArg (· * _) ((congrArg (· * _) (ofRealIdentity_15 (HeckeWronskians.P.aevalMemSubmodule a).1 y).symm).trans ((Matrix.mul_assoc _ _ _).trans (congrArg _
    (Matrix.mulVec_injective (funext fun x => (mulVec_mulVec _ _ _).symm.trans (algOfRealEq h x))))))

theorem pullIdentity (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) : CharZeroIsAlgClosedCondition_3 := fun D D' d α ⟨_, a, β, b, e1, e2, _⟩ => by
  classical
  choose ch _ using addBound_2
  have i : ∀ {D D' : Dt} {α β}, D.Hom D' α → D'.Hom D β → β * α = 1 → ∀ (c : MatrixIsOpenConvexIsConnectedData D) (c' : MatrixIsOpenConvexIsConnectedData D'), ∀ y ∈ D.X,
      Jm c' c β (algebraicIndependentEqZero α y) * Jm c c' α y = 1 := fun a b e c c' y h => by rw [← cIdentity_22 c c' hc ce c a b h, e, oneIdentity_167 c h]
  have n : ∀ (c : MatrixIsOpenConvexIsConnectedData D) (c' : MatrixIsOpenConvexIsConnectedData D'), c.N = c'.N := fun c c' => (logHeightLeFinrank_2 (i a b e1 c c' _ mvPolynomialEqSum)).antisymm (logHeightLeFinrank_2 (i b a e2 c' c _ mvPolynomialEqSum))
  have u : ∀ (c : MatrixIsOpenConvexIsConnectedData D) (c' : MatrixIsOpenConvexIsConnectedData D'), ∀ y ∈ D.X, ddImpl (Jm c' c β (algebraicIndependentEqZero α y)) * ddImpl (Jm c c' α y) = 1 := fun c c' y h => by
    rw [← mulEqEval_4 (n c c') (n c c').symm, i a b e1 c c' y h, detIdentity_31, det_one]
  have z := fun y h => right_ne_zero_of_mul_eq_one (u (ch D) (ch D') y h)
  refine ⟨fun y => if y ∈ D.X then (ddImpl (Jm (ch D) (ch D') α y))⁻¹ else 1, powGtMem (bijMatrixMem (ch D) (ch D') hc ce a
    (subalgebraMembership_34 _ _ hc ce minpolyIdentity b)) fun y h => (if_pos h).trans (eq_inv_of_mul_eq_one_left (u _ _ y h)).symm, powGtMem
      (subalgebraMembership_34 _ _ hc ce minpolyIdentity a) fun y h => (congrArg _ (if_pos h)).trans (inv_inv _), fun y h => (if_pos h).trans_ne
        (inv_ne_zero (z y h)), ?_, fun f => bijMatrixMem (ch D) (ch D') hc ce a, fun g g' p p' e y h => ?_, fun c c' => ?_⟩
  · rintro rfl rfl
    exact funext fun y => ite_eq_right_iff.2 fun h => by rw [oneIdentity_167 _ h, detIdentity_31, det_one, inv_one]
  · have := (cIdentity_22 _ (ch D) hc ce (ch D') p.2.2 a h).symm.trans (e ▸ cIdentity_22 (ch D) (ch D') hc ce (ch D') a p'.2.2 h)
    replace this := (mulEqEval_4 (n _ _).symm rfl _ _).symm.trans ((congrArg ddImpl this).trans (mulEqEval_4 rfl (n _ _).symm _ _))
    beta_reduce
    rw [if_pos h, if_pos (show algebraicIndependentEqZero g y ∈ D.X from p.2.2.2 y h), eq_inv_of_mul_eq_one_left (castGtEqOne_5 (ch D) hc ce p h),
      eq_inv_of_mul_eq_one_left (castGtEqOne_5 (y := algebraicIndependentEqZero α y) (ch D') hc ce p' (a.2 y h)), ← mul_inv, ← mul_inv, this]
  have k : ∀ y ∈ D.X, ddImpl (Jm c c' α y) = ddImpl (Jm (ch D') c' 1 D'.y₀) * ddImpl (Jm c (ch D) 1 D.y₀) * ddImpl (Jm (ch D) (ch D') α y) := fun y h => by
    have := cIdentity_22 c (ch D) hc ce (ch D') mvPowerSeriesIdentity_3 a h
    rw [Matrix.mul_one, adjoinIff, mulVecLinBijEq c _ h] at this
    rw [mul_right_comm, mul_assoc, ← mulEqEval_4 (n _ _).symm ((n _ c').trans (n c c').symm), ← this, ← mulVecLinBijEq _ c' (a.2 y h),
      ← mulEqEval_4 ((n c c').symm.trans (n c _)) (n c _).symm]
    exact congrArg ddImpl ((congrArg (Jm c c' · y) α.one_mul.symm).trans (cIdentity_22 c _ hc ce c' a mvPowerSeriesIdentity_3 h))
  refine ⟨congrArg (· + 1) (n c c').symm, _, left_ne_zero_of_mul ((k _ mvPolynomialEqSum).symm.trans_ne (right_ne_zero_of_mul_eq_one
    (u c c' _ mvPolynomialEqSum))), fun f m y h => ?_⟩
  beta_reduce
  rw [if_pos h, mul_inv_eq_iff_eq_mul₀ (z y h), mul_right_comm, ← k y h, mul_comm]
  refine .trans (congrArg det (congrArg of (funext fun i => congrArg _ (funext fun p => ?_)))) (consIdentity_7 _ (fun i => f i (algebraicIndependentEqZero α y))
    (fun i p => fderiv ℂ (fun v => f i (c'.pt v)) (c'.cd (algebraicIndependentEqZero α y)) (Pi.single p 1)) _)
  rw [differentialEqAevalAeval c c' hc ce a h (((pullIff c').1 (m i).1).differentiableAt (c'.op.1.mem_nhds (c'.bij.2 _ (a.2 y h)).1)),
    ContinuousLinearMap.comp_apply, pi_eq_sum_univ' (fderiv ℂ _ (c.cd y) _), map_sum]
  exact Finset.sum_congr rfl fun q _ => (map_smul _ _ _).trans (mul_comm _ _)

end PureShimura.AutomorphicModel.G
