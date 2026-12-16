import P.PureShimuraVarieties.GaloisActionOnPoints.ArithmeticAction
import P.PureShimuraVarieties.GaloisActionOnPoints.EqOfNhdsAnalyticAt

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.UnivMemAnalyticAtTheory
open Matrix Complex Filter Topology
open PureShimura.N (IsUnitCondition ComapIdentitySubmoduleCondition SubfieldCountableCondition EqvSymCondition)
open PureShimura.N.AddEqOfEqSubTransposePowTheory (submonoidInProof_3 ElimSubmonoidCondition subalgebraInProof_14 subalgebraIffAnalyticAt mulAssocMulNonsingInvCancelLeft mulEqLie rootMultiplicityEqD)
open PureShimura.AutomorphicForms.P (mvPolynomialEqSum chartImpl E castGtIdentity SubgroupEquivSubmoduleCondition)
open PureShimura.MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory (natDegreeNeEval)
variable {D : Dt} {x y y' : MatrixMvPolynomialCondition D.n ℝ} {ξ η Z : MatrixMvPolynomialCondition D.n ℂ} {G : FlipCondition D.n ℂ} {f : DerivationMatrixCondition D} {k : ℕ} {φ : MatrixMvPolynomialCondition D.n ℂ → ℂ}

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {a b K P P' Q Q' g g' M : Matrix κ κ ℂ}
theorem triImpl (c : b * a = a * b) (h0 : b ^ 3 = 0) (h1 : (a + b) ^ 3 = 0) (h2 : (a - b) ^ 3 = 0) : a * (a * b) = 0 := by
  have c' : ∀ X, b * (a * X) = a * (b * X) := fun X => by rw [← mul_assoc, c, mul_assoc]
  simp only [pow_three, mul_add, add_mul, mul_sub, sub_mul, c, c'] at h0 h1 h2
  linear_combination (norm := module) (6 : ℂ)⁻¹ • h1 - (6 : ℂ)⁻¹ • h2 - (3 : ℂ)⁻¹ • h0
theorem evalIdentity_3 (u : K.det ≠ 0) (hP : Pᵀ * K = K * P') (hQ : Qᵀ * K = K * Q') (hg : gᵀ * K = K * g') :
    Q * (g * P) = g * P ↔ P' * g' * Q' = P' * g' := by
  have e1 : (g * P)ᵀ * K = K * (P' * g') := by rw [transpose_mul, mul_assoc, hg, ← mul_assoc, hP, mul_assoc]
  have e2 : (Q * (g * P))ᵀ * K = K * (P' * g' * Q') := by rw [transpose_mul, mul_assoc, hQ, ← mul_assoc, e1, mul_assoc]
  exact ⟨fun h => N.AddEqOfEqSubTransposePowTheory.xEqE u (by rw [← e2, ← e1, h]), fun h => transpose_injective (N.AddEqOfEqSubTransposePowTheory.gIdentity_4 u (by rw [e2, e1, h]))⟩
theorem castIdentity_8 (h : SubgroupEquivSubmoduleCondition P Q g) (k : P * (M * P) = M * P) : (Q * (g * M * g⁻¹)).trace = (P * M).trace := by
  have e : g * M * g⁻¹ * Q = g * P * (M * P) * g⁻¹ * Q := by
    rw [mul_assoc g P, k, mul_assoc _ g⁻¹, mul_assoc _ g⁻¹, ← mul_assoc g, mul_assoc _ P, h.b]
  rw [trace_mul_comm, e, trace_mul_comm, ← mul_assoc, ← mul_assoc Q, h.a, trace_mul_comm, mul_assoc g,
    nonsing_inv_mul_cancel_left _ _ h.u, k, trace_mul_comm]
end
theorem mulIdentity_319 (y : MatrixMvPolynomialCondition D.n ℝ) : (D.natDegreeNeEval_2 y)ᵀ * isKillingDistinct D.L ℂ = isKillingDistinct D.L ℂ * D.pm y := by
  have := congrArg transpose (N.AddEqOfEqSubTransposePowTheory.idealSpanEqMul_2 (comapIdentity y))
  rw [transpose_mul, transpose_mul, transpose_transpose, L.matrixCastEq] at this
  exact this.symm
theorem ArtinLSeriesCutOutInWeightCondition (hy : y ∈ D.X) (h : D.pm y *ᵥ Z = 0) : D.natDegreeNeEval_2 y * (ad D.L ℂ Z * D.natDegreeNeEval_2 y) = ad D.L ℂ Z * D.natDegreeNeEval_2 y :=
  (evalIdentity_3 (L.detNeZero D.mem) (mulIdentity_319 y) (mulIdentity_319 y) ((L.mulIdentity_13 Z).trans (mul_neg _ _).symm)).2 (by
    rw [mul_neg, neg_mul]
    exact congrArg _ (N.AddEqOfEqSubTransposePowTheory.idealSpanIdentity_26 (N.AddEqOfEqSubTransposePowTheory.expIdentity hy) h))
theorem mulIdentity_31 (σ : ℂ →+* ℂ) (a : IsUnitCondition D G) (m : SubgroupEquivSubmoduleCondition ((D.natDegreeNeEval_2 y).map σ) (D.natDegreeNeEval_2 y') G) :
    (D.pm y).map σ * G⁻¹ * D.pm y' = (D.pm y).map σ * G⁻¹ ∧ D.pm y' * G * (D.pm y).map σ = D.pm y' * G := by
  have s : (isKillingDistinct D.L ℂ).map σ = isKillingDistinct D.L ℂ := Matrix.ext fun _ _ => map_intCast σ _
  have p : ((D.natDegreeNeEval_2 y).map σ)ᵀ * isKillingDistinct D.L ℂ = isKillingDistinct D.L ℂ * (D.pm y).map σ := by
    rw [← s, ← Matrix.map_mul, ← mulIdentity_319, Matrix.map_mul]; rfl
  have u := mul_nonsing_inv _ a.1
  have k : ∀ g g' : FlipCondition D.n ℂ, IsUnitCondition D g → g * g' = 1 → gᵀ * isKillingDistinct D.L ℂ = isKillingDistinct D.L ℂ * g' := fun g g' a e =>
    ((congrArg (· * g') (N.AddEqOfEqSubTransposePowTheory.mulIdentity_149 a)).symm.trans (by rw [mul_assoc, e, mul_one])).symm
  exact ⟨(evalIdentity_3 (L.detNeZero D.mem) p (mulIdentity_319 y') (k _ _ a u)).1 m.a,
    (evalIdentity_3 (L.detNeZero D.mem) (mulIdentity_319 y') p (k _ _ (mulEqLie a u) (nonsing_inv_mul _ a.1))).1 m.b⟩
theorem sMemEval (σ : ℂ →+* ℂ) (hy : y ∈ D.X) (a : IsUnitCondition D G) (m : SubgroupEquivSubmoduleCondition ((D.natDegreeNeEval_2 y).map σ) (D.natDegreeNeEval_2 y') G) (Z : MatrixMvPolynomialCondition D.n ℂ) :
    (D.pm y *ᵥ Z = 0 ↔ D.pm y' *ᵥ G *ᵥ (σ ∘ Z) = 0) ∧
      (D.pm y *ᵥ Z = 0 → σ (D.natDegreeNeEval_2 y * ad D.L ℂ Z).trace = (D.natDegreeNeEval_2 y' * ad D.L ℂ (G *ᵥ (σ ∘ Z))).trace) := by
  obtain ⟨d1, d2⟩ := mulIdentity_31 σ a m
  refine ⟨⟨fun h => ?_, fun h => funext fun i => σ.injective ?_⟩, fun h => ?_⟩
  · rw [mulVec_mulVec, ← d2, ← mulVec_mulVec, ringHomMapMulVecEq, h]
    exact (congrArg _ (funext fun _ => map_zero σ)).trans (mulVec_zero _)
  · have := congrArg (· *ᵥ G *ᵥ (σ ∘ Z)) d1
    simp only [← mulVec_mulVec, h, mulVec_zero] at this
    rw [mulVec_mulVec _ G⁻¹, nonsing_inv_mul _ a.1, one_mulVec, ringHomMapMulVecEq] at this
    exact (congrFun this i).symm.trans (map_zero σ).symm
  · rw [← mul_nonsing_inv_cancel_right G (ad D.L ℂ (G *ᵥ _)) a.1, ← a.2, algebraMapIdentity_2,
      castIdentity_8 m (by rw [← Matrix.map_mul, ← Matrix.map_mul, ArtinLSeriesCutOutInWeightCondition hy h]), ← Matrix.map_mul]
    exact map_sum σ _ _
theorem isHomogeneousEqEval {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {u j : F → ℂ} {p : F} (hu : DifferentiableAt ℂ u p)
    (hj : DifferentiableAt ℂ j p) (n : j p ≠ 0) (W : F) :
    fderiv ℂ (fun q => u q / j q ^ k) p W = (fderiv ℂ u p W - k * (fderiv ℂ j p W / j p) * u p) / j p ^ k := by
  have := (hu.hasFDerivAt.mul (((hasDerivAt_pow k (j p)).inv (pow_ne_zero k n)).comp_hasFDerivAt p hj.hasFDerivAt)).fderiv
  refine (DFunLike.congr_fun this W).trans ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Function.comp, Pi.inv_apply]
  cases k
  · simp
  · rw [Nat.add_sub_cancel]
    field_simp
    ring

variable (D) in
def rankLeMinpoly : MatrixMvPolynomialCondition D.n ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
  (traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ (D.natDegreeNeEval_2 D.y₀) ∘ₗ L.matrixInProof_14 D.L ℂ)
variable (K : HasDerivAtCondition D)
def coeffGt : MatrixMvPolynomialCondition D.n ℂ →L[ℂ] Fin K.N → ℂ := LinearMap.toContinuousLinearMap K.A.mulVecLin
theorem submoduleIdentityEqvEq (z : ℂ × MatrixMvPolynomialCondition D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) :
    K.V z p = (p.1 * (z.1 - rankLeMinpoly D (D.e2 (-(K.B *ᵥ p.2)) *ᵥ z.2)), coeffGt K (D.e2 (-(K.B *ᵥ p.2)) *ᵥ z.2)) := rfl
theorem mulVecMulVecCoeffGtEq (v : Fin K.N → ℂ) : D.pm D.y₀ *ᵥ K.B *ᵥ v = K.B *ᵥ v := by rw [mulVec_mulVec, K.op.2.2.2.2]
theorem coeffGtIdentity_2 (Z : MatrixMvPolynomialCondition D.n ℂ) : K.B *ᵥ coeffGt K Z = D.pm D.y₀ *ᵥ Z := (mulVec_mulVec _ _ _).trans (by rw [K.differentiableOnIdentity.2])
theorem coeffGtEqV (v : Fin K.N → ℂ) : coeffGt K (K.B *ᵥ v) = v := (mulVec_mulVec v K.A K.B).trans (by rw [K.differentiableOnIdentity.1, one_mulVec])
theorem isLocalizationLift (h : D.pm D.y₀ *ᵥ Z = 0) : coeffGt K Z = 0 := by rw [← coeffGtEqV K (coeffGt K Z), coeffGtIdentity_2, h, map_zero]
theorem valuationSubringInProof_2 (h : D.pm D.y₀ *ᵥ ξ = ξ) : D.pm D.y₀ *ᵥ (-ξ) = -ξ := by rw [mulVec_neg, h]
omit K in
theorem isDiscreteValuationRingIdentity (h : D.pm D.y₀ *ᵥ ξ = ξ) (k : D.pm D.y₀ *ᵥ η = η) : ad D.L ℂ ξ *ᵥ η = 0 := by
  rw [← k, mulVec_mulVec]
  exact (congrArg (· *ᵥ η) (N.AddEqOfEqSubTransposePowTheory.idealSpanEqZero_2 (N.AddEqOfEqSubTransposePowTheory.expIdentity mvPolynomialEqSum) h)).trans (zero_mulVec _)
theorem analyticAtInProof_12 (z : ℂ × MatrixMvPolynomialCondition D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) : AnalyticAt ℂ (K.V z) p :=
  have b : AnalyticAt ℂ (fun q : ℂ × (Fin K.N → ℂ) => D.e2 (-(K.B *ᵥ q.2)) *ᵥ z.2) p :=
    subalgebraIffAnalyticAt.1 ((ElimSubmonoidCondition.e2 (subalgebraIffAnalyticAt.2 ((natDegreeNeEval K.B.mulVecLin _).comp analyticAt_snd)).existsCharZeroIsAlgClosed).valuationStrictBound (ElimSubmonoidCondition.const _))
  (analyticAt_fst.mul (analyticAt_const.sub (((rankLeMinpoly D).analyticAt _).comp b))).prod (((coeffGt K).analyticAt _).comp b)
theorem mulIdentity_237 (a : ℂ) (v : Fin K.N → ℂ) (p : ℂ × (Fin K.N → ℂ)) : K.V (a, K.B *ᵥ v) p = (p.1 * a, v) := by
  rw [submoduleIdentityEqvEq, mulVecMulVecExpIdentityEq (valuationSubringInProof_2 (mulVecMulVecCoeffGtEq K _)) (mulVecMulVecCoeffGtEq K _), coeffGtEqV, show rankLeMinpoly D (K.B *ᵥ v) = 0 from
    (congrArg trace (mulEqZero_22 (mulVecMulVecCoeffGtEq K v))).trans (trace_zero _ _), sub_zero]
theorem fderivIdentity_66 (z : ℂ × MatrixMvPolynomialCondition D.n ℂ) (s : ℂ) {v : Fin K.N → ℂ} (h : DifferentiableAt ℂ (fun v => f (K.pt v)) v) :
    natDegreeBound K.V z (K.hat k f) (s, v) = s ^ k * (k * z.1 * f (K.pt v) + (fderiv ℂ (fun v => f (K.pt v)) v
      (coeffGt K (D.e2 (-(K.B *ᵥ v)) *ᵥ z.2)) - k * rankLeMinpoly D (D.e2 (-(K.B *ᵥ v)) *ᵥ z.2) * f (K.pt v))) := by
  have := (((hasDerivAt_pow k s).comp_hasFDerivAt (s, v) (hasFDerivAt_fst (𝕜 := ℂ) (p := (s, v)))).mul
    (h.hasFDerivAt.comp (s, v) (hasFDerivAt_snd (𝕜 := ℂ) (p := (s, v))))).fderiv
  refine (DFunLike.congr_fun this _).trans ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Function.comp, submoduleIdentityEqvEq,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  cases k
  · simp
  · rw [Nat.add_sub_cancel]
    ring
theorem fderivIdentity_17 (hy : y ∈ D.X) (h : DifferentiableAt ℂ (fun v => f (K.pt v)) (K.cd y)) : K.derivationMvPolynomial k Z f y =
    fderiv ℂ (fun v => f (K.pt v)) (K.cd y) (coeffGt K (D.e2 (-(K.B *ᵥ K.cd y)) *ᵥ Z)) -
      k * rankLeMinpoly D (D.e2 (-(K.B *ᵥ K.cd y)) *ᵥ Z) * f y := by
  rw [HasDerivAtCondition.derivationMvPolynomial, fderivIdentity_66 K _ _ h, (K.bij.2 y hy).2.1]; simp
theorem tendstoInProof_6 (hy : y ∈ D.X) : Tendsto K.pt (𝓝 (K.cd y)) (𝓝[D.X] y) := tendsto_nhdsWithin_iff.2
  ⟨(K.analyticAtGtPolynomial.1 _ (K.bij.2 y hy).1).continuousAt.tendsto.mono_right (le_of_eq (congrArg 𝓝 (K.bij.2 y hy).2.1)),
    (K.op.1.eventually_mem (K.bij.2 y hy).1).mono fun v h => (K.bij.1 v h).1⟩
theorem InlCondition.mvPolynomialEqAeval (h : InlCondition φ f y) (hy : y ∈ D.X) : (fun v => f (K.pt v)) =ᶠ[𝓝 (K.cd y)] fun v => φ (K.B *ᵥ v) := by
  filter_upwards [(tendstoInProof_6 K hy).eventually h.2, K.op.1.eventually_mem (K.bij.2 y hy).1] with v a b
  rw [a, ← (K.bij.2 _ (K.bij.1 v b).1).2.2, (K.bij.1 v b).2]
theorem analyticAtIff_2 (hy : y ∈ D.X) : AnalyticAtCondition_2 D f y ↔ AnalyticAt ℂ (fun v => f (K.pt v)) (K.cd y) :=
  have e : ∀ x ∈ D.X, coeffGt K (D.co D.y₀ x) = K.cd x := fun x h => by rw [← (K.bij.2 x h).2.2, coeffGtEqV]
  ⟨fun ⟨_, h⟩ => (h.1.comp_of_eq (natDegreeNeEval K.B.mulVecLin _) (K.bij.2 y hy).2.2).congr (InlCondition.mvPolynomialEqAeval K h hy).symm,
    fun h => ⟨_, h.comp_of_eq ((coeffGt K).analyticAt _) (e y hy), eventually_nhdsWithin_of_forall fun x hx =>
      congrArg f ((congrArg K.pt (e x hx)).trans (K.bij.2 x hx).2.1).symm⟩⟩
theorem analyticAtInProof_3 (hy : y ∈ D.X) (h : AnalyticAtCondition_2 D f y) (s : ℂ) : AnalyticAt ℂ (K.hat k f) (s, K.cd y) :=
  (analyticAt_fst.pow k).mul (((analyticAtIff_2 K hy).1 h).comp_of_eq analyticAt_snd rfl)
theorem analyticAtConstCompOfEq (hy : y ∈ D.X) {s : ℂ} (n : s ≠ 0) (h : AnalyticAt ℂ (K.hat k f) (s, K.cd y)) : AnalyticAtCondition_2 D f y :=
  (analyticAtIff_2 K hy).2 ((analyticAt_const.mul (h.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)).congr
    (.of_forall fun v => inv_mul_cancel_left₀ (pow_ne_zero k n) (f (K.pt v))))
theorem addIdentity_324 (hy : y ∈ D.X) (h : AnalyticAtCondition_2 D f y) (s : ℂ) (z : ℂ × MatrixMvPolynomialCondition D.n ℂ) :
    natDegreeBound K.V z (K.hat k f) =ᶠ[𝓝 (s, K.cd y)] K.hat k ((k * z.1) • f + K.derivationMvPolynomial k z.2 f) := by
  filter_upwards [continuousAt_snd.tendsto.eventually (((analyticAtIff_2 K hy).1 h).eventually_analyticAt.and
    (K.op.1.eventually_mem (K.bij.2 y hy).1))] with q ⟨a, b⟩
  obtain ⟨m, e⟩ := K.bij.1 _ b
  rw [HasDerivAtCondition.hat, Pi.add_apply, fderivIdentity_17 K m (e.symm ▸ a.differentiableAt), e]
  exact fderivIdentity_66 K z q.1 a.differentiableAt
theorem starIdentity_12 : D.natDegreeNeEval_2 D.y₀ = K.B.map star * K.A.map star ∧ K.A.map star * K.B.map star = 1 := by
  refine ⟨Eq.trans ?_ ((congrArg (·.map (starRingEnd ℂ)) K.differentiableOnIdentity.2.symm).trans (Matrix.map_mul (f := starRingEnd ℂ))),
    (Matrix.map_mul (f := starRingEnd ℂ)).symm.trans
    ((congrArg (·.map (starRingEnd ℂ)) K.differentiableOnIdentity.1).trans (Matrix.map_one _ (map_zero _) (map_one _)))⟩
  rw [Dt.natDegreeNeEval_2, Dt.pm, N.AddEqOfEqSubTransposePowTheory.comapIdentityEqOfRealHom_2, show (ad D.L ℝ D.y₀).map ofReal ^ 2 = (ad D.L ℝ D.y₀ ^ 2).map ofReal from
    (map_pow ofRealHom.mapMatrix _ 2).symm]
  ext i j
  simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_sub, conj_I,
    conj_ofReal, map_inv₀, map_ofNat]
  ring
theorem castGtEqStar (G : FlipCondition D.n ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) : D.castGt G y = (K.A.map star * G * E D y * K.B.map star).det := by
  rw [Dt.castGt, (starIdentity_12 K).1, show ∀ (A : Matrix (Fin K.N) _ ℂ) (B : Matrix _ (Fin K.N) ℂ), B * A * G * E D y * (B * A) + (1 - B * A) =
    1 + B * ((A * G * E D y * B - 1) * A) from fun A B => by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, Matrix.one_mul]
      abel, det_one_add_mul_comm, Matrix.mul_assoc (_ - 1), (starIdentity_12 K).2, mul_one, add_sub_cancel]
theorem minpolyIdentityMem (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) (h : f ∈ D.castGtDet) : K.derivationMvPolynomial k Z f ∈ D.castGtDet := by
  obtain ⟨𝓗, m, d, c, a⟩ := minpolyIdentity D K.toMatrixIsOpenConvexIsConnectedData
  have cg : ∀ f f' : DerivationMatrixCondition D, f ∈ D.castGtDet → (∀ y ∈ D.X, f' y = f y) → f' ∈ D.castGtDet := fun f f' ⟨⟨φ, a, b⟩, C, k, c⟩ e =>
    ⟨⟨φ, a, fun y hy => (e y hy).trans (b y hy)⟩, C, k, fun y hy => e y hy ▸ c y hy⟩
  have F : (fun v => f (K.pt v)) ∈ 𝓗 := (m _).2 (cg _ _ h fun y hy => congrArg f (K.bij.2 y hy).2.1)
  have b : ElimSubmonoidCondition 𝓗 fun v => D.e2 (-(K.B *ᵥ v)) *ᵥ Z := (ElimSubmonoidCondition.e2 (ElimSubmonoidCondition.existsCharZeroIsAlgClosed (v := fun v => K.B *ᵥ v) fun i =>
    rootMultiplicityEqD (fun j => 𝓗.algebraMap_mem (K.B i j)) c)).valuationStrictBound (ElimSubmonoidCondition.const _)
  have l : ∀ (v : Fin K.N → ℂ), v = ∑ i, v i • Pi.single i (1 : ℂ) := fun v => by ext j; simp [Pi.single_apply]
  refine cg _ _ ((m _).1 (sub_mem (rootMultiplicityEqD (f := fun i v => coeffGt K (D.e2 (-(K.B *ᵥ v)) *ᵥ Z) i)
    (fun i => rootMultiplicityEqD (fun j => 𝓗.algebraMap_mem (K.A i j)) b) fun i => d _ F (Pi.single i 1)) (mul_mem (mul_mem
      (𝓗.algebraMap_mem k) (rootMultiplicityEqD b fun i => 𝓗.algebraMap_mem (rankLeMinpoly D (Pi.single i 1)))) F))) fun y hy => ?_
  rw [fderivIdentity_17 K hy ((a f).1 h.1 _ (K.bij.2 y hy).1).differentiableAt, l (coeffGt K _), map_sum, congrArg (rankLeMinpoly D) (linearIndependentMemSubmodule _), map_sum]
  simp [(K.bij.2 y hy).2.1]

variable (auImpl : SubfieldCountableCondition)
include auImpl
theorem aevalEqZero_2 (h : D.pm D.y₀ *ᵥ ξ = ξ) : ad D.L ℂ ξ ^ 3 = 0 := ((auImpl D).2.2 _ mvPolynomialEqSum).2.1 _ h
theorem fderivEqCoeffGt (z : ℂ × MatrixMvPolynomialCondition D.n ℂ) (p q : ℂ × (Fin K.N → ℂ)) {b : MatrixMvPolynomialCondition D.n ℂ} (hb : D.e2 (-(K.B *ᵥ p.2)) *ᵥ z.2 = b) :
    fderiv ℂ (K.V z) p q = (q.1 * (z.1 - rankLeMinpoly D b) + p.1 * rankLeMinpoly D (ad D.L ℂ (K.B *ᵥ q.2) *ᵥ b),
      -coeffGt K (ad D.L ℂ (K.B *ᵥ q.2) *ᵥ b)) := by
  have c : ad D.L ℂ (K.B *ᵥ q.2) * ad D.L ℂ (K.B *ᵥ p.2) = ad D.L ℂ (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) := by
    rw [← sub_eq_zero, ← L.mulIdentity_3, isDiscreteValuationRingIdentity (mulVecMulVecCoeffGtEq K _) (mulVecMulVecCoeffGtEq K _), L.valueEqZero]
  have t := triImpl c (aevalEqZero_2 auImpl (mulVecMulVecCoeffGtEq K _)) (by rw [← L.addIdentity_2, ← mulVec_add, aevalEqZero_2 auImpl (mulVecMulVecCoeffGtEq K _)])
    (by rw [← L.subIdentity, ← mulVec_sub, aevalEqZero_2 auImpl (mulVecMulVecCoeffGtEq K _)])
  obtain ⟨w, hw⟩ : ∃ w, ∀ s : ℂ, D.e2 (-(K.B *ᵥ (p.2 + s • q.2))) *ᵥ z.2 = b + s • (s • w - ad D.L ℂ (K.B *ᵥ q.2) *ᵥ b) := by
    refine ⟨((2 : ℂ)⁻¹ • ad D.L ℂ (K.B *ᵥ q.2) ^ 2) *ᵥ z.2, fun s => ?_⟩
    rw [← hb, mulVec_mulVec z.2, ← smul_mulVec, ← sub_mulVec, ← smul_mulVec, ← add_mulVec]
    congr 1
    simp only [Dt.e2, mulVec_add, mulVec_smul, L.matrixMapNegEq, L.addIdentity_2, L.matrixMapSmulEq, sq, mul_neg, neg_mul, neg_neg, mul_add, add_mul,
      mul_smul_comm, smul_mul_assoc, mul_one, c, AutomorphicForms.P.mulIdentity_62 c, mul_assoc, t]
    module
  generalize ad D.L ℂ (K.B *ᵥ q.2) *ᵥ b = r at hw ⊢
  refine (N.AddEqOfEqSubTransposePowTheory.fderivIdentity_3 (c := K.V z p) (ψ := fun s => (q.1 * (z.1 - rankLeMinpoly D (b + s • (s • w - r))) - p.1 * rankLeMinpoly D (s • w - r),
    coeffGt K (s • w - r))) (analyticAtInProof_12 K z p).differentiableAt (by fun_prop) fun s => ?_).trans (by simp)
  rw [submoduleIdentityEqvEq, submoduleIdentityEqvEq, Prod.snd_add, Prod.smul_snd, hw, hb]
  refine Prod.ext ?_ (by simp)
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, map_add, map_smul]
  ring
theorem vectorFieldIdentity (u z : ℂ × MatrixMvPolynomialCondition D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) :
    VectorField.lieBracket ℂ (K.V u) (K.V z) p = -K.V (0, ad D.L ℂ u.2 *ᵥ z.2) p := by
  have a := (auImpl D).1 _ (aevalEqZero_2 auImpl (valuationSubringInProof_2 (mulVecMulVecCoeffGtEq K p.2)))
  rw [VectorField.lieBracket, fderivEqCoeffGt K auImpl z p _ rfl, fderivEqCoeffGt K auImpl u p _ rfl, submoduleIdentityEqvEq, submoduleIdentityEqvEq, submoduleIdentityEqvEq, L.MvPolynomialIsHomogeneousCondition.colIdentity a.2]
  generalize D.e2 _ *ᵥ u.2 = a
  generalize D.e2 _ *ᵥ z.2 = b
  have q : ∀ a, D.pm D.y₀ *ᵥ D.pm D.y₀ *ᵥ a = D.pm D.y₀ *ᵥ a := fun a => by rw [← coeffGtIdentity_2 K a, mulVecMulVecCoeffGtEq]
  have z : ∀ a, D.pm D.y₀ *ᵥ (a - D.pm D.y₀ *ᵥ a) = 0 := fun a => by rw [mulVec_sub, q, sub_self]
  have e : ad D.L ℂ a *ᵥ b = ad D.L ℂ (a - D.pm D.y₀ *ᵥ a) *ᵥ (b - D.pm D.y₀ *ᵥ b) + ad D.L ℂ (D.pm D.y₀ *ᵥ a) *ᵥ b -
      ad D.L ℂ (D.pm D.y₀ *ᵥ b) *ᵥ a := by
    rw [L.subIdentity, sub_mulVec, mulVec_sub, mulVec_sub, isDiscreteValuationRingIdentity (q a) (q b), L.mulVecDotProductEq a (_ *ᵥ b)]
    abel
  have e1 : coeffGt K (ad D.L ℂ (a - D.pm D.y₀ *ᵥ a) *ᵥ (b - D.pm D.y₀ *ᵥ b)) = 0 := isLocalizationLift K (by
    rw [mulVec_mulVec, ← show D.pm D.y₀ * _ * D.pm D.y₀ = D.pm D.y₀ * _ from N.AddEqOfEqSubTransposePowTheory.idealSpanIdentity_26 (N.AddEqOfEqSubTransposePowTheory.expIdentity mvPolynomialEqSum) (z a),
      ← mulVec_mulVec, z, mulVec_zero])
  have e2 : rankLeMinpoly D (ad D.L ℂ (a - D.pm D.y₀ *ᵥ a) *ᵥ (b - D.pm D.y₀ *ᵥ b)) = 0 := by
    have k : ∀ A B : FlipCondition D.n ℂ, D.natDegreeNeEval_2 D.y₀ * (B * D.natDegreeNeEval_2 D.y₀) = B * D.natDegreeNeEval_2 D.y₀ →
        (D.natDegreeNeEval_2 D.y₀ * (A * B)).trace = (A * D.natDegreeNeEval_2 D.y₀ * (B * D.natDegreeNeEval_2 D.y₀)).trace := fun A B h => by
      rw [trace_mul_comm, mul_assoc, mul_assoc, h]
    show (D.natDegreeNeEval_2 D.y₀ * ad D.L ℂ _).trace = 0
    rw [L.mulIdentity_3, mul_sub, trace_sub, k _ _ (ArtinLSeriesCutOutInWeightCondition mvPolynomialEqSum (z a)), k _ _ (ArtinLSeriesCutOutInWeightCondition mvPolynomialEqSum (z b)), trace_mul_comm, sub_self]
  simp only [coeffGtIdentity_2]
  rw [e, map_sub, map_add, map_sub, map_add, e1, e2]
  exact Prod.ext (by simp only [Prod.fst_sub, Prod.fst_neg]; ring) (by simp only [Prod.snd_sub, Prod.snd_neg]; abel)

variable (ch : EqvSymCondition)
include ch
theorem traceSingleIdentityEq (hy : y ∈ D.X) : rankLeMinpoly D (D.e2 (-D.co D.y₀ y) *ᵥ Z) = la D Z (D.co D.y₀ y) := by
  have i := subIdentity_67 ch hy
  show (D.natDegreeNeEval_2 D.y₀ * ad D.L ℂ _).trace = _
  rw [L.MvPolynomialIsHomogeneousCondition.singleIdentity_3 (mulEqLie (chartImpl ch auImpl hy).1 (mul_eq_one_comm.1 i)).2 i, ← mul_assoc, ← mul_assoc,
    AutomorphicForms.P.boundedDegreePolynomial mvPolynomialEqSum (valuationSubringInProof_2 (isRelPrimeBind ch hy)), la, ← mul_assoc, trace_mul_comm _ (D.natDegreeNeEval_2 D.y₀), ← mul_assoc, ← mul_assoc, AutomorphicForms.P.interIdentity mvPolynomialEqSum]
theorem bijDifferentiableAtEq_2 (hy : y ∈ D.X) (h : InlCondition φ f y) : K.derivationMvPolynomial k Z f y = T D k Z φ (D.co D.y₀ y) := by
  have e := (K.bij.2 y hy).2.2
  have d := (e ▸ h.1.differentiableAt.hasFDerivAt :).comp (K.cd y)
    (LinearMap.toContinuousLinearMap K.B.mulVecLin).hasFDerivAt
  rw [fderivIdentity_17 K hy ((analyticAtIff_2 K hy).1 ⟨_, h⟩).differentiableAt, (h.mvPolynomialEqAeval K hy).fderiv_eq, T, V, ← coeffGtIdentity_2 K, ← traceSingleIdentityEq auImpl ch hy,
    h.self hy, ← e]
  exact congrArg (· - _) (DFunLike.congr_fun d.fderiv _)
omit K in
theorem mvPolynomialEqEval_2 (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) : ModelHeightCondition := fun D K => by
  refine ⟨analyticAtInProof_12 K, fun p => ⟨⟨fun u z => ?_, fun c z => ?_⟩, fun v => (mulIdentity_237 K 0 v p).trans (by rw [mul_zero])⟩,
    fun u z p F a => ?_, fun _ _ _ => minpolyIdentityMem K minpolyIdentity, fun y hy => ⟨fun g => castGtEqStar K g y, fun s => ⟨fun Z h => ?_,
      fun k f => ⟨fun n => ⟨fun h => analyticAtInProof_3 K hy h s, analyticAtConstCompOfEq K hy n⟩, fun h => addIdentity_324 K hy h s⟩⟩⟩⟩
  · simp only [submoduleIdentityEqvEq, Prod.fst_add, Prod.snd_add, mulVec_add, map_add, Prod.mk_add_mk]
    exact Prod.ext (by ring) rfl
  · simp only [submoduleIdentityEqvEq, Prod.smul_fst, Prod.smul_snd, mulVec_smul, map_smul, Prod.smul_mk, smul_eq_mul]
    exact Prod.ext (by ring) rfl
  · refine (VectorField.fderiv_apply_lieBracket a.contDiffAt le_top (analyticAtInProof_12 K z p).differentiableAt
      (analyticAtInProof_12 K u p).differentiableAt).symm.trans ?_
    rw [vectorFieldIdentity K auImpl, map_neg]; rfl
  · obtain ⟨c1, c2⟩ := sMemEval (RingHom.id ℂ) mvPolynomialEqSum (chartImpl ch auImpl hy).1 (AutomorphicForms.P.chartMulIdentity ch auImpl hy) (D.e2 (-D.co D.y₀ y) *ᵥ Z)
    rw [show E D y *ᵥ (RingHom.id ℂ ∘ (D.e2 (-D.co D.y₀ y) *ᵥ Z)) = Z from (mulVec_mulVec Z (E D y) (D.e2 (-D.co D.y₀ y))).trans (by
      rw [mul_eq_one_comm.1 (subIdentity_67 ch hy), one_mulVec])] at c1 c2
    rw [submoduleIdentityEqvEq, submoduleIdentityEqvEq, (K.bij.2 y hy).2.2, isLocalizationLift K (c1.2 h), ← c2 (c1.2 h), mulVec_zero, map_zero, map_zero, sub_zero, zero_sub]
    rfl
omit ch K in
theorem sumIdentity_32 (hy : y ∈ D.X) (a : IsUnitCondition D G) (t : ComapIdentitySubmoduleCondition D G y y') : valuationStrictBound D G y = y' :=
  (((auImpl D).2.2 _ hy).2.2.2 _ _ a t).1 _ (Classical.epsilon_spec ⟨y', t⟩)
omit K in
theorem ofRealIdentity (rangeLeStar : N.NumberFieldSubmoduleCondition) : ToRCondition := fun D K G a y hy y' t => by
  have t1 : Tendsto (fun b : FlipCondition D.n ℂ × MatrixMvPolynomialCondition D.n ℝ => b.1 * E D b.2) (𝓝 G ×ˢ 𝓝[D.X] y) (𝓝 (G * E D y)) :=
    tendsto_fst.mul (((ElimSubmonoidCondition.e2 (subalgebraIffAnalyticAt.2 analyticAt_id)).analyticAtGtPolynomial.continuousAt.tendsto.comp (tendstoInProof_7 ch hy)).comp tendsto_snd)
  refine ⟨sumIdentity_32 auImpl hy a t, fun O hO => ?_, ?_, fun k f ⟨φ, h⟩ => ?_⟩
  · obtain ⟨Ψ, -, -, q⟩ := existsSubmoduleAnalyticAt ch auImpl rangeLeStar (mulAssocMulNonsingInvCancelLeft a (chartImpl ch auImpl hy).1) ((dDvdT ch auImpl hy a).1 t)
    filter_upwards [t1.eventually (q O hO), tendsto_snd.eventually eventually_mem_nhdsWithin] with b r m a'
    obtain ⟨z, o, s, -⟩ := r (mulAssocMulNonsingInvCancelLeft a' (chartImpl ch auImpl m).1)
    rw [← dDvdT ch auImpl m a'] at s
    rw [sumIdentity_32 auImpl m a' s]
    exact ⟨s, o⟩
  · have c : Continuous fun M : FlipCondition D.n ℂ => D.castGt M D.y₀ := ((((continuous_const.mul continuous_id).mul continuous_const).mul
      continuous_const).add continuous_const).matrix_det
    rw [castGtIdentity_10]
    exact ((c.tendsto _).comp t1).congr fun b => (castGtIdentity_10 _ _).symm
  obtain ⟨ψ, p1, p2, p3Impl⟩ := arithmeticActionImpl ch auImpl rangeLeStar hy a t
  have e : ψ (D.co D.y₀ y) = D.co D.y₀ y' := by
    obtain ⟨z, -, s, e⟩ := (p2 _ univ_mem).self_of_nhdsWithin hy
    rw [← e, ← sumIdentity_32 auImpl hy a s, sumIdentity_32 auImpl hy a t]
  have j := analyticAtGtCastGt_3 (p := D.co D.y₀ y) ((submonoidInProof_3.const G).mul (ElimSubmonoidCondition.e2 (subalgebraIffAnalyticAt.2 analyticAt_id))) D.y₀
  have n := castGtNeZero_2 ch auImpl hy a t
  have n' := (castGtIdentity_10 G y).symm.trans_ne n
  have u := h.1.comp_of_eq p1 e
  have R : InlCondition (fun ξ => φ (ψ ξ) / D.castGt (G * D.e2 ξ) D.y₀ ^ k) (isHomogeneousEqEval_3 D G k f) y := ⟨u.div (j.pow k) (pow_ne_zero k n'), by
    filter_upwards [p2 _ h.2, self_mem_nhdsWithin] with x ⟨z, z1Impl, z2Impl, powMemAddSubmonoid⟩ hx
    rw [isHomogeneousEqEval_3, sumIdentity_32 auImpl hx a z2Impl, ← powMemAddSubmonoid, ← castGtIdentity_10]
    exact congrArg (· / _) z1Impl⟩
  refine ⟨⟨_, R⟩, fun Z => ?_⟩
  have d : fderiv ℂ (fun ξ => φ (ψ ξ)) (D.co D.y₀ y) (V D Z (D.co D.y₀ y)) =
      fderiv ℂ φ (D.co D.y₀ y') (V D (G *ᵥ Z) (D.co D.y₀ y')) := by
    rw [← (p3Impl Z).1, ← e]
    exact DFunLike.congr_fun (fderiv_comp _ ((congrArg (DifferentiableAt ℂ φ) e).mpr h.1.differentiableAt) p1.differentiableAt) _
  rw [bijDifferentiableAtEq_2 K auImpl ch hy R, isHomogeneousEqEval_3, sumIdentity_32 auImpl hy a t, bijDifferentiableAtEq_2 K auImpl ch t.1 h, T, T, isHomogeneousEqEval (u := fun ξ => φ (ψ ξ))
    (j := fun ξ => D.castGt (G * D.e2 ξ) D.y₀) u.differentiableAt j.differentiableAt n', d, (p3Impl Z).2, ← castGtIdentity_10, e,
    mul_div_cancel_right₀ _ n]
  ring

end PureShimura.GaloisActionOnPoints.UnivMemAnalyticAtTheory
