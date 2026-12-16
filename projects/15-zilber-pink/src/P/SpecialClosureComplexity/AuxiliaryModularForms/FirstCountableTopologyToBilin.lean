import P.SpecialClosureComplexity.Eigenspaces.GeneralPosition
import P.SpecialClosureComplexity.AuxiliaryModularForms.QuotientGroupOutEq
import P.PureShimuraVarieties.HermitianSymmetricDomains.SubringSubtype
import P.PureShimuraVarieties.GaloisActionOnPoints.OfRealHomMulVecInjective
import P.PureShimuraVarieties.DerivativeEstimates.ArithmeticActionIdentity

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.SpecialClosureComplexity.BallDifferentiableOnCondition
open Matrix Filter Topology Metric Asymptotics PureShimura.L
open NormedSpace (exp)
open PureShimura.AutomorphicForms (BasisAevalIdentityCondition StarCastGtCondition)
open PureShimura.W (IsStarProjectionCondition)
variable {n M : ℕ} {D : Dt} {𝒲 : Set (MatrixMvPolynomialCondition D.n ℝ)} {x y Y : MatrixMvPolynomialCondition D.n ℝ}

theorem tendstoStrictBound {G : Type} [Monoid G] [TopologicalSpace G] [ContinuousMul G] [FirstCountableTopology G] [T2Space G] {K : Set G}
    (c : IsCompact K) {k k' : G} (e : k * k' = 1) (h : ∀ m, k ^ m ∈ K ∧ k' ^ m ∈ K) :
    ∃ ν : ℕ → ℕ, (∀ i, 0 < ν i) ∧ Tendsto (fun i => k ^ ν i) atTop (𝓝 1) := by
  obtain ⟨a, -, φ, m, t⟩ := (c.prod c).tendsto_subseq (x := fun m => (k ^ m, k' ^ m)) h
  have o : a.1 * a.2 = 1 := tendsto_nhds_unique (t.fst_nhds.mul t.snd_nhds)
    (tendsto_const_nhds.congr fun i => (pow_mul_pow_eq_one _ e).symm)
  refine ⟨fun i => φ (i + 1) - φ i, fun i => Nat.sub_pos_of_lt (m i.lt_succ_self), ?_⟩
  rw [← o]
  refine ((t.fst_nhds.comp (tendsto_add_atTop_nat 1)).mul t.snd_nhds).congr fun i => ?_
  change k ^ φ (i + 1) * k' ^ φ i = _
  rw [← pow_sub_mul_pow k (m i.lt_succ_self).le, mul_assoc, pow_mul_pow_eq_one _ e, mul_one]
theorem analyticAtGtExp {𝔸 E : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Φ : 𝔸 →ₗ[ℝ] E) (δ : 𝔸) (t : ℝ) : AnalyticAt ℝ (fun t : ℝ => Φ (exp (t • δ))) t ∧
      HasDerivAt (fun t : ℝ => Φ (exp (t • δ))) (Φ (δ * exp (t • δ))) t :=
  ⟨(Φ.toContinuousLinearMap.analyticAt _).comp (AnalyticAt.comp (g := exp) (f := fun t : ℝ => t • δ)
    (NormedSpace.exp_analytic _) (analyticAt_id.smul analyticAt_const)),
    Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' δ t)⟩
open scoped Matrix.Norms.Operator in
theorem aevalIff_8 (A : FlipCondition n ℝ) (y : MatrixMvPolynomialCondition n ℝ) (t : ℝ) : AnalyticAt ℝ (fun t : ℝ => exp (t • A) *ᵥ y) t ∧
    HasDerivAt (fun t : ℝ => exp (t • A) *ᵥ y) ((A * exp (t • A)) *ᵥ y) t := analyticAtGtExp (toLin'.toLinearMap.flip y) A t
theorem fderivEqZero_3 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℂ} {y v : E} (h : DifferentiableAt ℝ F y)
    {c : ℕ → ℝ} {d : ℕ → E} (d0 : Tendsto d atTop (𝓝 0)) (z : ∀ k, F (y + d k) = F y)
    (t : Tendsto (fun k => c k • d k) atTop (𝓝 v)) : fderiv ℝ F y v = 0 := by
  have := (isLittleO_one_iff ℝ).1 (((isBigO_refl c atTop).smul_isLittleO ((hasFDerivAt_iff_isLittleO_nhds_zero.1
    h.hasFDerivAt).comp_tendsto d0)).trans_isBigO (t.isBigO_one ℝ))
  exact neg_eq_zero.1 (tendsto_nhds_unique (((fderiv ℝ F y).continuous.tendsto v).comp t).neg (this.congr fun k => by simp [z]))
theorem aevalRenameDomLe (h : IsStarProjectionCondition D) {V : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ)} (i : ∀ b, ∀ a ∈ V, ad D.L ℝ b *ᵥ a ∈ V) :
    V = ⊤ ∨ ∀ a, isAdicCompleteIdeal a ∈ V → a = 0 :=
  (h.2 ((V.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft (Fin D.n))) fun x a (m : isAdicCompleteIdeal a ∈ V) =>
    show isAdicCompleteIdeal _ ∈ V by rw [← matrixIdentityMapNegEq_2]; exact i _ _ m).symm.imp (fun e => top_unique fun v _ => (submoduleIff (U := ⊤)).2
      (fun a m => e.ge m) yMemSubmodule) fun e a m => e.le m
theorem notBallCountable (h : IsStarProjectionCondition D) : E.SubfieldExplicitInequalities D := fun a p => by
  refine ((aevalRenameDomLe h (V := ⨅ y ∈ D.X, LinearMap.ker (ad D.L ℝ y).mulVecLin) fun b v m => ?_).resolve_left fun e =>
    h.1 (xEqZero_2 D.mem (mulVec_injective (funext fun v => ?_)))) a (by simpa using p)
  · simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply] at m ⊢
    exact fun y c => by rw [arithmeticEqMvPolynomial, m y c, mulVec_zero, add_zero, mulVecDotProductEq,
      GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.ElimZeroCondition.mvPolynomialIdentity_8 m (GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.negMemIdealIdentityMem b (Submodule.subset_span c)), neg_zero]
  · exact (((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (e.ge (Submodule.mem_top (x := v))) _) AutomorphicForms.P.mvPolynomialEqSum :
      ad D.L ℝ D.y₀ *ᵥ v = 0)).trans (zero_mulVec v).symm
theorem proj {V : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ)} (i : ∀ b, ∀ a ∈ V, ad D.L ℝ b *ᵥ a ∈ V) : ∃ p : FlipCondition D.n ℝ, GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.subalgebraMatrix D p ∧
    (∀ v ∈ V, p *ᵥ v = 0) ∧ ∀ v, v - p *ᵥ v ∈ V := by
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' (isKillingDistinct D.L ℝ)) (W := V) fun a b h => by
    rwa [toBilin'_apply', traceIdentityTraceMulCommEq, ← toBilin'_apply']).2 (Submodule.disjoint_def.2 fun v a b => by_contra fun z =>
      ((TorCondition.posDefInProof AutomorphicForms.P.mvPolynomialEqSum).dotProduct_mulVec_pos z).ne' (by
        rw [star_trivial, TorCondition.traceIdentity_2, neg_eq_zero, traceIdentityTraceMulCommEq, ← toBilin'_apply']
        refine b _ ?_
        rw [matrixInProof_21, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
        exact add_mem a (V.smul_mem _ (i _ _ (i _ _ a)))))
  have i' : ∀ b, ∀ a ∈ (toBilin' (isKillingDistinct D.L ℝ)).orthogonal V, ad D.L ℝ b *ᵥ a ∈ (toBilin' (isKillingDistinct D.L ℝ)).orthogonal V :=
    fun b a m v u => show toBilin' (isKillingDistinct D.L ℝ) v _ = 0 by
      rw [toBilin'_apply', ← neg_eq_zero, ← vecMulTransposeDotProductMulVecEq, ← toBilin'_apply']; exact m _ (i b v u)
  generalize (toBilin' (isKillingDistinct D.L ℝ)).orthogonal V = V' at c i'
  obtain ⟨p, p1, p2⟩ : ∃ p : FlipCondition D.n ℝ, (∀ v ∈ V, p *ᵥ v = 0) ∧ ∀ v ∈ V', p *ᵥ v = v :=
    ⟨LinearMap.toMatrix' (LinearMap.ofIsCompl c 0 V'.subtype), fun v m => (LinearMap.toMatrix'_mulVec _ _).trans
      (LinearMap.ofIsCompl_apply_left c ⟨v, m⟩), fun v m => (LinearMap.toMatrix'_mulVec _ _).trans
        (LinearMap.ofIsCompl_apply_right c ⟨v, m⟩)⟩
  refine ⟨p, fun z => mulVec_injective (funext fun v => ?_), p1, fun v => ?_⟩ <;>
    obtain ⟨a, s, b, q, rfl⟩ := Submodule.mem_sup.1 (c.codisjoint.eq_top.ge (Submodule.mem_top (x := v)))
  · simp only [← mulVec_mulVec, mulVec_add, p1 a s, p2 b q, p1 _ (i z a s), p2 _ (i' z b q), mulVec_zero]
  · rwa [mulVec_add, p1 a s, p2 b q, zero_add, add_sub_cancel_right]

variable (𝒲) in
def degreeEqValuation : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ) := ⨅ (F : MatrixMvPolynomialCondition D.n ℝ → ℂ) (_ : AnalyticOnNhd ℝ F D.X ∧ ∀ y ∈ 𝒲, F y = 0) (y ∈ 𝒲),
  LinearMap.ker ((fderiv ℝ F y).toLinearMap ∘ₗ toLin'.toLinearMap.flip y ∘ₗ matrixInProof_14 D.L ℝ)
theorem fderivEqZero_8 : Y ∈ degreeEqValuation 𝒲 ↔ ∀ F : MatrixMvPolynomialCondition D.n ℝ → ℂ, (AnalyticOnNhd ℝ F D.X ∧ ∀ y ∈ 𝒲, F y = 0) → ∀ y ∈ 𝒲,
    fderiv ℝ F y (ad D.L ℝ Y *ᵥ y) = 0 := by
  simp only [degreeEqValuation, Submodule.mem_iInf, LinearMap.mem_ker, matrixIdentity_13]
  rfl
theorem expMembership_13 (hx : mvPolynomialInProof_2.CastGtContinuousOnCondition) (c : SiegelModularVarieties.F.ClosedImpl D.X D.castGtDet 𝒲) (h : Y ∈ degreeEqValuation 𝒲) (m : y ∈ 𝒲) : exp (ad D.L ℝ Y) *ᵥ y ∈ 𝒲 := by
  obtain ⟨c1, c2⟩ := isClosedIffTop.1 c
  have gMemIdeal : ∀ t : ℝ, exp (t • ad D.L ℝ Y) *ᵥ y ∈ D.X := fun t => by rw [← matrixMapSmulEq]; exact expMembership _ (c1 m)
  have k : ∀ (i : ℕ) (F : MatrixMvPolynomialCondition D.n ℝ → ℂ), (AnalyticOnNhd ℝ F D.X ∧ ∀ y ∈ 𝒲, F y = 0) →
      iteratedDeriv i (fun t : ℝ => F (exp (t • ad D.L ℝ Y) *ᵥ y)) 0 = 0 := fun i => by
    induction i with
    | zero => exact fun F a => by simpa using a.2 y m
    | succ i ih =>
      intro F a
      rw [iteratedDeriv_succ', ← ih (fun x => fderiv ℝ F x (ad D.L ℝ Y *ᵥ x)) ⟨fun x u => AnalyticAt.comp₂
        ((ContinuousLinearMap.id ℝ (MatrixMvPolynomialCondition D.n ℝ →L[ℝ] ℂ)).analyticAt_bilinear _) (a.1 x u).fderiv
        (MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.natDegreeNeEval (ad D.L ℝ Y).mulVecLin x), fderivEqZero_8.1 h F a⟩]
      exact congrArg (iteratedDeriv i · 0) (funext fun t => ((a.1 _ (gMemIdeal t)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
        (aevalIff_8 _ y t).2).deriv.trans (congrArg _ (mulVec_mulVec _ _ _).symm))
  by_contra z
  obtain ⟨f, a, b, d⟩ := c2 _ (expMembership Y (c1 m)) z
  obtain ⟨φ, p, q⟩ := ((hx D).2.1 f a.1).2.1
  have analyticAtGtPolynomial : AnalyticOnNhd ℝ (fun x => φ (D.co D.y₀ x)) D.X := fun x u =>
    (p _ ⟨x, u, rfl⟩).restrictScalars.comp (MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.analyticAtGtSym_2 lieInProof_3 lieInProof_6 AutomorphicForms.P.mvPolynomialEqSum u)
  have a0 : AnalyticOnNhd ℝ (fun t : ℝ => φ (D.co D.y₀ (exp (t • ad D.L ℝ Y) *ᵥ y))) Set.univ := fun t _ =>
    AnalyticAt.comp (g := fun x => φ (D.co D.y₀ x)) (analyticAtGtPolynomial _ (gMemIdeal t)) (aevalIff_8 _ y t).1
  have := a0.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ 0) (analyticOrderAt_eq_top.1
    (ENat.eq_top_iff_forall_ge.2 fun m => (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (a0 0 trivial)).2 fun i _ =>
      k i _ ⟨analyticAtGtPolynomial, fun x u => (q x (c1 u)).symm.trans (b x u)⟩)) (Set.mem_univ 1)
  beta_reduce at this
  rw [one_smul] at this
  exact d ((q _ (expMembership Y (c1 m))).trans this)

theorem wLeMatrix (cardIdentityEqZero : ChevalleyGroups.CharZeroSubmoduleCondition_2) (hx : mvPolynomialInProof_2.CastGtContinuousOnCondition) (s : IsStarProjectionCondition D) (M0 : 0 < M) (c : AdelicGaloisAction.submoduleResidueField D M 𝒲) (ne : 𝒲.Nonempty) {g : ℕ → FlipCondition D.n ℚ}
    (h : ∀ k, D.Hom D (g k) ∧ g k ≠ 1 ∧ ∀ y ∈ 𝒲, matrixInProof_4 (g k) *ᵥ y ∈ 𝒲) (t : Tendsto (fun k => matrixInProof_4 (g k)) atTop (𝓝 1)) : 𝒲 = D.X := by
  have c1 := (isClosedIffTop.1 c.1).1
  have i := cardIdentityEqZero D M ℝ M0 (notBallCountable s) (degreeEqValuation 𝒲) fun γ u a m => fderivEqZero_8.2 fun F b y v => by
    obtain ⟨y, v', rfl⟩ : ∃ y' ∈ 𝒲, y = idealIdentity ℝ γ *ᵥ y' := ⟨_, c.2.le ⟨γ⁻¹, inv_mem u, y, v, rfl⟩, (AdelicGaloisAction.arithmeticActionIdentity_2 γ⁻¹ y).symm⟩
    have := fderivEqZero_8.1 m (fun x => F (idealIdentity ℝ γ *ᵥ x)) ⟨fun x w => AnalyticAt.comp (g := F) (b.1 _ (Z.subringInProof.addSubgroupMembership u w))
      (MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.natDegreeNeEval (idealIdentity ℝ γ).mulVecLin x), fun x w => b.2 _ (c.2.le ⟨γ, u, x, w, rfl⟩)⟩ y v'
    have e : HasFDerivAt (fun x => F (idealIdentity ℝ γ *ᵥ x)) ((fderiv ℝ F (idealIdentity ℝ γ *ᵥ y)).comp
        (idealIdentity ℝ γ).mulVecLin.toContinuousLinearMap) y := HasFDerivAt.comp (g := F) (f := fun x => idealIdentity ℝ γ *ᵥ x) y
      (b.1 _ (c1 v)).differentiableAt.hasFDerivAt (idealIdentity ℝ γ).mulVecLin.toContinuousLinearMap.hasFDerivAt
    rw [e.fderiv] at this
    exact (congrArg _ (MvPolynomialIsHomogeneousCondition.colIdentity (idealIdentityIdentity_3 (((canonicalHeights D M).1 γ).1 u).1) a y).symm).trans this
  have A : ∀ y ∈ 𝒲, ∀ x ∈ D.X, x - y ∈ degreeEqValuation 𝒲 → x ∈ 𝒲 := fun y m x u v => by
    obtain ⟨Y, a, -, rfl⟩ := AdelicGaloisAction.hMulEqZero_9.expIdentity_45 (c1 m) (fun a _ b w => i a b w) (i y) u v
    exact expMembership_13 hx c.1 a m
  refine (aevalRenameDomLe s i).elim (fun e => c1.antisymm fun x u => A _ ne.some_mem x u (e.ge trivial)) fun z => ?_
  exfalso
  obtain ⟨p, p0, p1, p2⟩ := proj i
  have pp : p * p = p := mulVec_injective (funext fun v => by
    have := p1 _ (p2 v)
    rw [mulVec_sub, sub_eq_zero, mulVec_mulVec] at this
    exact this.symm)
  have B : ∀ y ∈ 𝒲, ∀ x ∈ 𝒲, y + p *ᵥ (x - y) ∈ 𝒲 := fun y m x u => A x u _ (by
    obtain ⟨Z, -, -, rfl⟩ := AdelicGaloisAction.hMulEqZero_9.expIdentity_45 (V := ⊤) (c1 m) (fun _ _ _ _ => trivial) (fun _ _ => trivial) (c1 u) trivial
    rw [AdelicGaloisAction.hMulEqZero_9.expIdentity_6 (V := ⊤) (fun _ _ => trivial) trivial (A' := ad D.L ℝ (p *ᵥ Z)) (y' := y) (fun v _ => by
      rw [p0.ad, mulVec_mulVec, mulVec_mulVec, mul_assoc, p0, ← mul_assoc, pp]) (by rw [p0.ad, mulVec_mulVec]), add_sub_cancel]
    exact expMembership _ (c1 m)) (by convert neg_mem (p2 (x - y)) using 1; abel)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → Fin D.n → Fin D.n → ℝ, ∀ k, of (δ k) = p * (matrixInProof_4 (g k) - 1) := ⟨_, fun _ => rfl⟩
  have d0 : ∀ k, δ k ≠ 0 := fun k e => (h k).2.1 (sub_eq_zero.1 (mulVec_injective (funext fun v => (z _ (by
    have := p2 ((matrixInProof_4 (g k) - 1) *ᵥ isAdicCompleteIdeal v)
    rw [mulVec_mulVec, ← hδ, e, of_zero, zero_mulVec, sub_zero] at this
    rwa [← matrixIdentity_8, show matrixInProof_4 (g k - 1) = matrixInProof_4 (g k) - matrixInProof_4 1 from Matrix.ext fun _ _ => Rat.cast_sub _ _, matrixEqOne])).trans
      (zero_mulVec v).symm)))
  obtain ⟨d, d1, φ, hMeasurableIdentity_2, hTraceIdentity_2⟩ := (isCompact_sphere (0 : Fin D.n → Fin D.n → ℝ) 1).tendsto_subseq (x := fun k => ‖δ k‖⁻¹ • δ k)
    fun k => mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) (d0 k))
  replace t := t.comp hMeasurableIdentity_2.tendsto_atTop
  replace hTraceIdentity_2 : Tendsto (fun k => ‖δ (φ k)‖⁻¹ • (p * (matrixInProof_4 (g (φ k)) - 1))) atTop (𝓝 (of d)) :=
    Tendsto.congr (fun k => congrArg (‖δ (φ k)‖⁻¹ • ·) (hδ _)) hTraceIdentity_2
  have fderivEqAdd := fun v : MatrixMvPolynomialCondition D.n ℝ => ((continuous_id.matrix_mulVec (continuous_const (y := v))).tendsto (of d)).comp hTraceIdentity_2
  obtain ⟨Y, hY⟩ := existsIsUnitTraceLinearMap D.mem (δ := of d) fun x => eq_sub_of_add_eq (by
    have := ((((matrixInProof_14 D.L ℝ).continuous_of_finiteDimensional.tendsto _).comp (fderivEqAdd x)).mul t).add (hTraceIdentity_2.const_mul (ad D.L ℝ x))
    rw [mul_one] at this
    refine tendsto_nhds_unique this ((hTraceIdentity_2.mul_const _).congr fun k => ?_)
    simp only [Function.comp_apply, id, ← matrixIdentity_13, smul_mulVec, matrixMapSmulEq, ← mulVec_mulVec, p0.ad, sub_mulVec, one_mulVec, subIdentity,
      smul_mul_assoc, mul_smul_comm, ← smul_add]
    rw [← mul_assoc (ad D.L ℝ x), p0, mul_assoc, mul_assoc, mul_assoc, ← mul_add, sub_mul, sub_mul, mul_sub (ad D.L ℝ x),
      matrixIdentity_14 (h _).1, one_mul, mul_one, sub_add_sub_cancel])
  have m : Y ∈ degreeEqValuation 𝒲 := fderivEqZero_8.2 fun F b y v => by
    rw [← hY]
    refine fderivEqZero_3 (b.1 y (c1 v)).differentiableAt (c := fun k => ‖δ (φ k)‖⁻¹) (d := fun k => (p * (matrixInProof_4 (g (φ k)) - 1)) *ᵥ y) ?_
      (fun k => ?_) ((fderivEqAdd y).congr fun k => smul_mulVec _ _ _)
    · simpa [Function.comp_def] using ((continuous_id.matrix_mulVec (continuous_const (y := y))).tendsto _).comp
        ((t.sub_const 1).const_mul p)
    · rw [← mulVec_mulVec, sub_mulVec, one_mulVec, b.2 _ (B y v _ ((h _).2.2 y v)), b.2 y v]
  have e : p * of d = of d := tendsto_nhds_unique (hTraceIdentity_2.const_mul p) (hTraceIdentity_2.congr fun k => by rw [mul_smul_comm, ← mul_assoc, pp])
  rw [hY, ← p0.ad, p1 Y m, valueEqZero, ← hY] at e
  rw [show d = 0 from e.symm, mem_sphere_zero_iff_norm, norm_zero] at d1
  exact zero_ne_one d1

theorem colLeSpan (cn : BasisAevalIdentityCondition) (cardIdentityEqZero : ChevalleyGroups.CharZeroSubmoduleCondition_2) (hx : mvPolynomialInProof_2.CastGtContinuousOnCondition) : ContainsSpecialLinearCardCondition := by
  rintro D M 𝒲 τ s M0 - c ne i ⟨x, m, e⟩ o h
  obtain ⟨a, a', r, r', u, rfl⟩ := Z.submonoidCondition.mulIdentity_64 m
  obtain ⟨C, -, -, b⟩ := (cn D).2.2.2.2
  have k : ∀ j : ℕ, D.subsemiringDep D (τ ^ j) ∧ matrixInProof_4 (τ ^ j) *ᵥ a *ᵥ D.y₀ = a *ᵥ D.y₀ ∧ ∀ y ∈ 𝒲, matrixInProof_4 (τ ^ j) *ᵥ y ∈ 𝒲 := fun j => by
    induction j with
    | zero => rw [pow_zero, matrixEqOne]; exact ⟨Z.subringInProof.subsemiringDep_6, one_mulVec _, fun y v => by rwa [one_mulVec]⟩
    | succ j ih =>
      rw [pow_succ', mulIdentity_4]
      exact ⟨Z.subringInProof.subsemiringDep_2 i ih.1, by rw [← mulVec_mulVec, ih.2.1]; exact e, fun y v => by
        rw [← mulVec_mulVec]; exact h ⟨_, ih.2.2 y v, rfl⟩⟩
  have u' := mul_eq_one_comm.1 u
  have finrankEqSubmodule : ∀ j, (a' * matrixInProof_4 τ * a) ^ j = a' * matrixInProof_4 (τ ^ j) * a := fun j => by
    induction j with
    | zero => rw [pow_zero, pow_zero, matrixEqOne, mul_one, u']
    | succ j ih => rw [pow_succ, pow_succ, ih, mulIdentity_4, mul_assoc _ a, ← mul_assoc a, ← mul_assoc a, u, one_mul]; simp only [mul_assoc]
  have aevalMemSubmodule := fun j => Z.submonoidCondition.detMulMulVecMulVec (Z.submonoidCondition.detMulMulVecMulVec r' (GaloisActionOnPoints.K.comapIdentity_6 (k j).1)) r
  haveI : FirstCountableTopology (FlipCondition D.n ℝ) := inferInstanceAs (FirstCountableTopology (Fin D.n → Fin D.n → ℝ))
  have toXInProof : @IsCompact (FlipCondition D.n ℝ) _ (Set.univ.pi fun _ => Set.univ.pi fun _ => closedBall (0 : ℝ) (C * (1 + ‖D.y₀‖))) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨ν, hValuePos_28, t⟩ := tendstoStrictBound toXInProof (mul_nonsing_inv _ (Z.submonoidCondition.detMulMulVecMulVec (Z.submonoidCondition.detMulMulVecMulVec r' (GaloisActionOnPoints.K.comapIdentity_6 i)) r).1.1) fun j => by
      have := b _ (aevalMemSubmodule j)
      rw [← mulVec_mulVec, ← mulVec_mulVec, (k j).2.1, mulVec_mulVec, u', one_mulVec] at this
      rw [inv_pow', finrankEqSubmodule]
      exact ⟨fun p _ q _ => mem_closedBall_zero_iff.2 (this p q).1, fun p _ q _ => mem_closedBall_zero_iff.2 (this p q).2⟩
  refine wLeMatrix cardIdentityEqZero hx s M0 c ne (g := fun j => τ ^ ν j) (fun j => ⟨(k _).1.2.2, fun z => o (isOfFinOrder_iff_pow_eq_one.2
    ⟨_, hValuePos_28 j, z⟩), (k _).2.2⟩) ?_
  have := (t.const_mul a).mul_const a'
  rw [mul_one, u] at this
  exact this.congr fun j => by rw [finrankEqSubmodule, ← mul_assoc, ← mul_assoc, u, one_mul, mul_assoc, u, mul_one]

end PureShimura.SpecialClosureComplexity.BallDifferentiableOnCondition
