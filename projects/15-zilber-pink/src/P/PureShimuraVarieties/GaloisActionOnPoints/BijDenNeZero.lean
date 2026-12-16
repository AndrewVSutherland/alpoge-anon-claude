import P.PureShimuraVarieties.GaloisActionOnPoints.FContractibleSpace
import P.PureShimuraVarieties.DerivativeEstimates.BijDifferentiableOn
import P.PureShimuraVarieties.GaloisActionOnPoints.CenterInvariant
import P.PureShimuraVarieties.GaloisActionOnPoints.LieFderiv
import P.PureShimuraVarieties.HermitianSymmetricDomains.InjMatrix

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.K
open Matrix Complex Filter Topology
open PureShimura.L (idealIdentity idealIdentityIdentity_2 idealIdentityIdentity mulIdentity_4 matrixEqOne matrixIdentity_14 bijectiveSubsetMatrix)
open AutomorphicForms (StarCastGtCondition BasisAevalIdentityCondition adjoinEqA)
open AutomorphicForms.P (subalgebraInProof_6 pullIff powGtMem castGtMembership castGtEqOne mvPolynomialEqSum)
open MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory (natDegreeNeEval analyticAtGtSym_2 morGtBound)
variable {D : Dt} {g : FlipCondition D.n ℝ} {f : DerivationMatrixCondition D} {y : MatrixMvPolynomialCondition D.n ℝ} {k M : ℕ} {γ : memPts D.n}

theorem differentiableOnGt_3 (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) (c : MatrixIsOpenConvexIsConnectedData D) (h : StarCastGtCondition D g) :
    DifferentiableOn ℂ (fun v => c.cd (g *ᵥ c.pt v)) c.Ω := fun v hvImpl => by
  obtain ⟨l, e⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  have e' : ∀ y ∈ D.X, c.cd y = l (D.co D.y₀ y) := fun y hy =>
    (LinearMap.congr_fun e _).symm.trans (congrArg l (c.bij.2 y hy).2.2)
  have a2 : ∀ y ∈ D.X, DifferentiableAt ℝ (fun y => l (D.co D.y₀ y)) y := fun y h =>
    ((natDegreeNeEval (l.restrictScalars ℝ) _).comp (analyticAtGtSym_2 hc ce mvPolynomialEqSum h)).differentiableAt
  have n := c.op.1.mem_nhds hvImpl
  have m := fun x (hx : x ∈ c.Ω) => h.2 _ (c.bij.1 x hx).1
  obtain ⟨m1, prodEqMul, -⟩ := c.bij.2 _ (m v hvImpl)
  have d1 : HasFDerivAt (fun v => g *ᵥ c.pt v) _ v :=
    g.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp v (c.analyticAtGtPolynomial.1 v hvImpl).differentiableAt.hasFDerivAt
  have d2 : DifferentiableAt ℝ (fun v => c.cd (g *ᵥ c.pt v)) v := (DifferentiableAt.comp (f := fun v => g *ᵥ c.pt v) v
    (a2 _ (m v hvImpl)) d1.differentiableAt).congr_of_eventuallyEq (mem_of_superset n fun x hx => e' _ (m x hx))
  have d3 := (c.analyticAtGtPolynomial.1 _ m1).differentiableAt.hasFDerivAt
  have e1 := (HasFDerivAt.comp (g := c.pt) (f := fun v => c.cd (g *ᵥ c.pt v)) v d3 d2.hasFDerivAt).unique
    (d1.congr_of_eventuallyEq (mem_of_superset n fun x hx => (c.bij.2 _ (m x hx)).2.1))
  have e2 := (HasFDerivAt.comp (f := c.pt) _ (a2 _ (c.bij.1 _ m1).1).hasFDerivAt d3).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq (mem_of_superset (c.op.1.mem_nhds m1) fun x hx =>
      (e' _ (c.bij.1 x hx).1).symm.trans (c.bij.1 x hx).2))
  have e3Impl : ∀ w, fderiv ℝ c.pt (c.cd (g *ᵥ c.pt v)) (fderiv ℝ (fun v => c.cd (g *ᵥ c.pt v)) v w) =
      g *ᵥ fderiv ℝ c.pt v w := fun w => congrArg (· w) e1
  refine (morGtBound d2 fun w => Function.LeftInverse.injective (f := fderiv ℝ c.pt (c.cd (g *ᵥ c.pt v)))
    (g := fderiv ℝ (fun y => l (D.co D.y₀ y)) (c.pt (c.cd (g *ᵥ c.pt v)))) (fun w => congrArg (· w) e2)
      ?_).differentiableWithinAt
  rw [e3Impl, c.cr v hvImpl, c.cr _ m1, e3Impl, prodEqMul, mulVec_neg, mulVec_mulVec, mulVec_mulVec, h.1.2]

theorem bijMulVecLinMem (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) (c : MatrixIsOpenConvexIsConnectedData D) (h : StarCastGtCondition D g) (m : f ∈ D.castGtDet) :
    (fun y => f (g *ᵥ y)) ∈ D.castGtDet := by
  obtain ⟨a, C, k, b⟩ := m
  have mm := fun v (hvImpl : v ∈ c.Ω) => c.bij.2 _ (h.2 _ (c.bij.1 v hvImpl).1)
  obtain ⟨A, p, e⟩ := g.mulVecLin.toContinuousLinearMap.bound
  refine ⟨(pullIff c).2 ((((pullIff c).1 a).comp (differentiableOnGt_3 hc ce c h) fun v hvImpl => (mm v hvImpl).1).congr
    fun v hvImpl => congrArg f (mm v hvImpl).2.1.symm), |C| * (1 + A) ^ k, k, fun y hy => (b _ (h.2 _ hy)).trans ?_⟩
  have : ‖g *ᵥ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg C)

theorem mapZeroMemNhds (c : MatrixIsOpenConvexIsConnectedData D) (h : ∀ y ∈ D.X, AnalyticAtCondition_2 D f y) : D.OpensDifferentiableAtToMulData f := (pullIff c).2 fun v hvImpl => by
  obtain ⟨φ, a, b⟩ := h _ (c.bij.1 v hvImpl).1
  have e : ∀ v ∈ c.Ω, D.co D.y₀ (c.pt v) = c.B *ᵥ v := fun v hvImpl => by
    rw [← (c.bij.2 _ (c.bij.1 v hvImpl).1).2.2, (c.bij.1 v hvImpl).2]
  rw [e v hvImpl] at a
  exact (DifferentiableAt.comp (f := c.B.mulVec) v a.differentiableAt
    c.B.mulVecLin.toContinuousLinearMap.differentiableAt).differentiableWithinAt.congr_of_eventuallyEq_of_mem
      (((((c.analyticAtGtPolynomial.1.continuousOn v hvImpl).tendsto_nhdsWithin fun x hx => (c.bij.1 x hx).1).eventually b).and
        self_mem_nhdsWithin).mono fun x h => h.1.trans (congrArg φ (e x h.2))) hvImpl

theorem subringEqIdeal (γ : memPts D.n) : AutomorphicForms.idealInProof D γ k f = idealInProof D (idealIdentity ℝ γ) k f :=
  funext fun y => congrArg (f (arithmeticAction γ y) / D.castGt · y ^ k) (Matrix.ext fun _ _ => (ofReal_intCast _).symm)

theorem comapIdentity_6 {g : FlipCondition D.n ℚ} (h : D.subsemiringDep D g) : StarCastGtCondition D (matrixInProof_4 g) :=
  ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 (bijectiveSubsetMatrix h).1.2), matrixIdentity_14 h.2.2⟩, h.2.2.2⟩

theorem matrixEqOne_35 {g : FlipCondition D.n ℚ} (h : D.subsemiringDep D g) : matrixInProof_4 g * matrixInProof_4 g⁻¹ = 1 :=
  (mulIdentity_4 _ _).symm.trans ((congrArg matrixInProof_4 (mul_nonsing_inv g (Ne.isUnit fun z => (comapIdentity_6 h).1.1.ne_zero
    (((Rat.castHom ℝ).map_det g).symm.trans ((congrArg _ z).trans (map_zero _)))))).trans matrixEqOne)

theorem den {n : ℕ} (A : FlipCondition n ℚ) : (Int.castRingHom ℝ).mapMatrix A.num = (A.den : ℝ) • matrixInProof_4 A := Matrix.ext fun i j => by
  simpa [matrixInProof_4, mul_comm] using
    congrArg (Rat.cast : ℚ → ℝ) ((div_eq_iff (Nat.cast_ne_zero.2 A.den_ne_zero)).1 (A.num_div_den i j))

theorem submoduleZModEqAlg {G : Type} [Group G] {Γ Λ : Subgroup G} (h : Γ.relIndex Λ ≠ 0) :
    ∃ Δ : Set G, Δ.Finite ∧ Δ ⊆ Λ ∧ ∀ γ ∈ Λ, ∃ δ ∈ Δ, γ * δ⁻¹ ∈ Γ := by
  have := Subgroup.index_ne_zero_iff_finite.1 h
  refine ⟨Set.range fun q : Λ ⧸ Γ.subgroupOf Λ => (q.out⁻¹).1, Set.finite_range _,
    Set.range_subset_iff.2 fun q => (q.out⁻¹).2, fun γ a => ⟨_, ⟨QuotientGroup.mk ⟨γ, a⟩⁻¹, rfl⟩, ?_⟩⟩
  simpa [Subgroup.mem_subgroupOf] using
    QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := Γ.subgroupOf Λ) ⟨γ, a⟩⁻¹)).symm

variable (cn : BasisAevalIdentityCondition)
include cn
theorem castGtDistinct (h : StarCastGtCondition D g) (hy : y ∈ D.X) : D.castGt (g.map ofReal) y ≠ 0 ∧
    ∀ G, D.castGt (G * g.map ofReal) y = D.castGt G (g *ᵥ y) * D.castGt (g.map ofReal) y :=
  ((cn D).1 _ (AutomorphicForms.G.StarCastGtCondition.c h) y hy _ (((cn D).2.1 g h).2 y hy)).imp_right And.left

theorem idealIdentity_13 (g' : FlipCondition D.n ℝ) (h : StarCastGtCondition D g) (hy : y ∈ D.X) : idealInProof D g k (idealInProof D g' k f) y = idealInProof D (g' * g) k f y := by
  unfold idealInProof
  rw [mulVec_mulVec, div_div, ← mul_pow, ← (castGtDistinct cn h hy).2]
  exact congrArg (_ / D.castGt · y ^ k) (Matrix.map_mul (f := ofRealHom)).symm

theorem subMemIdeal (hy : y ∈ D.X) : idealInProof D 1 k f y = f y := by
  unfold idealInProof
  rw [one_mulVec, Matrix.map_one _ ofReal_zero ofReal_one, castGtEqOne cn hy, one_pow, div_one]

theorem idealMembership_4 (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) (c : MatrixIsOpenConvexIsConnectedData D) (h : StarCastGtCondition D g) (m : f ∈ D.castGtDet) : idealInProof D g k f ∈ D.castGtDet :=
  powGtMem (bijMulVecLinMem hc ce c h ((subalgebraInProof_6 D).mul_mem m ((subalgebraInProof_6 D).pow_mem (castGtMembership cn (g⁻¹.map ofReal)) k))) fun y hy => by
    have e := (castGtDistinct cn h hy).2 (g⁻¹.map ofReal)
    rw [show g⁻¹.map ofReal * g.map ofReal = 1 from AutomorphicForms.G.continuousAtGtOfReal (nonsing_inv_mul g h.1.1), castGtEqOne cn hy] at e
    unfold idealInProof
    rw [div_eq_mul_inv, ← inv_pow, ← eq_inv_of_mul_eq_one_left e.symm]; rfl

theorem idealIdentity_7 (h : γ ∈ D.subMembership M) : StarCastGtCondition D (idealIdentity ℝ γ) := (cn D).2.2.1 γ (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg h)

theorem subringIdentity_14 (β : memPts D.n) (h : γ ∈ D.subMembership M) (hy : y ∈ D.X) : AutomorphicForms.idealInProof D γ k (AutomorphicForms.idealInProof D β k f) y = AutomorphicForms.idealInProof D (β * γ) k f y := by
  rw [subringEqIdeal, subringEqIdeal, subringEqIdeal, idealIdentity_13 cn _ (idealIdentity_7 cn h) hy, idealIdentityIdentity_2]

theorem invMemNonunitsIff (h : StarCastGtCondition D (idealIdentity ℝ γ)) : ArithmeticActionCondition_2 D.L D.y₀ γ :=
  have mp : ∀ y : MatrixMvPolynomialCondition D.n ℤ, (ad D.L ℤ y).map (Int.castRingHom ℝ) = ad D.L ℝ fun i => y i := fun y =>
    Matrix.ext fun _ _ => by simp [ad, Matrix.sum_apply, -zsmul_eq_mul]
  ⟨fun x => Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective (Matrix.map_mul.trans ((congrArg _ (mp x)).trans
    ((h.1.2 _).trans ((congrArg (· * _) ((congrArg (ad D.L ℝ) (funext fun i =>
      ((Int.castRingHom ℝ).map_mulVec γ.1 x i).symm)).trans (mp _).symm)).trans Matrix.map_mul.symm)))),
    (Set.image_subset_iff.2 h.2).antisymm fun y hy => ⟨_, ((cn D).2.1 _ h).1.2 y hy,
      (mulVec_mulVec _ _ _).trans (by rw [mul_nonsing_inv _ h.1.1, one_mulVec])⟩⟩

theorem conj (lv : F.CanonicalHeightsImpl) {g : FlipCondition D.n ℚ} (h : D.subsemiringDep D g) : ∃ d, 0 < d ∧ ∀ M, ∀ β ∈ D.subMembership (M * d), ∃ β' ∈ D.subMembership M,
    idealIdentity ℝ β' * matrixInProof_4 g = matrixInProof_4 g * idealIdentity ℝ β := by
  have u := matrixEqOne_35 h
  have u' := mul_eq_one_comm.1 u
  refine ⟨g.den * g⁻¹.den, Nat.pos_of_ne_zero (mul_ne_zero g.den_ne_zero g⁻¹.den_ne_zero), fun M β b => ?_⟩
  have key : ∀ β ∈ D.subMembership (M * (g.den * g⁻¹.den)), ∃ T : FlipCondition D.n ℤ, expSym M T 1 ∧
      (Int.castRingHom ℝ).mapMatrix T = matrixInProof_4 g * idealIdentity ℝ β * matrixInProof_4 g⁻¹ := fun β b => by
    choose S hS using (((lv D _).1 β).1 b).2
    refine ⟨1 + M • (g.num * of S * g⁻¹.num), fun i j => ⟨_, by rw [add_sub_cancel_left]; exact nsmul_eq_mul _ _⟩, ?_⟩
    rw [show idealIdentity ℝ β = 1 + ((M : ℝ) * (g.den * g⁻¹.den)) • (Int.castRingHom ℝ).mapMatrix (of S) from Matrix.ext fun i j =>
      (congrArg (Int.cast : ℤ → ℝ) (eq_add_of_sub_eq' (hS i j))).trans (by simp [one_apply]), map_add, map_one, map_nsmul,
      map_mul, map_mul, den, den, mul_add, add_mul, mul_one, u]
    simp only [smul_mul_assoc, mul_smul_comm]
    module
  obtain ⟨T, t1, t2⟩ := key β b
  obtain ⟨T', -, t3Impl⟩ := key _ (inv_mem b)
  have e : T * T' = 1 := Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective
    (show (Int.castRingHom ℝ).mapMatrix _ = (Int.castRingHom ℝ).mapMatrix 1 by
      rw [map_mul, t2, t3Impl, map_one]
      simp only [mul_assoc]
      rw [← mul_assoc (matrixInProof_4 g⁻¹), u', one_mul, ← mul_assoc (idealIdentity ℝ β), (idealIdentityIdentity β).1, one_mul, u])
  exact ⟨⟨T, T', e, mul_eq_one_comm.1 e⟩, ((lv D M).1 _).2 ⟨invMemNonunitsIff cn ((congrArg (StarCastGtCondition D) t2).mpr (AutomorphicForms.G.StarCastGtCondition.mul (AutomorphicForms.G.StarCastGtCondition.mul
    (comapIdentity_6 h) (idealIdentity_7 cn b)) (inv_eq_right_inv u ▸ ((cn D).2.1 _ (comapIdentity_6 h)).1))), t1⟩,
    (congrArg (· * matrixInProof_4 g) t2).trans (by simp only [mul_assoc, u', mul_one])⟩

end PureShimura.GaloisActionOnPoints.K
