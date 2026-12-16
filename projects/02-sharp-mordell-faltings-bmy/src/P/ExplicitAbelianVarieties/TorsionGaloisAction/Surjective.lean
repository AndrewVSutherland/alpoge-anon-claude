import P.ExplicitAbelianVarieties.TorsionGaloisAction.FromBlocks
import P.ExplicitAbelianVarieties.TorsionGaloisAction.AddSubgroupExpCondition

section
open ExplicitBounds.RingAutContinuousTheory ExplicitBounds.MvPolynomialIdealCondition_2 ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.IsOpenInterPreimageIsOpenComplTheory ExplicitBounds.ThetaFunctions
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

variable {K F M M' : intermediateFieldAlgebraicClosure_2} {A : IrredInlCondition K} {B : IrredInlCondition F} {e : algebraicClosureInProof →+* ℂ} {ε : ℚ →
    algebraicClosureInProof} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : FinInProof (Fin g) →+ algebraMapAlgebraicClosure A e}
  {j' : FinInProof (Fin g') →+ algebraMapAlgebraicClosure B e} {X : AddMonoidEndSubmoduleAltData M e ε (Fin g)}
    {Y : AddMonoidEndSubmoduleAltData M' e ε (Fin g')}
  {π : ExplicitBoundsCarrier (Fin g) →+ AlgebraMapCarrier A} {π' : ExplicitBoundsCarrier (Fin g') →+ AlgebraMapCarrier B}

theorem MatrixDimKerPullbackData.subalgebraOpensIdentity_12 (h : MatrixDimKerPullbackData A Ω j)
    {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z) (x : Fin g → ℂ) :
    ∃ q : (Fin g → ℂ) → FactorialCarrier (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧ ∀ a a',
      SpecCondition_2 j σ a a' →
      explicitBounds_3 Ω a' = z → ∃ c : ℂ, (fun b => σ (subalgebraOpens_2 4 Ω a b)) = c • q z := by
  classical
  have sg := h.sg
  obtain ⟨U, t, u, N, hu, inlInr_2, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := sg.existsToFunMapAdd
  obtain ⟨Λ, l1, idealInProof_2⟩ := addSubgroupIff_6 sg
  obtain ⟨k1Impl, m, m0, k2Impl⟩ := h.ker
  have ArithmeticSubmoduleMatrixCarrier : ∀ x, N *ᵥ (N⁻¹ *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ (Ne.isUnit inlInr_2), one_mulVec]
  have hEqEvalMap : ∀ x, N⁻¹ *ᵥ (N *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit inlInr_2), one_mulVec]
  have fieldRangeInProof_6 : Function.Surjective j := fun y => by
    obtain ⟨x, rfl⟩ := hu.surj y
    exact ⟨P.symm (N⁻¹ *ᵥ x), by rw [hj, ← hP, P.apply_symm_apply, ArithmeticSubmoduleMatrixCarrier]⟩
  let S := AdditiveOverSpecCarrier_2.toFunAdditive A (σ : ℂ →+* ℂ) (algebraMapIdentity_74 hσ)
  let S' := AdditiveOverSpecCarrier_2.toFunAdditive A (σ.symm : ℂ →+* ℂ)
    (algebraMapIdentity_74 (σ := σ.symm) fun z hz => σ.symm_apply_eq.2 (hσ z hz).symm)
  have hS : ∀ y, (S y).specInProof_2 = specInProof_4 (σ : ℂ →+* ℂ) ≫ y.specInProof_2 := fun _ => rfl
  have hS' : ∀ y, (S' y).specInProof_2 = specInProof_4 (σ.symm : ℂ →+* ℂ) ≫ y.specInProof_2 :=
    fun _ => rfl
  have SSImpl : ∀ y, S (S' y) = y := fun y => AdditiveOverSpecCarrier_2.ext (by
    rw [hS, hS', ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    simp)
  have matrixInProof_91 : ∀ a, ∃ c : ℂ, c ≠ 0 ∧ subalgebraOpens_2 4 Ω a = c • expInProof_24 4 Ω (P a) :=
    fun a =>
    ⟨_, expNeZero _, hP ▸ sg.subalgebraOpensEqExp 4 a⟩
  have sumSubDistribSubEqAddNegGt : ∀ N : Matrix (Fin g) (Fin g) ℂ, Differentiable ℂ fun x : Fin g → ℂ => N *ᵥ x := fun N =>
    (LinearMap.toContinuousLinearMap N.mulVecLin).differentiable
  let A : FinInProof (Fin g) ≃L[ℝ] (Fin g → ℂ) := P.trans (LinearEquiv.toContinuousLinearEquiv
    ((toLinearEquiv' (((m : ℝ) : ℂ) • N) (invertibleOfIsUnitDet _ (by
      rw [det_smul]
      exact (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast m0)) inlInr_2).isUnit))).restrictScalars ℝ))
  have hA : ∀ a, A a = N *ᵥ explicitBounds_3 Ω (m • a) := fun a => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smulFstSmulSndEq_2, mulVec_smul, ← smul_mulVec, ← hP]
    rfl
  choose Q LatticeSubmoduleCondition hQ using fun i k : FactorialCarrier (Fin g) 4 =>
    kerDifferentiable_2 hu (addSubgroupToLinearEquiv A)
    (by
      rintro _ ⟨l, hl, rfl⟩
      exact (congrArg u (hA l)).trans ((hj _).symm.trans (k2Impl l hl)))
    (y := fun z => ![expInProof_24 4 Ω (N⁻¹ *ᵥ z) i,
      expInProof_24 4 Ω (N⁻¹ *ᵥ z) k])
    (differentiable_pi.2 fun r => by
      fin_cases r <;> exact (differentiable_pi.1 idealInProof_2.diff _).comp (sumSubDistribSubEqAddNegGt _))
    (by
      rintro _ ⟨l, hl, rfl⟩
      obtain ⟨c, c1, c2⟩ := continuousIdentity_8 sg (nsmul_mem hl m)
      refine ⟨fun z => c (N⁻¹ *ᵥ z), c1.comp (sumSubDistribSubEqAddNegGt _).continuous, fun z => ?_⟩
      rw [show N⁻¹ *ᵥ (z + _) = N⁻¹ *ᵥ z + explicitBounds_3 Ω (m • l) from by
        rw [mulVec_add, ← hEqEvalMap (explicitBounds_3 Ω _), ← hA]; rfl, c2]
      simp)
  let p := fun i k => MvPolynomial.optionEquivLeft ℂ _ (MvPolynomial.map (σ : ℂ →+* ℂ) (Q i k))
  have p0 : ∀ i k, p i k ≠ 0 := fun i k => by
    rw [map_ne_zero_iff _ (AlgEquiv.injective _),
      map_ne_zero_iff _ (MvPolynomial.map_injective _ σ.injective)]
    exact LatticeSubmoduleCondition i k
  let τ : (Fin g → ℂ) → Fin g → ℂ := fun x i => sectionValueImpl (u x).specInProof_2 U (t i)
  let C := ∏ i : _ × _, (p i.1 i.2).leadingCoeff
  have C0 : C ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Polynomial.leadingCoeff_ne_zero.2 (p0 _ _)
  have finiteIndexInProof_14 := (hu.differentiableAtGtTop U 0).1
  have analyticAtInProof_75 := analyticOnNhdInProof_4 finiteIndexInProof_14 (differentiableOn_pi.2 fun i =>
    (hu.differentiableAtGtTop U (t i)).2)
  have differentiableOnInProof : ∀ c : MvPolynomial (Fin g) ℂ, DifferentiableOn ℂ (fun x => MvPolynomial.eval (τ x) c)
      {x | ⊤ ≤ (u x).specInProof_2 ⁻¹ᵁ U} := fun c x hx => (AnalyticAt.aeval_mvPolynomial
        (fun i => analyticAt_pi_iff.1 (analyticAtInProof_75 x hx) i) c).differentiableAt.differentiableWithinAt
  let W₀ := {x | ⊤ ≤ (u x).specInProof_2 ⁻¹ᵁ U} ∩ (fun x => MvPolynomial.eval (τ x) C) ⁻¹' {0}ᶜ
  have o₁ : IsOpen W₀ := (differentiableOnInProof C).continuousOn.isOpen_inter_preimage finiteIndexInProof_14 isOpen_compl_singleton
  obtain ⟨x₀, hx₀⟩ : W₀.Nonempty := by
    have a1 := (analyticAtInProof_75 0 hu.mem).hasStrictFDerivAt
    have a2 : HasStrictFDerivAt τ (ContinuousLinearEquiv.refl ℂ (Fin g → ℂ) :
        (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) 0 := by
      have : fderiv ℂ τ 0 = _ := hu.deriv.fderiv
      change HasStrictFDerivAt τ (fderiv ℂ τ 0) 0 at a1
      rwa [this] at a1
    obtain ⟨ε, e0, he⟩ := Metric.mem_nhds_iff.1
      (a2.map_nhds_eq_of_equiv ▸ image_mem_map (m := τ) (finiteIndexInProof_14.mem_nhds hu.mem))
    by_contra n
    refine C0 (MvPolynomial.funext_set (fun i => Metric.ball (τ 0 i) ε)
      (fun i => infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ e0)) fun y hy => ?_)
    obtain ⟨x, x1, rfl⟩ := he (show y ∈ _ by rwa [ball_pi _ e0])
    exact by_contra fun c => n ⟨x, x1, c⟩
  let G : AddSubgroup ((Fin g → ℂ) × FinInProof (Fin g)) :=
    { carrier := {r | S (j r.2) = j (P.symm r.1)}
      zero_mem' := by simp
      add_mem' := fun {a b} (a1 : _ = _) (b1Impl : _ = _) => by simp [a1, b1Impl]
      neg_mem' := fun {a} (a1 : _ = _) => by simp [a1] }
  let ev : (Fin g → ℂ) → MvPolynomial (Fin g) ℂ →+* ℂ := fun z => MvPolynomial.eval (τ (N *ᵥ z))
  have e1 : ∀ z, (Pi.evalRingHom _ z).comp (RingHom.pi ev) = ev z := fun _ => rfl
  obtain ⟨q, hq⟩ :=
    existsDifferentiableAt_2 (lawMvPolynomialGt_2
    (subalgebraOpens_15 sg) σ) G (addSubgroupInProof_14 g)
    (fun z => (fieldRangeInProof_6 (S' (j (P.symm z)))).imp fun a ha => (congrArg S ha).trans (SSImpl _))
    (fun a b => by
      obtain ⟨c, c0, hc⟩ := matrixInProof_91 a
      obtain ⟨c', hValueNonneg_32, hc'⟩ := matrixInProof_91 b
      rw [← l1, ← hP, map_sub, ← idealInProof_2.inj]
      refine ⟨fun ⟨d, hd⟩ => ⟨c⁻¹ * (σ.symm d * c'), ?_⟩, fun ⟨d, hd⟩ =>
        ⟨σ (c * d * c'⁻¹), funext fun i => ?_⟩⟩
      · rw [mul_smul, mul_smul, ← hc', eq_inv_smul_iff₀ c0, ← hc]
        exact funext fun i => σ.injective (by simpa using congrFun hd i)
      · simp only [hc, hc', hd, Pi.smul_apply, smul_eq_mul, ← map_mul]
        congr 1
        field_simp)
    (fun a (ha : _ = _) => k1Impl (injectiveInProof_10 _ _ _ (ha.trans (by simp))))
    (isClosed_of_closure_subset fun v hvImpl => by
      by_cases v0 : v = 0
      · exact ⟨0, 0, by simp [v0]⟩
      obtain ⟨z, c, e⟩ := idealInProof_2.yIdentity_16 (y := fun i => σ.symm (v i))
        (fun e => v0 (funext fun i => by simpa using congrFun e i)) fun r d r1 r2 => by
          have k : ∀ y : _ → ℂ, MvPolynomial.eval (fun i => σ (y i)) (MvPolynomial.map σ r) =
              σ (MvPolynomial.eval y r) :=
                fun y => (MvPolynomial.eval₂_eq_eval_map _ _ _).symm.trans
                (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) y r).symm
          have := closure_minimal (t := {y | MvPolynomial.eval y (MvPolynomial.map σ r) = 0}) (by
            rintro _ ⟨a, c, rfl⟩
            obtain ⟨c', -, hc⟩ := matrixInProof_91 a
            refine (evalIdentity_104 (r1.map _) _ _).trans (mul_eq_zero_of_right _
              ((k _).trans ?_))
            rw [hc, evalIdentity_104 r1, show MvPolynomial.eval _ r = 0 from r2 _,
              mul_zero, map_zero])
            (isClosed_eq (MvPolynomial.continuous_eval _) continuous_const) hvImpl
          refine σ.injective (((k _).symm.trans ?_).trans (map_zero σ).symm)
          simpa using this
      obtain ⟨a, rfl⟩ := P.surjective z
      obtain ⟨c', c0, hc⟩ := matrixInProof_91 a
      refine ⟨a, σ (c * c'⁻¹), funext fun i => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, ← map_mul, hc, ← σ.symm_apply_eq, congrFun e i]
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp)
    (W := (fun x => N *ᵥ x) ⁻¹' W₀) (o₁.preimage (sumSubDistribSubEqAddNegGt N).continuous)
    ⟨N⁻¹ *ᵥ x₀, Set.mem_preimage.2 ((ArithmeticSubmoduleMatrixCarrier x₀).symm ▸ hx₀)⟩
    (fun i k => (p i k).map (RingHom.pi ev))
    (fun i k n => by
      rw [Polynomial.coeff_map]
      exact (differentiableOnInProof _).comp (sumSubDistribSubEqAddNegGt N).differentiableOn fun x hx => hx.1)
    (fun i k z hz c => hz.2 (by
      have := congrArg (Polynomial.coeff · (p i k).natDegree) c
      simp only [Polynomial.map_map, e1, Polynomial.coeff_map, Polynomial.coeff_zero] at this
      change ev z C = 0
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (i, k)) this))
    (fun i k z a hz (ha : _ = _) hi => by
      obtain ⟨c, c0, hc⟩ := matrixInProof_91 a
      have m1 : (u (N *ᵥ z)).specInProof_2 = specInProof_4 (σ : ℂ →+* ℂ) ≫
        (u (N *ᵥ explicitBounds_3 Ω a)).specInProof_2 := by
        rw [← hj, ← hS, ha, hj, ← hP, P.apply_symm_apply]
      obtain ⟨v1, v2⟩ :=
        sectionValueIdentity_5 (σ : ℂ →+* ℂ) (u (N *ᵥ explicitBounds_3 Ω a)).specInProof_2 U (m1 ▸ hz.1)
      rw [hc, hP] at hi
      have b := congrArg σ (hQ i k _ v1 (by
        rw [hEqEvalMap]; exact right_ne_zero_of_mul ((map_ne_zero σ).1 hi)))
      rw [Polynomial.eval₂_map, e1, Polynomial.eval₂_eq_eval_map,
        ← MvPolynomial.optionEquivLeft_elim_eval, ← MvPolynomial.eval₂_eq_eval_map]
      refine Eq.trans ?_ ((MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) _ _).symm.trans
        (b.trans (map_zero σ)))
      congr 1
      funext o
      cases o with
      | none => simp [hc, hP, hEqEvalMap, mul_div_mul_left, c0]
      | some n => simp only [τ, m1, v2, Option.elim]; rfl) x
  refine ⟨q, hq.mono fun z hz => ⟨hz.1, fun a a' e1 e2 => hz.2 a ?_⟩⟩
  change _ = j (P.symm z)
  rw [← e2, ← hP, P.symm_apply_apply]
  exact AdditiveOverSpecCarrier_2.ext e1

theorem MatrixDimKerPullbackData.impMono_2 (h : MatrixDimKerPullbackData A Ω j) {σ : RingAut ℂ}
    (hσ : ∀ z ∈ K, σ (e z) = e z) :
    PermEquivPermPhaseData.DifferentiableAtSubalgebraOpens Ω j σ (explicitBoundsAbelianVariety_2 A hσ) :=
      fun x => (h.subalgebraOpensIdentity_12 hσ x).imp fun _ k => k.mono fun _ k =>
  ⟨k.1, fun a a' c => k.2 a a' ((specConditionIff hσ).2 c)⟩

theorem MatrixDimKerPullbackData.surjective (h : MatrixDimKerPullbackData A Ω j) : Function.Surjective j :=
    fun y => by
  obtain ⟨U, t, u, N, hu, inlInr_2, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := h.sg.existsToFunMapAdd
  obtain ⟨x, rfl⟩ := hu.surj y
  exact ⟨P.symm (N⁻¹ *ᵥ x), by rw [hj, ← hP, P.apply_symm_apply, mulVec_mulVec,
    mul_nonsing_inv _ (Ne.isUnit inlInr_2), one_mulVec]⟩

theorem existsExpAlgebraMap_2 (A : IrredInlCondition K) (e : algebraicClosureInProof →+* ℂ)
    (h : topologicalKrullDimUnbotD_3 A = g) :
    ∃ (Ω : _) (j : FinInProof (Fin g) →+ algebraMapAlgebraicClosure A e), MatrixDimKerPullbackData A Ω j := by
  subst h
  obtain ⟨c⟩ := etaleChartSec K A
  obtain ⟨u, hu⟩ := c.exp (e.comp (algebraMap K algebraicClosureInProof))
  have k := explicitBoundsAbelianVariety_3 _ _ _ _ _ _ hu
  obtain ⟨H, h1, h2⟩ := kerMatrix hu k
  obtain ⟨Ω, N, m, -, s, n0, m0, k1Impl, k2Impl, -⟩ := PermEquivPermPhaseData.mIdentity_15 k h1 h2
  obtain ⟨P, hP⟩ := s.existsToFunMapAdd
  rw [← hP] at k1Impl k2Impl
  exact ⟨Ω, (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom, rfl, s,
    ⟨k1Impl, m, m0, k2Impl⟩, _, c.t, u, N, hu, n0, fun a => by rw [← hP]; rfl⟩

end ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

end

end

section
open ExplicitBounds.RingAutContinuousTheory ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.TorusAlgebraization ExplicitBounds.ThetaFunctions
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

variable {K F M M' : intermediateFieldAlgebraicClosure_2} {A : IrredInlCondition K} {B : IrredInlCondition F} {e : algebraicClosureInProof →+* ℂ} {ε : ℚ →
    algebraicClosureInProof} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : FinInProof (Fin g) →+ algebraMapAlgebraicClosure A e}
  {j' : FinInProof (Fin g') →+ algebraMapAlgebraicClosure B e} {X : AddMonoidEndSubmoduleAltData M e ε (Fin g)}
    {Y : AddMonoidEndSubmoduleAltData M' e ε (Fin g')}
  {π : ExplicitBoundsCarrier (Fin g) →+ AlgebraMapCarrier A} {π' : ExplicitBoundsCarrier (Fin g') →+ AlgebraMapCarrier B}

private theorem qIdentity_27 {σ : RingAut ℂ} (k : ∀ z,
    σ (e z) = e z) {Q : algebraMapAlgebraicClosure A e} (h : IsOfFinAddOrder Q) :
    explicitBoundsAbelianVariety_2 A (fun z _ => k z) Q = Q := by
  obtain ⟨m, m₀, q⟩ := h.exists_nsmul_eq_zero
  obtain ⟨P, rfl⟩ :=
    pIdentity_6
    (isAlgebraicAlgebraicClosure explicitBoundsAbelianVariety) rfl m₀.ne' q
  exact hIdentity_4 (RingHom.ext k) _ _ rfl P

theorem MatrixDimKerPullbackData.isOfFinAddOrderInProof_3 (h : MatrixDimKerPullbackData A Ω j) {a} {n : ℕ} (n0 : n ≠ 0)
    (k : n • a ∈ addSubgroupInProof_14 g) : IsOfFinAddOrder (j a) := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m * n, by positivity, by
    rw [← map_nsmul, mul_smul, hm _ k]⟩

theorem MatrixDimKerPullbackData.embeddingInProof_5 (h : MatrixDimKerPullbackData A Ω j) {c : ℂ}
    {θ : ExplicitBoundsCarrier (Fin g) → algebraicClosureInProof} (m : AlgebraicClosureMatrixExpConstrData e Ω c ε θ) {σ : RingAut ℂ}
    (k : ∀ z, σ (e z) = e z) {a a'} (p : explicitBoundsAbelianVariety_2 A (fun z _ => k z) (j a) = j a') :
    EmbeddingInProof.ExplicitBoundsCondition_11 (σ ∘ expInProof_24 4 Ω (explicitBounds_3 Ω a))
      (expInProof_24 4 Ω (explicitBounds_3 Ω a')) := by
  have s := h.sg
  obtain ⟨Λ, -, idealInProof_2⟩ := addSubgroupIff_6 s
  obtain ⟨P, hP⟩ := s.existsToFunMapAdd
  obtain ⟨q, hq⟩ := h.impMono_2 (fun z _ => k z) (P a')
  have n0 : ∀ b, (fun i => σ (subalgebraOpens_2 4 Ω b i)) ≠ 0 :=
    (lawMvPolynomialGt_2 (subalgebraOpens_15 s) σ).ne
  have key : ∀ i l, q (P a') i * expInProof_24 4 Ω (P a') l = q
    (P a') l * expInProof_24 4 Ω (P a') i := fun i l => by
    have c1 := fun i l => ((continuousAt_pi.1 hq.self_of_nhds.1.continuousAt i).mul
      (continuousAt_pi.1 (idealInProof_2.diff (P a')).continuousAt l)).comp P.continuous.continuousAt
    refine tendsto_nhds_unique_of_frequently_eq (c1 i l) (c1 l i)
      (((mem_closure_iff_frequently.1 (denseInProof_9 a')).and_eventually
        (P.continuous.continuousAt.eventually hq)).mono fun b ⟨r, _, w⟩ => ?_)
    obtain ⟨b, rfl⟩ := xIdentity_11 r
    obtain ⟨n, n1, n2Impl⟩ := mNeSubmodule b
    obtain ⟨d, hd⟩ :=
      w _ _ (qIdentity_27 k (h.isOfFinAddOrderInProof_3 n1
      (addSubgroupIffSubmodule_3.2 n2Impl))) (by rw [hP])
    have d0 : d ≠ 0 := fun z => n0 _ (by rw [hd, z, zero_smul])
    have v : ∀ i, subalgebraOpens_2 4 Ω (explicitBounds_6 b) i = c * e (explicitBounds_24 4 ε θ b i) :=
      fun i => by
      rw [← expEqSubalgebraOpens, explicitBounds_24, explicitBounds_24, map_mul, m.ex, m.polynomialMvPolynomial,
        mul_left_comm]
    have v' := s.subalgebraOpensEqExp 4 (explicitBounds_6 b)
    generalize hx : expInProof_3 _ = x at v'
    have e1 := fun i => congrFun hd i
    have e2 := fun i => congrFun v' i
    simp only [v, map_mul, k, Pi.smul_apply, smul_eq_mul, ← hP] at e1 e2
    refine mul_left_cancel₀ (mul_ne_zero d0 (hx ▸ expNeZero _ : x ≠ 0)) ?_
    simp only [Function.comp, Pi.mul_apply]
    rw [mul_mul_mul_comm, mul_mul_mul_comm d x, ← e1, ← e1, ← e2, ← e2]
    ring
  obtain ⟨d, hd⟩ := hq.self_of_nhds.2 a a' p (by rw [hP])
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (idealInProof_2.ne (P a'))
  replace hl : expInProof_24 4 Ω (P a') l ≠ 0 := hl
  have v' := s.subalgebraOpensEqExp 4 a
  generalize hx : expInProof_3 _ = x at v'
  have x0 : σ x ≠ 0 := (map_ne_zero σ).2 (hx ▸ expNeZero _)
  have E : σ ∘ expInProof_24 4 Ω (explicitBounds_3 Ω a) =
      (d * q (P a') l / (σ x * expInProof_24 4 Ω (P a') l)) • expInProof_24 4 Ω
        (explicitBounds_3 Ω a') := funext fun i => by
    have := congrFun hd i
    simp only [v', Pi.smul_apply, smul_eq_mul, map_mul, Function.comp, ← hP] at this ⊢
    field_simp
    linear_combination expInProof_24 4 Ω (P a') l * this + d * key i l
  exact ⟨_, fun z => idealInProof_2.ne (explicitBounds_3 Ω a) (funext fun i => by simpa [z] using congrFun E i), E⟩

theorem MatrixDimKerPullbackData.dimExpGt (h : MatrixDimKerPullbackData A Ω j)
    (h' : MatrixDimKerPullbackData B Ω' j') {c : ℂ} {θ : ExplicitBoundsCarrier (Fin g') →
    algebraicClosureInProof} (m : AlgebraicClosureMatrixExpConstrData e Ω' c ε θ)
    {f : algebraMapAlgebraicClosure A e →+ algebraMapAlgebraicClosure B e} {N : Matrix (Fin g') (Fin g) ℂ}
    (l : ∀ a a', explicitBounds_3 Ω' a' = N *ᵥ explicitBounds_3 Ω a → f (j a) = j' a') {σ : RingAut ℂ}
    (k : ∀ z, σ (e z) = e z) (Q) :
      f (explicitBoundsAbelianVariety_2 A (fun z _ => k z) Q) = explicitBoundsAbelianVariety_2 B (fun z _ => k z) (f Q) := by
  obtain rfl := h.dim
  obtain ⟨U, t, u, L, hu, hLNonneg, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := h.sg.existsToFunMapAdd
  obtain ⟨P', hP'⟩ := h'.sg.existsToFunMapAdd
  obtain ⟨Λ, l1, idealInProof_2⟩ := addSubgroupIff_6 h'.sg
  let p := QuotientAddGroup.mk' Λ
  have em : EmbeddingInProof.SurjectiveDiffDifferentiableLeData p (expInProof_24 4 Ω') :=
    ⟨QuotientAddGroup.mk'_surjective Λ, idealInProof_2.diff, idealInProof_2.ne,
    fun z w => (Iff.trans ⟨fun ⟨c, _, e⟩ => ⟨c, e⟩, fun ⟨c, e⟩ =>
      ⟨c, cNeZero_7 idealInProof_2 e, e⟩⟩
      (idealInProof_2.inj z w)).trans QuotientAddGroup.eq_iff_sub_mem.symm, idealInProof_2.imm,
    idealInProof_2.existsValuationSubringAlgebraMap.imp fun C a => ⟨a.1, fun z => (a.2 z).imp fun w b =>
      ⟨b.1, QuotientAddGroup.eq_iff_sub_mem.2 b.2⟩⟩⟩
  have primrecGtEncode : ∀ a, p (P' a) = 0 ↔ a ∈ addSubgroupInProof_14 g' := fun a =>
    (QuotientAddGroup.eq_zero_iff _).trans (hP' ▸ l1 a)
  obtain ⟨κ, hκ⟩ : ∃ κ : algebraMapAlgebraicClosure B e →+ _, ∀ a, κ (j' a) = p (P' a) :=
    ⟨_, j'.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv h'.surjective)
      ⟨p.comp P'.toLinearEquiv.toAddMonoidHom, fun a ha => (primrecGtEncode a).2 (h'.ker.1 ha)⟩⟩
  obtain ⟨n, n0, hn⟩ := h'.ker.2
  have mulLeCast : ∀ R, κ R = 0 → n • R = 0 := fun R z => by
    obtain ⟨a, rfl⟩ := h'.surjective R
    rw [← map_nsmul, hn a ((primrecGtEncode a).1 ((hκ a).symm.trans z))]
  have valueEqZero_48 : Function.Surjective κ := fun y => by
    obtain ⟨z, rfl⟩ := em.gEqInl y
    exact ⟨j' (P'.symm z), by rw [hκ, P'.apply_symm_apply]⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : _ →+ _, ∀ R, μ (κ R) = κ (explicitBoundsAbelianVariety_2 B (fun z _ => k z) R) :=
    ⟨_, κ.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv valueEqZero_48)
      ⟨κ.comp (explicitBoundsAbelianVariety_2 B fun z _ => k z), fun R z =>
        (congrArg κ (qIdentity_27 k
        (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, n0.bot_lt, mulLeCast R z⟩))).trans z⟩⟩
  have sp := (explicitBoundsAbelianVariety_3 _ _ _ _ _ _ hu).2
  have kf : ∀ x, κ.comp f (u x) = p ((N * L⁻¹) *ᵥ x) := fun x => by
    have := l (P.symm (L⁻¹ *ᵥ x)) (P'.symm ((N * L⁻¹) *ᵥ x)) (by
      rw [← hP, ← hP', P.apply_symm_apply, P'.apply_symm_apply, mulVec_mulVec])
    rw [hj, ← hP, P.apply_symm_apply, mulVec_mulVec, mul_nonsing_inv _ hLNonneg.isUnit,
      one_mulVec] at this
    rw [AddMonoidHom.comp_apply, this, hκ, P'.apply_symm_apply]
  obtain ⟨N', hN⟩ :=
    existsMatrix_23 hu sp em em kf (algebraMapIdentity_74 fun z _ =>
    k z) (m := μ) fun z z' w => by
    obtain ⟨a, rfl⟩ := P'.surjective z
    obtain ⟨a', q⟩ := h'.surjective (explicitBoundsAbelianVariety_2 B (fun z _ => k z) (j' a))
    rw [← hκ, hμ, ← q, hκ] at w
    obtain ⟨x, x0, e1⟩ := h'.embeddingInProof_5 m k q.symm
    obtain ⟨y, y0Impl, e2⟩ := (em.inj _ _).2 w
    rw [← hP'] at e1
    exact ⟨x * y, mul_ne_zero x0 y0Impl, by rw [e1, e2, smul_smul]⟩
  have z := lEqZero_3 sp em.eventuallyNhdsWithinIffMono (L := N'.mulVecLin -
    (N * L⁻¹).mulVecLin) fun x w => by
    rw [LinearMap.sub_apply, map_sub, mulVecLin_apply, mulVecLin_apply,
      ← hN _ x (qIdentity_27 k w),
      ← kf, AddMonoidHom.comp_apply, hμ, qIdentity_27 k (f.isOfFinAddOrder w),
        sub_self]
  obtain ⟨a, rfl⟩ := h.surjective Q
  obtain ⟨x, hx⟩ := hu.surj (explicitBoundsAbelianVariety_2 A (fun z _ => k z) (j ((n : ℝ)⁻¹ • a)))
  have := hN _ x hx.symm
  rw [show N' *ᵥ x = (N * L⁻¹) *ᵥ x from sub_eq_zero.1 (LinearMap.congr_fun z x), ← kf, hx,
    AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hμ, ← sub_eq_zero, ← map_sub] at this
  have := mulLeCast _ this
  simp only [smul_sub, ← map_nsmul, PermEquivPermPhaseData.xIdentity_92 n0] at this
  exact (sub_eq_zero.1 this).symm

end ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

end

end
