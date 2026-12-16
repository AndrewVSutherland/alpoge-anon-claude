import P.EffectiveAbelianVarieties.ComplexUniformization.VanishingIdealEqIdeal
import P.EffectiveAbelianVarieties.ComplexTori.AevalIdentity
import P.EffectiveAbelianVarieties.ComplexTori.BilinFormNsmulRightInjective
import P.EffectiveAbelianVarieties.ComplexTori.LawMvPolynomialGt
import P.EffectiveAbelianVarieties.ComplexTori.ExistsDifferentiableAt
import P.EffectiveAbelianVarieties.ComplexTori.SymEvenTwo
import P.EffectiveAbelianVarieties.ComplexTori.IsOpenDifferentiableOnCondition
import P.EffectiveAbelianVarieties.ComplexTori.KerDifferentiable
import P.EffectiveAbelianVarieties.ComplexTori.IsOpenIsConnectedCondition
import P.EffectiveAbelianVarieties.ComplexTori.PosDecAltData
import P.EffectiveAbelianVarieties.ComplexTori.AllData
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AMemRange
import P.EffectiveAbelianVarieties.ComplexTori.KerDim

open AlgebraicNumberSetting AllData ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ThetaConstants.repEqZero

variable {K F M M' : snocLast} {A : OverSpecGrpGaloisData K} {B : OverSpecGrpGaloisData F} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ EncArrTopEncData A e}
  {j' : V (Fin g') →+ EncArrTopEncData B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : ZmultiplesCarrier (Fin g) →+ AllData.MatrixMvPolynomialMatrixZeroLocus A} {π' : ZmultiplesCarrier (Fin g') →+ AllData.MatrixMvPolynomialMatrixZeroLocus B}

theorem subringInProof_7.differentiableAtGtTop (h : subringInProof_7 A Ω j) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z) (x : Fin g → ℂ) :
    ∃ q : (Fin g → ℂ) → toLexInProof (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧ ∀ a a', IntermediateFieldBaseSubmoduleSum j σ a a' →
      mapsToIdentity Ω a' = z → ∃ c : ℂ, (fun b => σ (inlIdentity 4 Ω a b)) = c • q z := by
  classical
  have sg := h.sg
  obtain ⟨U, t, u, N, hu, inlInr_2, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := sg.algebraMapEqAeval
  obtain ⟨Λ, l1, idealInProof_2⟩ := addSubgroupIff_3 sg
  obtain ⟨k1Impl, m, m0, k2Impl⟩ := h.ker
  have ArithmeticSubmoduleMatrixCarrier : ∀ x, N *ᵥ (N⁻¹ *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ (Ne.isUnit inlInr_2), one_mulVec]
  have hEqEvalMap : ∀ x, N⁻¹ *ᵥ (N *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit inlInr_2), one_mulVec]
  have fieldRangeInProof_6 : Function.Surjective j := fun y => by
    obtain ⟨x, rfl⟩ := hu.surj y
    exact ⟨P.symm (N⁻¹ *ᵥ x), by rw [hj, ← hP, P.apply_symm_apply, ArithmeticSubmoduleMatrixCarrier]⟩
  let S := AllData.Pt.map A (σ : ℂ →+* ℂ) (algebraMapIdentity_24 hσ)
  let S' := AllData.Pt.map A (σ.symm : ℂ →+* ℂ)
    (algebraMapIdentity_24 (σ := σ.symm) fun z hz => σ.symm_apply_eq.2 (hσ z hz).symm)
  have hS : ∀ y, (S y).xIdentity_2 = AllData.specMapImpl (σ : ℂ →+* ℂ) ≫ y.xIdentity_2 := fun _ => rfl
  have hS' : ∀ y, (S' y).xIdentity_2 = AllData.specMapImpl (σ.symm : ℂ →+* ℂ) ≫ y.xIdentity_2 := fun _ => rfl
  have SSImpl : ∀ y, S (S' y) = y := fun y => AllData.Pt.ext (by
    rw [hS, hS', ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    simp)
  have matrixInProof_91 : ∀ a, ∃ c : ℂ, c ≠ 0 ∧ inlIdentity 4 Ω a = c • periodPair 4 Ω (P a) := fun a =>
    ⟨_, valueNeZero_7 _, hP ▸ sg.inlIdentityEqPow 4 a⟩
  have sumSubDistribSubEqAddNegGt : ∀ N : Matrix (Fin g) (Fin g) ℂ, Differentiable ℂ fun x : Fin g → ℂ => N *ᵥ x := fun N =>
    (LinearMap.toContinuousLinearMap N.mulVecLin).differentiable
  let A : V (Fin g) ≃L[ℝ] (Fin g → ℂ) := P.trans (LinearEquiv.toContinuousLinearEquiv
    ((toLinearEquiv' (((m : ℝ) : ℂ) • N) (invertibleOfIsUnitDet _ (by
      rw [det_smul]
      exact (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast m0)) inlInr_2).isUnit))).restrictScalars ℝ))
  have hA : ∀ a, A a = N *ᵥ mapsToIdentity Ω (m • a) := fun a => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smulFstSmulSndEq, mulVec_smul, ← smul_mulVec, ← hP]
    rfl
  choose Q LatticeSubmoduleCondition hQ using fun i k : toLexInProof (Fin g) 4 => kerDifferentiable hu (addSubgroupToLinearEquiv_2 A)
    (by
      rintro _ ⟨l, hl, rfl⟩
      exact (congrArg u (hA l)).trans ((hj _).symm.trans (k2Impl l hl)))
    (y := fun z => ![periodPair 4 Ω (N⁻¹ *ᵥ z) i, periodPair 4 Ω (N⁻¹ *ᵥ z) k])
    (differentiable_pi.2 fun r => by
      fin_cases r <;> exact (differentiable_pi.1 idealInProof_2.diff _).comp (sumSubDistribSubEqAddNegGt _))
    (by
      rintro _ ⟨l, hl, rfl⟩
      obtain ⟨c, c1, c2⟩ := continuousIdentity_6 sg (nsmul_mem hl m)
      refine ⟨fun z => c (N⁻¹ *ᵥ z), c1.comp (sumSubDistribSubEqAddNegGt _).continuous, fun z => ?_⟩
      rw [show N⁻¹ *ᵥ (z + _) = N⁻¹ *ᵥ z + mapsToIdentity Ω (m • l) from by
        rw [mulVec_add, ← hEqEvalMap (mapsToIdentity Ω _), ← hA]; rfl, c2]
      simp)
  let p := fun i k => MvPolynomial.optionEquivLeft ℂ _ (MvPolynomial.map (σ : ℂ →+* ℂ) (Q i k))
  have p0 : ∀ i k, p i k ≠ 0 := fun i k => by
    rw [map_ne_zero_iff _ (AlgEquiv.injective _),
      map_ne_zero_iff _ (MvPolynomial.map_injective _ σ.injective)]
    exact LatticeSubmoduleCondition i k
  let τ : (Fin g → ℂ) → Fin g → ℂ := fun x i => AllData.ev (u x).xIdentity_2 U (t i)
  let C := ∏ i : _ × _, (p i.1 i.2).leadingCoeff
  have C0 : C ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Polynomial.leadingCoeff_ne_zero.2 (p0 _ _)
  have finiteIndexInProof_14 := (hu.differentiableAtGtTop U 0).1
  have analyticAtInProof_75 := analyticOnNhdInProof finiteIndexInProof_14 (differentiableOn_pi.2 fun i => (hu.differentiableAtGtTop U (t i)).2)
  have differentiableOnInProof : ∀ c : MvPolynomial (Fin g) ℂ, DifferentiableOn ℂ (fun x => MvPolynomial.eval (τ x) c)
      {x | ⊤ ≤ (u x).xIdentity_2 ⁻¹ᵁ U} := fun c x hx => (AnalyticAt.aeval_mvPolynomial
        (fun i => analyticAt_pi_iff.1 (analyticAtInProof_75 x hx) i) c).differentiableAt.differentiableWithinAt
  let W₀ := {x | ⊤ ≤ (u x).xIdentity_2 ⁻¹ᵁ U} ∩ (fun x => MvPolynomial.eval (τ x) C) ⁻¹' {0}ᶜ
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
  let G : AddSubgroup ((Fin g → ℂ) × V (Fin g)) :=
    { carrier := {r | S (j r.2) = j (P.symm r.1)}
      zero_mem' := by simp
      add_mem' := fun {a b} (a1 : _ = _) (b1Impl : _ = _) => by simp [a1, b1Impl]
      neg_mem' := fun {a} (a1 : _ = _) => by simp [a1] }
  let ev : (Fin g → ℂ) → MvPolynomial (Fin g) ℂ →+* ℂ := fun z => MvPolynomial.eval (τ (N *ᵥ z))
  have e1 : ∀ z, (Pi.evalRingHom _ z).comp (Pi.ringHom ev) = ev z := fun _ => rfl
  obtain ⟨q, hq⟩ := existsDifferentiableAt (lawMvPolynomialGt (inlIdentity_11 sg) σ) G (addSubgroupInProof g)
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
    (fun a (ha : _ = _) => k1Impl (AllData.injectiveInProof_3 _ _ _ (ha.trans (by simp))))
    (isClosed_of_closure_subset fun v hvImpl => by
      by_cases v0 : v = 0
      · exact ⟨0, 0, by simp [v0]⟩
      obtain ⟨z, c, e⟩ := idealInProof_2.nontrivialTensorProduct (y := fun i => σ.symm (v i))
        (fun e => v0 (funext fun i => by simpa using congrFun e i)) fun r d r1 r2 => by
          have k : ∀ y : _ → ℂ, MvPolynomial.eval (fun i => σ (y i)) (MvPolynomial.map σ r) =
              σ (MvPolynomial.eval y r) := fun y => (MvPolynomial.eval₂_eq_eval_map _ _ _).symm.trans
                (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) y r).symm
          have := closure_minimal (t := {y | MvPolynomial.eval y (MvPolynomial.map σ r) = 0}) (by
            rintro _ ⟨a, c, rfl⟩
            obtain ⟨c', -, hc⟩ := matrixInProof_91 a
            refine (subringMvPolynomial.mvPolynomialIdentity_13 (r1.map _) _ _).trans (mul_eq_zero_of_right _ ((k _).trans ?_))
            rw [hc, subringMvPolynomial.mvPolynomialIdentity_13 r1, show MvPolynomial.eval _ r = 0 from r2 _, mul_zero, map_zero])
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
    (fun i k => (p i k).map (Pi.ringHom ev))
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
      have m1 : (u (N *ᵥ z)).xIdentity_2 = AllData.specMapImpl (σ : ℂ →+* ℂ) ≫ (u (N *ᵥ mapsToIdentity Ω a)).xIdentity_2 := by
        rw [← hj, ← hS, ha, hj, ← hP, P.apply_symm_apply]
      obtain ⟨v1, v2⟩ := SpecIsoNaturalityAppLECompAppLETheory.aevalIdentity_11 (σ : ℂ →+* ℂ) (u (N *ᵥ mapsToIdentity Ω a)).xIdentity_2 U (m1 ▸ hz.1)
      rw [hc, hP] at hi
      have b := congrArg σ (hQ i k _ v1 (by
        rw [hEqEvalMap]; exact right_ne_zero_of_mul ((map_ne_zero σ).1 hi)))
      rw [Polynomial.eval₂_map, e1, Polynomial.eval₂_eq_eval_map,
        ← MvPolynomial.optionEquivLeft_elim_eval, ← MvPolynomial.eval₂_eq_eval_map]
      refine Eq.trans ?_ ((MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) _ _).symm.trans (b.trans (map_zero σ)))
      congr 1
      funext o
      cases o with
      | none => simp [hc, hP, hEqEvalMap, mul_div_mul_left, c0]
      | some n => simp only [τ, m1, v2, Option.elim]; rfl) x
  refine ⟨q, hq.mono fun z hz => ⟨hz.1, fun a a' e1 e2 => hz.2 a ?_⟩⟩
  change _ = j (P.symm z)
  rw [← e2, ← hP, P.symm_apply_apply]
  exact AllData.Pt.ext e1

theorem subringInProof_7.FinrankIdentityCondition_2 (h : subringInProof_7 A Ω j) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z) :
    J.DifferentiableAtInlIdentityCondition Ω j σ (cjImpl A hσ) := fun x => (h.differentiableAtGtTop hσ x).imp fun _ k => k.mono fun _ k =>
  ⟨k.1, fun a a' c => k.2 a a' ((ExtBasisNsmulRightInjectiveTheory.iffXIdentity hσ).2 c)⟩

theorem subringInProof_7.gEqInl (h : subringInProof_7 A Ω j) : Function.Surjective j := fun y => by
  obtain ⟨U, t, u, N, hu, inlInr_2, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := h.sg.algebraMapEqAeval
  obtain ⟨x, rfl⟩ := hu.surj y
  exact ⟨P.symm (N⁻¹ *ᵥ x), by rw [hj, ← hP, P.apply_symm_apply, mulVec_mulVec,
    mul_nonsing_inv _ (Ne.isUnit inlInr_2), one_mulVec]⟩

theorem existsIsAlgebraic_3 (A : OverSpecGrpGaloisData K) (e : AlgebraicNumbers →+* ℂ) (h : AllData.dim A = g) :
    ∃ (Ω : _) (j : V (Fin g) →+ EncArrTopEncData A e), subringInProof_7 A Ω j := by
  subst h
  obtain ⟨c⟩ := dimImp K A
  obtain ⟨u, hu⟩ := c.exp (e.comp (algebraMap K AlgebraicNumbers))
  have k := allData _ _ _ _ _ _ hu
  obtain ⟨H, h1, h2⟩ := degreeLeGenus hu k
  obtain ⟨Ω, N, m, -, s, n0, m0, k1Impl, k2Impl, -⟩ := J.mIdentity_14 k h1 h2
  obtain ⟨P, hP⟩ := s.algebraMapEqAeval
  rw [← hP] at k1Impl k2Impl
  exact ⟨Ω, (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom, rfl, s,
    ⟨k1Impl, m, m0, k2Impl⟩, _, c.t, u, N, hu, n0, fun a => by rw [← hP]; rfl⟩

end ThetaConstants.repEqZero

end
