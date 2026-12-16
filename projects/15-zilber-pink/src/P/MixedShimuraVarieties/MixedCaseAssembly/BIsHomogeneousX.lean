import P.MixedShimuraVarieties.MixedCaseAssembly.C0Deriv

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.AdelicGaloisAction.DeprecatedSepTheory
open Matrix Complex Set MvPolynomial PureShimura.mvPolynomialInProof_2
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F (evalDistinct)
open SubdomainZilberPink.DiffContDiffOnDifferentiableOnData (closedIffMvPolynomial)
variable {D E : Dt} {κ : Type} [Fintype κ] {M j : ℕ} {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ}

theorem existsSubMembership_4 (lo : mvPolynomialInProof_2.IsCompactSpanBoundCondition) {𝒯} (B : D.Base M θ 𝒯) (m0 : 0 < M) (maxLeMaxRightMap : 3 ∣ M) : ∃ k, SubgroupMemPtsMvPolynomialDerivData D M (D.subMembership M) k θ := by
  obtain ⟨k, mvPolynomialInProof, primeInProof⟩ := B.full
  refine ⟨k * 1, ⟨by omega, m0, maxLeMaxRightMap, ⟨le_rfl, by rw [Subgroup.subgroupOf_self]; infer_instance⟩, fun i =>
    (primeInProof 1 _).2 ⟨X i, isHomogeneous_X ℂ i, fun _ _ => (eval_X i).symm⟩⟩,
    fun y u y' v h => ((B.sep y u y' v).1 h).imp fun γ a => ⟨a.1, y, rfl, a.2⟩, B.imm, fun x u => ?_⟩
  obtain ⟨T, t, t0⟩ := B.model.aevalIdentity_3 x u
  obtain ⟨c, c0, -⟩ := valuationBound (B.model.ne x u)
  have ev : ∀ z : κ → ℂ, eval z (X c * ∏ i ∈ T, X i) = z c * ∏ i ∈ T, z i := fun z => by simp
  refine ⟨1 + T.card, X c * ∏ i ∈ T, X i, by omega, (isHomogeneous_X ℂ c).mul (by
    simpa using IsHomogeneous.prod T X (fun _ => 1) fun i _ => isHomogeneous_X ℂ i), (ev _).trans_ne (mul_ne_zero c0 t0),
    fun ε ε0 => (lo D M κ θ 𝒯 m0 maxLeMaxRightMap B ε ε0).imp fun K a => ⟨a.1, a.2.1, fun y v w n =>
      a.2.2 T t y v (le_of_mul_le_mul_left ?_ (norm_pos_iff.2 n))⟩⟩
  rw [ev, norm_mul, pow_add, pow_one, mul_left_comm] at w
  rw [mul_left_comm, mul_left_comm ε]
  exact w.trans (mul_le_mul_of_nonneg_right (norm_le_pi_norm _ c) (norm_nonneg _))
theorem arithmeticActionIdentity_3 (lv : F.CanonicalHeightsImpl) (m0 : modelInProof_2) {P : ExpSymYData E} (h : ∀ M σ z z' w, 0 < M → 3 ∣ M → P.SrcTgtCoreConditionToRData σ z z' w →
    ∃ R : MatrixMvPolynomialCondition E.n ℝ → MatrixMvPolynomialCondition E.n ℝ → Prop, (∀ x' ∈ E.X, ∃ x, R x x' ∧ P.CoreConditionGeneralPosition σ w M x x') ∧
    ∀ W, submoduleResidueField E M W → ∀ x ∈ E.X, x ∉ W → ∃ f : MatrixMvPolynomialCondition E.n ℝ → ℂ, ∃ f' ∈ E.castGtDet, f x ≠ 0 ∧ (∀ a ∈ W, f a = 0) ∧
      ∀ a a', R a a' → (f a = 0 ↔ f' a' = 0)) : EvalDistinctExpSymCondition P := fun M σ z z' w m1 maxLeMaxRightMap mk W cl => by
  obtain ⟨R, surjectiveMulVec, h⟩ := h M σ z z' w m1 maxLeMaxRightMap mk
  obtain ⟨-, -, -, a⟩ := m0 E P σ z z' w mk
  have key : ∀ x x', P.CoreConditionGeneralPosition σ w M x x' → x' ∈ fixedFieldMemIcc (E.subMembership M) (evalDistinct (P.CoreConditionGeneralPosition σ w M) W) → x ∈ W :=
    fun x x' b ⟨γ, g, y', ⟨y, y1Impl, y2⟩, e⟩ => by
      obtain ⟨δ, d, _, rfl, rfl⟩ := ((a M y y' m1 maxLeMaxRightMap y2).2 x x' b).2 ⟨γ, g, y', rfl, e⟩
      exact inrBoundIdentity.1 cl.2 δ d _ y1Impl
  have sub : evalDistinct (P.CoreConditionGeneralPosition σ w M) W ⊆ E.X := fun x' ⟨_, _, _, b, _⟩ => (P.wf _ _ _ _ b).2.1
  refine ⟨closedIffMvPolynomial.2 ⟨sub, fun x' u n => ?_⟩, inrBoundIdentity.2 fun γ g x' u => ?_⟩
  · obtain ⟨x, b, b'⟩ := surjectiveMulVec x' u
    obtain ⟨f, f', f1, f2, f3Impl, f4⟩ := h W cl x (b'.elim fun _ c => (P.wf _ _ _ _ c.1).1) fun v => n ⟨x, v, b'⟩
    exact ⟨f', f1, fun v => f2 ((f4 x x' b).2 v), fun y' v => (surjectiveMulVec y' (sub v)).elim fun y c =>
      (f4 y y' c.1).1 (f3Impl y (key y y' c.2 (xInclusion _ _ v)))⟩
  · obtain ⟨x, -, b⟩ := surjectiveMulVec _ (arithmeticActionMembership lv g (sub u))
    exact ⟨x, key _ _ b ⟨γ, g, x', u, rfl⟩, b⟩
theorem cjImpl {Q : MvPolynomial κ ℂ} (q : Q.IsHomogeneous j) (σ : ℂ ≃+* ℂ) {x y : κ → ℂ} (h : IdealIndRenameBindData (fun i => σ (x i)) y) :
    eval x Q = 0 ↔ eval y (MvPolynomial.map (σ : ℂ →+* ℂ) Q) = 0 := by
  obtain ⟨s, s0, rfl⟩ := h
  have := map_eval (σ : ℂ →+* ℂ) x Q
  rw [mvPolynomialIdentity_11 (q.map _), mul_eq_zero_iff_left (pow_ne_zero j s0)]
  exact ⟨fun z => this.symm.trans (by rw [z, map_zero]), fun z => σ.injective ((this.trans z).trans (map_zero σ).symm)⟩
theorem prodMembership_16 (h : ∀ i, (fun y => θ y i) ∈ D.castGtDet) (A : Matrix κ κ ℂ) (I : Fin j → κ) :
    (fun y => ∏ l, (A *ᵥ θ y) (I l)) ∈ D.castGtDet :=
  prodDistinct (R := minpolyIdentity D) fun _ _ => sumIdentity_5 fun i _ => mul_mem (minpolyIdentityMembership _) (h i)

theorem psImpl (lv : F.CanonicalHeightsImpl) (lo : mvPolynomialInProof_2.IsCompactSpanBoundCondition) (pd : divisorsImageImage) (lp : SubMembershipMemPtsCondition) (pm : submonoidInProof_3) (m0 : modelInProof_2) (wz : SubgroupSubmoduleCondition_2) (wp : SubgroupZModCondition_3) (equivPerm : SubgroupMemPtsCondition_2) : submoduleInProof_10 :=
    fun g D' ρ π s T t D C => by
  obtain ⟨E, e, p⟩ := pd D D'
  obtain ⟨P, hP⟩ := pm D D' E e p (linExpSym C) T
  refine ⟨E, e, P, p, hP, arithmeticActionIdentity_3 lv m0 fun M σ z z' w m1 maxLeMaxRightMap mk => ?_⟩
  obtain ⟨Λ, k', κ', _, θ', B', a'⟩ := equivPerm g D' ρ π s T t M m1 maxLeMaxRightMap
  have b := (C.base M m1 maxLeMaxRightMap).1
  obtain ⟨k, B⟩ := existsSubMembership_4 lo b m1 maxLeMaxRightMap
  obtain ⟨G, B''⟩ := wp D D' E e p M _ Λ k k' _ _ _ _ B B'
  obtain ⟨x₀, y₀, u, x₁, y₁, u', c, c', -, -, cg⟩ := (hP σ z z' w).1 mk
  obtain ⟨A, -, a⟩ := C.lin M σ x₀ y₀ u m1 maxLeMaxRightMap c
  obtain ⟨A', a'⟩ := a' σ x₁ y₁ u' c'
  obtain ⟨p1, p2⟩ := inlGtInr lp p
  refine ⟨fun x x' => IdealIndRenameBindData (fun i => σ (intermediateFieldIdentity e (fun x (I : Fin k' → _) => ∏ l, C.θ M x (I l))
    (fun x (I : Fin k → _) => ∏ l, θ' x (I l)) x i)) (intermediateFieldIdentity e (fun x (I : Fin k' → _) => ∏ l, (A *ᵥ C.θ M x) (I l))
    (fun x (I : Fin k → _) => ∏ l, (A' *ᵥ θ' x) (I l)) x'), fun z hz => ?_, fun W cl x hx n => ?_⟩
  · obtain ⟨y, y', rfl⟩ := zIdentity_47 e z
    obtain ⟨h1, h2⟩ := (p.2.1 y y').1 hz
    obtain ⟨u₀, -, mk', lieLeNorm⟩ := (m0 D (linExpSym C) σ x₀ y₀ u c).1
    obtain ⟨x, m⟩ := (linExpSym C).tot M _ _ _ _ m1 maxLeMaxRightMap mk' y h1
    obtain ⟨v, d, comapIffValuation⟩ := (lieLeNorm M m1 x y).2 m
    obtain ⟨x', ⟨v', d', hMulEqMulAssoc_2⟩, s', hValueNeZero_29, h'⟩ := a' y' h2
    obtain ⟨s, s0, h⟩ := (a x (C.wf _ _ _ _ d).1).2 y v d comapIffValuation
    refine ⟨degreeOfEqMinpoly e x x', ⟨s ^ k' * s' ^ k, mul_ne_zero (pow_ne_zero _ s0) (pow_ne_zero _ hValueNeZero_29), _root_.funext fun I => ?_⟩,
      fun N => fromBlocksIdentity e (v N) (v' N), (hP _ _ _ _).2 ⟨x, y, v, x', y', v', d, d', rfl, rfl, fun _ _ _ _ => by simp⟩, fun i j => ?_⟩
    · simp only [mulIdentity_345, h, h', Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, map_mul, map_prod]
      ring
    have cbImpl : (M : ℤ) ∣ (fromBlocksIdentity e (v M) (v' M) - fromBlocksIdentity e (u M) (u' M)) i j := by
      obtain ⟨i | i, rfl⟩ := e.surjective i <;> obtain ⟨j | j, rfl⟩ := e.surjective j
      exacts [by simpa [fromBlocksIdentity] using comapIffValuation i j, by simp [fromBlocksIdentity], by simp [fromBlocksIdentity], by simpa [fromBlocksIdentity] using hMulEqMulAssoc_2 i j]
    have := cbImpl.sub (cg M m1 i j)
    simp only [Matrix.sub_apply] at this ⊢
    rwa [sub_sub_sub_cancel_right] at this
  obtain ⟨_, ⟨j, Q, q, -, rfl⟩, f2, f3Impl⟩ := (closedIffMvPolynomial.1 (wz E M G _ _ _ B'' W cl)).2 x hx n
  exact ⟨_, _, mvPolynomialMemMinpolyIdentity (θ := intermediateFieldIdentity e (fun x (I : Fin k' → _) => ∏ l, (A *ᵥ C.θ M x) (I l))
    fun x (I : Fin k → _) => ∏ l, (A' *ᵥ θ' x) (I l)) (fun I => mul_mem (p1.minpolyIdentity (prodMembership_16 b.differentiableAtGtTop A I.1))
      (p2.minpolyIdentity (prodMembership_16 (fun i => (B'.isHomogeneousIdentity.2.2.2.2 i).1) A' I.2))) (MvPolynomial.map (σ : ℂ →+* ℂ) Q), f2, f3Impl,
    fun _ _ => cjImpl q σ⟩

end PureShimura.AdelicGaloisAction.DeprecatedSepTheory
