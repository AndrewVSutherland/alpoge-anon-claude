import P.SpecialClosureComplexity.AdicGaloisRepresentations.FiniteSpectrumSpectrum
import P.SpecialClosureComplexity.AdicGaloisRepresentations.PrimeIntermediateFieldCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.A.K
open Matrix PureShimura.L Module Polynomial
open PureShimura.SpecialClosureComplexity (adjoinFiniteDimensional wt rangeIdentity_2 inlEqMvPolynomial IsComplToBilinCondition isMaximalIffAlgebraMap PlaceSubmoduleCondition LieSubCondition_3 ColIdentityCharpolyCondition)
open Algebra (adjoin)
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K] {A M N : FlipCondition n K} {V W I minimalInProof_3 : adjoinFiniteDimensional n K} {a b c s h u v w x y z : MatrixMvPolynomialCondition n K}
  {J : MatrixMvPolynomialCondition n ℝ} (hJImpl : J ∈ pts L)
theorem lift (G : ℤ → adjoinFiniteDimensional n K) {l : ℤ} (e : ∀ k, l ≤ k → G k ≤ ⊥) (f : ∀ k, ∀ v ∈ G k, ad L K h *ᵥ v - (k : K) • v ∈ G (k + 1)) (k : ℤ) :
    G k ≤ subgroupInProof_4 L h (k ≤ ·) := by
  obtain t | t := le_total l k
  · exact (e k t).trans bot_le
  induction k, t using Int.le_induction_down with
  | base => exact (e l le_rfl).trans bot_le
  | pred k _ ih =>
    intro v m
    obtain ⟨w, w1Impl, w2Impl⟩ := vMemW ((subgroupInProof_4 L h (k - 1 ≤ ·)).map (evalFinrankIdentity L h - ((k - 1 : ℤ) : K) • .id)) (fun i t w g =>
      ⟨((i : K) - (k - 1 : ℤ))⁻¹ • w, Submodule.smul_mem _ _ (vMemSubgroup_2 (by omega) g), by
        rw [map_smul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, show evalFinrankIdentity L h w = _ from g, ← sub_smul,
          inv_smul_smul₀ (sub_ne_zero.2 (Int.cast_injective.ne (by omega)))]⟩)
      (ih (by simpa only [sub_add_cancel] using f _ v m))
    replace w2Impl : ad L K h *ᵥ w - ((k - 1 : ℤ) : K) • w = _ := w2Impl
    rw [← sub_add_cancel v w]
    exact add_mem (vMemSubgroup_2 le_rfl (by rw [mulVec_sub]; linear_combination (norm := module) -w2Impl)) w1Impl
omit [CharZero K] in
theorem polynomialIdentity_2 {k : ℤ} (m : v ∈ subgroupInProof_4 L h (k ≤ ·)) : ad L K h *ᵥ v - (k : K) • v ∈ subgroupInProof_4 L h (k + 1 ≤ ·) :=
  vMemW ((subgroupInProof_4 L h (k + 1 ≤ ·)).comap (evalFinrankIdentity L h - (k : K) • LinearMap.id (R := K) (M := MatrixMvPolynomialCondition n K))) (fun i t w g => by
    rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, show evalFinrankIdentity L h w = _ from g, ← sub_smul]
    obtain rfl | t := t.eq_or_lt
    exacts [by rw [sub_self, zero_smul]; exact zero_mem _, Submodule.smul_mem _ _ (vMemSubgroup_2 t g)]) m
variable (L h) in
theorem elimIff : ∃ π ∈ adjoin K {ad L K h}, (∀ x ∈ subgroupInProof_4 L h (0 ≤ ·), ad L K h *ᵥ π *ᵥ x = 0 ∧ x - π *ᵥ x ∈ subgroupInProof_4 L h (· > 0)) ∧
    ∀ x y, ad L K h *ᵥ y = 0 → x - y ∈ subgroupInProof_4 L h (· > 0) → π *ᵥ x = y := by
  obtain ⟨π, p1, p2⟩ := continuousLinearMapProj L h (· = 0)
  refine ⟨π, p1, fun x m => ⟨valueEqZero_461 (fun _ => And.right) (p2 _ x m).1, vMemSubgroup_3 (fun i t => by omega) (p2 _ x m).2⟩, fun x y e m => ?_⟩
  rw [← sub_add_cancel x y, mulVec_add, show π *ᵥ (x - y) = 0 from vMemW ⊥ (fun i t => by omega) (p2 _ _ m).1, zero_add]
  exact (sub_eq_zero.1 (vMemW ⊥ (fun i t => by omega) (p2 (· = 0) y (vMemSubgroup rfl e)).2)).symm
include hJImpl
theorem existsLetILieSubalgebra (i : idealMvPolynomial_6 L I) (d : matrixInProof_16 (ad L K a)) (measureInProof_2 : a ∈ I) (f : rangeIdentity_2 L h = ⊤) (m : a ∈ subgroupInProof_4 L h (0 ≤ ·)) : ∃ h' ∈ I, rangeIdentity_2 L h' = ⊤ ∧
    ad L K h' *ᵥ a = 0 ∧ ∀ k, subgroupInProof_4 L h (k ≤ ·) ⊓ I ≤ subgroupInProof_4 L h' (k ≤ ·) := by
  obtain ⟨M, m1, prodEqMul⟩ := d.oneLtLog
  have u : M *ᵥ ad L K a *ᵥ h ∈ subgroupInProof_4 L h (1 ≤ ·) := adjoinLeSubmodule m1 (fun v => subgroupMembership_7 (fun i j s t => by omega) m) _ (by
    rw [mulVecDotProductEq]; simpa using polynomialIdentity_2 m)
  obtain ⟨h', h1, h2⟩ := subIdentity_143 hJImpl i (h - M *ᵥ ad L K a *ᵥ h)
  have e : ∀ w ∈ I, ad L K h' *ᵥ w = ad L K (h - M *ᵥ ad L K a *ᵥ h) *ᵥ w := fun w t => by
    rw [eq_comm, ← sub_eq_zero, ← sub_mulVec, ← subIdentity, (h2 w t).2]
  obtain ⟨l, g⟩ := eigenspaceEqBot (ad L K h).mulVecLin
  have k := lift (L := L) (h := h') (fun k => subgroupInProof_4 L h (k ≤ ·) ⊓ I) (l := l) (fun k t => inf_le_left.trans
    (iSup₂_le fun j s => (g j (by omega)).le)) fun k v t => ⟨by
      rw [e v t.2, subIdentity, sub_mulVec, sub_right_comm]
      exact sub_mem (polynomialIdentity_2 t.1) (subgroupMembership_7 (fun i j s t => by omega) u t.1), sub_mem (i _ v t.2) (I.smul_mem _ t.2)⟩
  refine ⟨h', h1, Submodule.eq_top_iff'.2 fun v => rangeIdentityIffSubgroup.2 ?_, (e a measureInProof_2).trans (valueEqZero_82 (prodEqMul h).1), k⟩
  obtain ⟨w, w1Impl, w2Impl⟩ := subIdentity_143 hJImpl i v
  rw [← sub_add_cancel v w]
  exact add_mem (vMemSubgroup trivial (valueEqZero_82 (w2Impl h' h1).2)) (vMemSubgroup_3 (fun _ _ => trivial) (k (-l) ⟨vMemW _ (fun j _ x s =>
    (le_or_gt (-l : ℤ) j).elim (fun t => vMemSubgroup_2 t s) fun t => (g j (by omega)).le.trans bot_le (End.mem_eigenspace_iff.2 s))
    (subgroupGtTrue f w), w1Impl⟩))
omit hJImpl
theorem measureValuationBound : LieSubCondition_3 := by
  rintro n L K _ _ _ I ⟨J, hJImpl⟩ hI minimalInProof_3 lt a measureInProof_2 s - sp valuationBound
  have i := topIff_5.1 hI.prop.2
  have d := matrixInProof_204 sp
  have valuationIdentity_7 := isNilpotentEqZero hJImpl i d lt.le measureInProof_2 valuationBound (s a measureInProof_2)
  have ta : ∀ t ∈ inrInl L I a, ad L K a *ᵥ t = 0 := fun s m => valueEqZero_82 (valueEqZero_130 hJImpl m.2 (valueEqZero_5 a))
  have b1Impl : ∀ x ∈ minimalInProof_3 ⊔ inrInl L I a, ∀ y ∈ minimalInProof_3 ⊔ inrInl L I a, ad L K x *ᵥ y ∈ minimalInProof_3 := fun x e' y f' => by
    obtain ⟨x, e, t, g, rfl⟩ := Submodule.mem_sup.1 e'
    obtain ⟨y, f, u, k, rfl⟩ := Submodule.mem_sup.1 f'
    rw [addIdentity_2, add_mulVec, mulVec_add, mulVec_add, valueEqZero_130 hJImpl g.2 (ta u k), add_zero, mulVecDotProductEq x u]
    exact add_mem (add_mem (s x e y f) (neg_mem (adjoinLeSubmodule k.2 (s a measureInProof_2) x e))) (adjoinLeSubmodule g.2 (s a measureInProof_2) y f)
  have l1 : minimalInProof_3 ≤ minimalInProof_3 ⊔ inrInl L I a := le_sup_left
  have l2Impl : inrInl L I a ≤ minimalInProof_3 ⊔ inrInl L I a := le_sup_right
  have expLeNorm : minimalInProof_3 ⊔ inrInl L I a ≤ I := sup_le lt.le inf_le_left
  have logLeMul : minimalInProof_3 ⊔ inrInl L I a = minimalInProof_3 ⊔ Submodule.span K (isMaximalIffAlgebraMap L I a) := congrArg _ (Submodule.span_eq (inrInl L I a)).symm
  generalize minimalInProof_3 ⊔ inrInl L I a = H at valuationIdentity_7 b1Impl l1 l2Impl expLeNorm logLeMul
  have b2Impl := fun x e y f => l1 (b1Impl x e y f)
  obtain ⟨o, oneMemPow, powBoundInProof⟩ := submoduleEqV (K := K) hJImpl
  replace oneMemPow : ∀ V z, z ∈ o V ↔ ∀ x ∈ V, subalgebraInProof_15 L x z = 0 := oneMemPow
  have finrankEqProd : ∀ w, (∀ x ∈ H, ad L K w *ᵥ x ∈ H) → ∀ x ∈ H ⊓ o H, ad L K w *ᵥ x ∈ H ⊓ o H := fun w e x f =>
    ⟨e x f.1, (oneMemPow _ _).2 fun y g => neg_eq_zero.1 ((mulIdentity_83 w y x).symm.trans ((oneMemPow _ x).1 f.2 _ (e y g)))⟩
  obtain ⟨M, m1, prodEqMul⟩ := d.oneLtLog
  have heightLeExp := fun x e => adjoinLeSubmodule m1 (b2Impl a (l1 measureInProof_2)) x e
  have matrixInProof_6 := fun x e => adjoinLeSubmodule m1 (finrankEqProd a (b2Impl a (l1 measureInProof_2))) x e
  have nz : ∀ w, (∀ x ∈ H, ad L K w *ᵥ x ∈ H) → ad L K a *ᵥ w = 0 → ∀ x ∈ H ⊓ o H ⊓ LinearMap.ker (evalFinrankIdentity L a),
      ad L K w *ᵥ x ∈ H ⊓ o H ⊓ LinearMap.ker (evalFinrankIdentity L a) := fun w e f x g => ⟨finrankEqProd w e x g.1, show ad L K a *ᵥ ad L K w *ᵥ x = 0 by
    rw [arithmeticEqMvPolynomial, f, show ad L K a *ᵥ x = 0 from g.2, valueEqZero, zero_mulVec, mulVec_zero, add_zero]⟩
  obtain ⟨h₀, h1, h2, h3⟩ := neIffZeroApplyEq hJImpl (V := H ⊓ o H) (fun x e => finrankEqProd x (b2Impl x e.1)) fun z e => isNilpotentInProof_3 hJImpl (b2Impl z e.1) fun w f => by
    have subringInProof_25 : ad L K a *ᵥ w ∈ H := by rw [mulVecDotProductEq]; exact neg_mem (f a (l1 measureInProof_2))
    have z0 := sub_mem e (matrixInProof_6 _ (finrankEqProd a (b2Impl a (l1 measureInProof_2)) z e))
    have := engelBound (V := H ⊓ o H ⊓ LinearMap.ker (evalFinrankIdentity L a)) (fun x g => nz x (b2Impl x g.1.1) g.2) (fun x g => by
      obtain ⟨t, t1, t2, t3Impl⟩ := valuationIdentity_7 x g.1.1 g.2
      rwa [sEqZero_8 hJImpl i d t1 fun u k => by simpa [mulIdentityNegZeroEq t, (oneMemPow _ x).1 g.1.2 u (l2Impl k)] using t3Impl u (l2Impl k), sub_zero] at t2)
      (nz _ (fun x g => by rw [subIdentity, sub_mulVec]; exact sub_mem (f x g) (b2Impl _ (heightLeExp _ subringInProof_25) x g)) (prodEqMul w).1) ⟨z0, (prodEqMul z).1⟩
    rw [map_sub (subalgebraInProof_15 L), LinearMap.sub_apply, (oneMemPow _ _).1 z0.2 _ (heightLeExp _ subringInProof_25), sub_zero, map_sub, (prodEqMul z).2, sub_eq_add_neg, ← mulIdentity_83,
      (oneMemPow _ _).1 (matrixInProof_6 z e).2 _ subringInProof_25, add_zero] at this
    exact this
  obtain ⟨h, g1, g2, continuousLinearMapInProof, subgroupInProof_2⟩ := existsLetILieSubalgebra hJImpl i d (lt.le measureInProof_2) h1 (h3 a (finrankEqProd a (b2Impl a (l1 measureInProof_2))))
  have hg : ∀ x ∈ H, x ∈ subgroupInProof_4 L h (0 ≤ ·) := fun x e => subgroupInProof_2 0 ⟨h3 x (finrankEqProd x (b2Impl x e)), expLeNorm e⟩
  have coeffIffRange : ∀ x ∈ H ⊓ o H, x ∈ subgroupInProof_4 L h (· > 0) := fun x e => subgroupInProof_2 1 ⟨h2 e, expLeNorm e.1⟩
  obtain ⟨π, p1, p2, p3Impl⟩ := elimIff L h
  have primrecGtPair := fun x e => p2 x (hg x e)
  have primrecGt : ∀ x ∈ H, π *ᵥ x ∈ subgroupInProof_4 L h (0 ≤ ·) := fun x e => vMemSubgroup le_rfl (primrecGtPair x e).1
  have polynomialMvPolynomial : ∀ t ∈ inrInl L I a, ad L K h *ᵥ t = 0 := fun t e => valueEqZero_82 (valueEqZero_130 hJImpl e.2 (valueEqZero_82 continuousLinearMapInProof))
  refine ⟨h, H.map π.mulVecLin, ⟨g1, g2, ?_, fun e => lt.not_ge fun x f => (powBoundInProof minimalInProof_3).le ((oneMemPow _ x).2 fun z g => ?_), ?_⟩,
    ⟨fun x e => Submodule.mem_sup.2 ⟨_, ⟨x, l1 e, rfl⟩, _, (primrecGtPair x (l1 e)).2, add_sub_cancel _ _⟩, ?_⟩, ?_, sp,
    fun b => ⟨fun e => ⟨⟨b, l2Impl e, p3Impl b b (polynomialMvPolynomial b e) (by rw [sub_self]; exact zero_mem _)⟩, ta b e⟩, ?_⟩,
    fun t e => sMemW hJImpl (d.subringLinearMap e.2) fun u f g => Submodule.subset_span ⟨⟨iccMembership_2 hJImpl i e.1 f, nMemAdjoin e.2 f⟩, g⟩⟩
  · rintro _ ⟨x, e, rfl⟩
    exact ⟨adjoinLeSubmodule p1 (i h) x (expLeNorm e), End.mem_eigenspace_iff.2 ((primrecGtPair x e).1.trans (by simp))⟩
  · have ih : ∀ y ∈ I, y ∈ H := fun y k₀ => by
      obtain ⟨y, k, rfl⟩ := e.ge k₀
      obtain ⟨w, k', t⟩ := e.ge (expLeNorm k)
      rwa [mulVecLin_apply, p3Impl y y (by rw [← t]; exact (primrecGtPair w k').1) (by rw [sub_self]; exact zero_mem _)]
    obtain ⟨u, u1, primrecGtUnpair⟩ := subIdentity_143 hJImpl i z
    obtain rfl := wEqZero_4 hJImpl i u1 fun y k => valueEqZero_82 (wEqZero_6 hJImpl i _ (i y u u1) fun w t => by
      have := (primrecGtUnpair _ (i y w t)).1
      rwa [map_sub, LinearMap.sub_apply, mulIdentityNegZeroEq, (oneMemPow _ z).1 g _ (b1Impl y (ih y k) w (ih w t)), zero_sub, ← mulIdentity_83] at this)
    simpa using (primrecGtUnpair x f).1
  · rintro _ ⟨x, e, rfl⟩ _ ⟨y, f, rfl⟩
    refine ⟨_, b2Impl x e y f, p3Impl _ (ad L K (π *ᵥ x) *ᵥ π *ᵥ y) (by
      rw [arithmeticEqMvPolynomial, (primrecGtPair x e).1, (primrecGtPair y f).1, valueEqZero, zero_mulVec, mulVec_zero, add_zero]) ?_⟩
    rw [← sub_add_sub_cancel _ (ad L K (π *ᵥ x) *ᵥ y), ← sub_mulVec, ← subIdentity, ← mulVec_sub]
    exact add_mem (subgroupMembership_7 (fun i j s t => by omega) (primrecGtPair x e).2 (hg y f)) (subgroupMembership_7 (fun i j s t => by omega) (primrecGt x e) (primrecGtPair y f).2)
  · rintro _ ⟨x, e, rfl⟩
    exact Submodule.mem_sup.2 ⟨x, logLeMul.le e, _, neg_mem (primrecGtPair x e).2, by rw [neg_sub, add_sub_cancel]; rfl⟩
  · rintro _ ⟨x, e, rfl⟩ f
    refine p3Impl x 0 (mulVec_zero _) (by
      rw [sub_zero]
      refine coeffIffRange x ⟨e, (oneMemPow _ x).2 fun y g => ?_⟩
      rw [← sub_add_cancel x (π *ᵥ x), map_add, valueEqZero_695 (fun i j s t => by omega) (hg y g) (primrecGtPair x e).2, ← sub_add_cancel y (π *ᵥ y),
        map_add, LinearMap.add_apply, valueEqZero_695 (fun i j s t => by omega) (primrecGtPair y g).2 (primrecGt x e), zero_add, zero_add, mulIdentityNegZeroEq]
      exact f _ ⟨y, g, rfl⟩)
  · rintro ⟨⟨x, e, rfl⟩, f : ad L K a *ᵥ π *ᵥ x = 0⟩
    have x0 := sub_mem e (heightLeExp _ (b2Impl a (l1 measureInProof_2) x e))
    obtain ⟨t, t1, -, t3Impl⟩ := valuationIdentity_7 _ x0 (prodEqMul x).1
    have elimMono := fun v => subgroupMembership_7 (r := (· > 0)) (q := (· > 0)) (y := v) (fun i j s t => by omega) (hg a (l1 measureInProof_2))
    have := adjoinLeSubmodule m1 elimMono _ (elimMono _ (primrecGtPair x e).2)
    rw [mulVec_sub (ad L K a), f, sub_zero] at this
    rwa [mulVecLin_apply, p3Impl x t (polynomialMvPolynomial t t1) (by
      rw [← sub_add_cancel (x - t) (M *ᵥ ad L K a *ᵥ x), sub_right_comm]
      exact add_mem (coeffIffRange _ ⟨sub_mem x0 (l2Impl t1), (oneMemPow _ _).2 t3Impl⟩) this)]

theorem measureTor : SpecialClosureComplexity.ColIdentityCharpolyCondition_2 := by
  rintro n L K _ _ _ I ⟨J, hJImpl⟩ - minimalInProof_3 a measureInProof_2 h V ⟨⟨-, -, v1, -, s⟩, ⟨le, -⟩, nd, sp, tor, -⟩ b m'
  obtain ⟨b, m, u, u1, rfl⟩ := Submodule.mem_sup.1 (le m')
  have s0 : AtTopCondition L (b + u) b := submoduleInProof_312 (vMemSubgroup_2 le_rfl (End.mem_eigenspace_iff.1 (v1 m).2)) (by rwa [add_sub_cancel_left])
  have avImpl := s a ((tor a).1 ⟨measureInProof_2, Algebra.self_mem_adjoin_singleton K _⟩).1
  obtain ⟨t, t1, t2, t3Impl⟩ := idealMemAdjoin hJImpl (matrixInProof_204 sp)
  obtain ⟨c, c1, c2, c3Impl⟩ := adjoinMembership_9 hJImpl b
  obtain ⟨t', r1, r2, addBound⟩ := idealMemAdjoin hJImpl c2
  have comapIffValuation := adjoinLeSubmodule c1 (s b m)
  have cbImpl := valueEqZero_130 hJImpl c1 (valueEqZero_5 b)
  have c0 := valueEqZero_130 hJImpl r1 (valueEqZero_5 c)
  obtain ⟨w, w1Impl, w2Impl⟩ := mulEqSubring s nd comapIffValuation
  have nlImpl : IsNilpotent (ad L K (c - w)) := isNilpotentInProof_3 hJImpl (N := V) (fun x e => by rw [(w2Impl x e).2]; exact zero_mem _) fun z e => by
    obtain ⟨y, y1Impl, y2⟩ := mulEqSubring s nd e
    have := valueEqZero_214 (x := z - y) (by rw [mulVec_sub, (y2 b m).2, valueEqZero_82 (valueEqZero_130 hJImpl c1 (valueEqZero_82 (y2 b m).2)), sub_self]) c3Impl
    rw [map_sub, (y2 b m).1, zero_sub, neg_eq_zero] at this
    show subalgebraInProof_15 L z (c - w) = 0
    rw [← sub_add_cancel z y, map_add, LinearMap.add_apply, mulIdentityNegZeroEq y, (w2Impl y y1Impl).1, map_sub, this, (y2 w w1Impl).1, sub_self, add_zero]
  obtain ⟨o, oneMemPow, powBoundInProof⟩ := submoduleEqV (K := K) hJImpl
  replace oneMemPow : ∀ V z, z ∈ o V ↔ ∀ x ∈ V, subalgebraInProof_15 L x z = 0 := oneMemPow
  obtain ⟨π, -, p2, -⟩ := elimIff L t'
  obtain ⟨x, ⟨x1, x2Impl⟩, y, ⟨-, y2⟩, rfl⟩ := Submodule.mem_sup.1 ((powBoundInProof (V ⊓ subgroupInProof_4 L t (0 ≤ ·) ⊔ V ⊓ subgroupInProof_4 L t' (· > 0))).le ((oneMemPow _ w).2
    fun z e => by
      obtain ⟨v, f, g⟩ := subEqZero_6 V nd z
      replace g : ∀ x ∈ V, subalgebraInProof_15 L z x = subalgebraInProof_15 L v x := fun x k => by rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]; exact g x k
      have k := fun x k k' => (g x k).symm.trans ((mulIdentityNegZeroEq z x).trans ((oneMemPow _ z).1 e x k'))
      have n1 := isNilpotentInProof_11 (matrixInProof_78 t2 nd (adjoinLeSubmodule t1 avImpl) f fun x i j => k x i (Submodule.mem_sup_left ⟨i, vMemSubgroup_3 (fun i j => by omega) j⟩))
      obtain ⟨q1Impl, q2Impl⟩ := p2 v (matrixInProof_78 r2 nd (adjoinLeSubmodule r1 comapIffValuation) f fun x i j =>
        k x i (Submodule.mem_sup_right ⟨i, vMemSubgroup_3 (fun i j => by omega) j⟩))
      have := (w2Impl v f).1
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at this
      rw [g w w1Impl, mulIdentityNegZeroEq, ← this, ← sub_add_cancel v (π *ᵥ v), map_add, valueEqZero_695 (p := (· = 0)) (fun i j s t => by omega) (vMemSubgroup rfl c0) q2Impl,
        valueEqZero_214 (addBound _ q1Impl) (isNilpotentIffCharpoly.2 ((submoduleInProof_312 (vMemSubgroup le_rfl q1Impl) q2Impl).ad.symm.trans (isNilpotentIffCharpoly.1 n1))), add_zero]))
  obtain ⟨π, p1, p2, -⟩ := elimIff L t
  exact ⟨π *ᵥ x, (tor _).2 ⟨adjoinLeSubmodule p1 (adjoinLeSubmodule t1 avImpl) x x1, t3Impl _ (p2 x x2Impl).1⟩, s0.trans ((submoduleMemSpanSingleton hJImpl cbImpl c3Impl).trans
    ((submoduleInProof_312 (y := c - y) (vMemSubgroup le_rfl c0) (by rw [sub_sub_cancel_left]; exact neg_mem y2)).symm.trans ((submoduleMemSpanSingleton hJImpl (valueEqZero_82 (by
      rw [← sub_add_cancel (c - y) x, addIdentity_2, add_mulVec, valueEqZero_5, sub_sub, add_comm y, (w2Impl x x1).2, add_zero]))
      (by rwa [sub_sub, add_comm y])).trans (submoduleInProof_312 (vMemSubgroup le_rfl (p2 x x2Impl).1) (p2 x x2Impl).2))))⟩

end PureShimura.LT.A.K
