import P.PureShimuraBounds.ModelsAndOptimalHeights.ElimCondition
import P.PureShimuraBounds.ModelsAndOptimalHeights.AevalIdentity
import P.PureShimuraBounds.ModelsAndOptimalHeights.ForallMemImageSubgroupOf
import P.PureShimuraBounds.AlgebraicPointConditions.OfDivisionRingHomogeneousComponentIsHomogeneous

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SubgroupEqDivIffTheory.IsHomogeneousMaxSizeTheory
open Matrix PureShimura SymplecticEmbeddingZilberPink.B SymplecticEmbeddingZilberPink.ToROfAssociativeAlgebraTheory B.subringInProof_13 MvPolynomial
open PureShimura.mvPolynomialInProof_2 (subgroupEquiv_2 arithmeticActionMembership arithmeticActionIdentity arithmeticActionIdentity_2)
variable {D : Dt} {Γ N : Subgroup (memPts D.n)} {M R k w r r' : ℕ} {θ : Fin r → FrameMatrix D.L D.y₀ → ℂ} {Θ : Fin r' → FrameMatrix D.L D.y₀ → ℂ} {ζ : ℂ}
  (lv : F.CanonicalHeightsImpl) (fr : mvPolynomialInProof_2.SubringAddSubgroupCondition) (isHomogeneousIdentity : mvPolynomialInProof_2.MatrixIsHomogeneousCondition) (evalEqOne : B.GaussianRealDistCondition) {Q : Type} [Fintype Q] {o : Q → memPts D.n} (oneMemPow : ∀ q, o q ∈ D.subMembership M)
  (powBoundInProof : ∀ μ ∈ D.subMembership M, (∃ q, o q * μ ∈ Γ) ∧ ∃ π : Q ≃ Q, ∀ q, o (π q) * μ * (o q)⁻¹ ∈ Γ)
include lv fr isHomogeneousIdentity evalEqOne oneMemPow powBoundInProof in
theorem totalDegreeEqAeval (m : ModelInProof D.L D.y₀ θ M R ζ) (a : DimCondition D.L D.y₀ (D.subMembership M)) (h : ∀ i, IsForm D.L D.y₀ (D.subMembership M) k (θ i))
    (ch : ∀ j f, IsForm D.L D.y₀ (D.subMembership M) (k * j) f → ∀ x ∈ cone D.L D.y₀ θ D.X, ∃ (e : ℕ) (P T : MvPolynomial (Fin r) ℂ),
      P.IsHomogeneous (e + j) ∧ T.IsHomogeneous e ∧ eval x T ≠ 0 ∧ ∀ J B, IsFrame D.L D.y₀ J B → f B * eval (θ · B) T = eval (θ · B) P)
    (h' : ∀ i, IsForm D.L D.y₀ Γ (k * w) (Θ i)) (ne : ∀ J B, IsFrame D.L D.y₀ J B → (Θ · B) ≠ 0) :
    ∃ S : Set ℂ, S.Finite ∧ ζ ∈ S ∧ ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ S, σ z = z) → ∀ J ∈ D.X, ∃ J' ∈ D.X,
      (σ ∘ ·) '' cone D.L D.y₀ θ {J} = cone D.L D.y₀ θ {J'} ∧ (σ ∘ ·) '' cone D.L D.y₀ Θ {J} = cone D.L D.y₀ Θ {J'} := by
  obtain ⟨g, hg⟩ : ∃ g : (Fin r' → Fin (Fintype.card Q + 1)) → FrameMatrix D.L D.y₀ → ℂ, ∀ x B, g x B = ∏ q, ∑ i, ((x i).1 : ℂ) * Θ i (valuationStrictBound (o q) B) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, ∑ _ : Q, k * w = k * j := ⟨_, (Finset.mul_sum _ _ _).symm⟩
  have fg : ∀ x, IsForm D.L D.y₀ (D.subMembership M) (k * j) (g x) := fun x => by
    have := minpolyEqAevalIdentity (Γ := ⊥) Finset.univ (k := fun _ => k * w) (f := fun q => ∑ i, ((x i).1 : ℂ) • (Θ i ∘ valuationStrictBound (o q))) fun q =>
      (toAffinePoint_9 ⊥ (k * w)).sum_mem fun i _ => (toAffinePoint_9 ⊥ _).smul_mem _ (isForm_7 (subgroupEquiv_2 lv (oneMemPow q)) (h' i) fun β u => by
        rw [Subgroup.mem_bot.1 u, mul_one, mul_inv_cancel]; exact one_mem _)
    rw [hj, show (∏ q, ∑ i, ((x i).1 : ℂ) • (Θ i ∘ valuationStrictBound (o q))) = g x from funext fun B => by simp [hg]] at this
    refine ⟨this.1, this.2, fun μ u J B v => ?_, this.4⟩
    obtain ⟨π, p⟩ := (powBoundInProof μ u).2
    show g x (valuationStrictBound μ B) = g x B
    rw [hg, hg, ← π.prod_comp]
    refine Finset.prod_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (Eq.trans (congrArg (Θ i) ?_)
      ((h' i).inv _ (p q) _ _ (ofRealIdentity_11 (subgroupEquiv_2 lv (oneMemPow q)) v)))
    show valuationStrictBound _ (valuationStrictBound μ B) = valuationStrictBound _ (valuationStrictBound (o q) B)
    rw [← mulIdentity_18, ← mulIdentity_18, inv_mul_cancel_right]
  choose s s1 s2 using fun x => fin lv isHomogeneousIdentity evalEqOne a (fun (c : {c : ℕ × MvPolynomial (Fin r) ℂ × MvPolynomial (Fin r) ℂ //
    c.2.1.IsHomogeneous (c.1 + j) ∧ c.2.2.IsHomogeneous c.1 ∧ ∀ J B, IsFrame D.L D.y₀ J B → g x B * eval (θ · B) c.2.2 = eval (θ · B) c.2.1})
      B => eval (θ · B) c.1.2.2) fun c => ⟨_, isFormGtEval_2 h c.2.2.1⟩
  refine ⟨insert ζ (⋃ x, ⋃ c ∈ s x, c.1.2.1.coeff '' c.1.2.1.support ∪ c.1.2.2.coeff '' c.1.2.2.support), (Set.finite_iUnion fun x =>
    (s1 x).biUnion fun c _ => ((Finset.finite_toSet _).image _).union ((Finset.finite_toSet _).image _)).insert ζ, .inl rfl, fun σ t J u => ?_⟩
  obtain ⟨B, b, b'⟩ := tor fr u
  have b1Impl : (θ · B) ∈ cone D.L D.y₀ θ D.X := ⟨J, u, B, b, 1, one_ne_zero, funext fun _ => (one_mul _).symm⟩
  obtain ⟨𝓔, 𝓧, -, e⟩ := m.eqn
  have ae := aevalIdentity_342 σ (t ζ (.inl rfl)) (θ · B)
  obtain ⟨J₁, u₁, B₁, b₁, c, c0, e₁⟩ : σ ∘ (θ · B) ∈ cone D.L D.y₀ θ D.X := e.ge ⟨fun P p => (ae P).trans
    ((congrArg σ ((e.le b1Impl).1 P p)).trans (map_zero σ)), (e.le b1Impl).2.imp fun P p => ⟨p.1, (ae P).trans_ne ((map_ne_zero σ).2 p.2)⟩⟩
  replace e₁ : ∀ i, σ (θ i B) = c * θ i B₁ := congrFun e₁
  obtain ⟨q₀, p₀⟩ := (powBoundInProof 1 (one_mem _)).1
  rw [mul_one] at p₀
  obtain ⟨q, c', c1, c2⟩ := cardEqAlgebraMap (u := fun q i => σ (Θ i (valuationStrictBound (o q) B))) (v := fun q i => Θ i (valuationStrictBound (o q) B₁)) (pow_ne_zero j c0)
    (fun q => ne _ _ (ofRealIdentity_11 (subgroupEquiv_2 lv (oneMemPow q)) b₁)) (fun x => by
      obtain ⟨d, y, z⟩ : ∃ d ∈ s x, eval (θ · B) d.1.2.2 ≠ 0 := by_contra fun n =>
        let ⟨e, P, T, p1, p2, p3Impl, primrecGtPair⟩ := ch j _ (fg x) _ b1Impl
        p3Impl (s2 x J u (fun d y => b' _ _ _ (isFormGtEval_2 h d.2.2.1) (by_contra fun z => n ⟨d, y, z⟩)) ⟨(e, P, T), p1, p2, primrecGtPair⟩ B b)
      have k1Impl := evalIdentity_254 σ d.2.1 (fun μ v => t _ (.inr (Set.mem_iUnion.2 ⟨x, Set.mem_biUnion y (.inl ⟨μ, v, rfl⟩)⟩))) e₁
      have k2Impl := evalIdentity_254 σ d.2.2.1 (fun μ v => t _ (.inr (Set.mem_iUnion.2 ⟨x, Set.mem_biUnion y (.inr ⟨μ, v, rfl⟩)⟩))) e₁
      rw [← d.2.2.2 J B b, ← d.2.2.2 J₁ B₁ b₁, map_mul] at k1Impl
      have : σ (g x B) = c ^ j * g x B₁ := mul_right_cancel₀ ((map_ne_zero σ).2 z) (by rw [k1Impl, k2Impl]; ring)
      simpa only [hg, map_prod, map_sum, map_mul, map_natCast] using this) q₀
  have b₂ := ofRealIdentity_11 (subgroupEquiv_2 lv (oneMemPow q)) b₁
  exact ⟨_, b₂.1, indicatorIdentityMembership fr h σ b b₂ c0 fun i => (e₁ i).trans (congrArg (c * ·) ((h i).inv _ (oneMemPow q) _ _ b₁).symm),
    indicatorIdentityMembership fr h' σ b b₂ c1 fun i => (congrArg σ ((h' i).inv _ p₀ _ _ b)).symm.trans (c2 i)⟩
include lv isHomogeneousIdentity evalEqOne oneMemPow in
theorem existsRBoundSep (a : DimCondition D.L D.y₀ Γ) (a' : DimCondition D.L D.y₀ N) (l : N ≤ Γ) (n : ∀ γ ∈ D.subMembership M, ∀ β ∈ N, γ * β * γ⁻¹ ∈ Γ) :
    ∃ S : Set {p : ℕ × (FrameMatrix D.L D.y₀ → ℂ) // IsForm D.L D.y₀ Γ p.1 p.2}, S.Finite ∧ ∀ q, ∀ J ∈ D.X, (∀ p ∈ S, ∀ B, IsFrame D.L D.y₀ J B →
      p.1.2 (valuationStrictBound (o q) B) ^ (k + 1) = p.1.2 B ^ (k + 1)) → ∃ γ ∈ Γ, arithmeticAction (o q) J = arithmeticAction γ J := by
  choose s s1 s2 using fun q => fin lv isHomogeneousIdentity evalEqOne a' (fun p : {p : ℕ × (FrameMatrix D.L D.y₀ → ℂ) // IsForm D.L D.y₀ Γ p.1 p.2} =>
    (p.1.2 ∘ valuationStrictBound (o q)) ^ (k + 1) - p.1.2 ^ (k + 1)) fun p => ⟨_, (toAffinePoint_9 N _).sub_mem (isForm_3 (isForm_7 (subgroupEquiv_2 lv (oneMemPow q)) p.2 (n _ (oneMemPow q))) _)
      (isForm_3 (valuationLeOne_2 l p.2) _)⟩
  refine ⟨_, Set.finite_iUnion s1, fun q J u h => ?_⟩
  obtain ⟨T, t, e⟩ := ((evalEqOne D Γ a).2.1 J u).1
  refine e.ge ⟨arithmeticActionMembership lv (oneMemPow q) u, fun f v => (valueEqZero_626 lv (mvPolynomialInProof_2.subMembershipMembership lv (subgroupEquiv_2 lv (oneMemPow q)))).1 fun B b => ?_⟩
  obtain ⟨j, x⟩ := t f v
  have : f (valuationStrictBound (o q) B) ^ (k + 1) - f B ^ (k + 1) = 0 :=
    s2 q J u (fun p y B b => sub_eq_zero.2 (h p (Set.mem_iUnion.2 ⟨q, y⟩) B b)) ⟨(j, f), x⟩ B b
  simpa [(e.le ⟨1, one_mem _, (mvPolynomialInProof_2.arithmeticActionEqEval J).symm⟩).2 f v B b] using this
include lv fr isHomogeneousIdentity evalEqOne
theorem valEqSum (ixImpl : mvPolynomialInProof_2.OneCardCondition) (M0 : 0 < M) (m : ModelInProof D.L D.y₀ θ M R ζ) (a : DimCondition D.L D.y₀ Γ) {V} (cl : Closed D.L D.y₀ Γ V) :
    ∃ (s r' : ℕ) (Θ : Fin r' → FrameMatrix D.L D.y₀ → ℂ) (δ d : ℕ) (K : IntermediateField ℚ ℂ),
      FinitelyGeneratedOfDegree d K ∧ ζ ∈ K ∧ UniformlyEncardCondition D.L D.y₀ θ (Γ ⊓ D.subMembership M) Θ K s ∧ CutOutOverField D.L D.y₀ Θ K δ V := by
  obtain ⟨T, t, rfl⟩ := cl
  obtain ⟨g1, Λ, le, f1, -, nm⟩ := (ixImpl D).2 Γ a
  have f2 := (ixImpl D).1 M M0
  have f3Impl : ((Λ ⊓ D.subMembership M).subgroupOf (D.subMembership 1)).FiniteIndex := by
    have := f1.2
    have := f2.2
    exact inferInstanceAs (Λ.subgroupOf (D.subMembership 1) ⊓ (D.subMembership M).subgroupOf (D.subMembership 1)).FiniteIndex
  have analyticAtInProof := inf_le_inf_right (D.subMembership M) le
  have a0 := finiteDimensionalNeIsIntegral lv analyticAtInProof (inf_le_right.trans f2.1) f3Impl
  obtain ⟨T₀, t1, t2⟩ := a0.2
  obtain ⟨Q, _, o, -, oneMemPow, powBoundInProof⟩ := submoduleZModEqAlg (Λ := D.subMembership M) (T := t1.toFinset) fun γ u => (t2 γ (subgroupEquiv_2 lv u)).imp fun _ v => ⟨t1.mem_toFinset.2 v.1, v.2⟩
  obtain ⟨k, mvPolynomialInProof, -, h, ch⟩ := m.form
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero mvPolynomialInProof.ne'
  replace h : ∀ i, IsForm D.L D.y₀ (D.subMembership M) (k + 1) (θ i) := h
  obtain ⟨S, s1, s2⟩ := existsRBoundSep (k := k) lv isHomogeneousIdentity evalEqOne oneMemPow a0 (finiteDimensionalNeIsIntegral lv le_rfl (inf_le_right.trans f2.1) f3Impl) analyticAtInProof fun γ u β v =>
    ⟨le (nm γ (f2.1 u) β v.1), (D.subMembership M).mul_mem ((D.subMembership M).mul_mem u v.2) ((D.subMembership M).inv_mem u)⟩
  obtain ⟨S', s3Impl, s4Impl⟩ := fin lv isHomogeneousIdentity evalEqOne a (fun f : T => f.1) fun f => t f f.2
  choose w hw using fun f : T => t f f.2
  have := s1.fintype
  have := s3Impl.fintype
  obtain ⟨φ, c, p0, p1, p2, p3Impl⟩ : ∃ (φ : Fin r ⊕ S ⊕ S' → FrameMatrix D.L D.y₀ → ℂ) (c : _ → ℕ), (∀ a, IsForm D.L D.y₀ (Γ ⊓ D.subMembership M) ((k + 1) * c a) (φ a)) ∧
      (∀ i, φ (.inl i) = θ i ∧ c (.inl i) = 1) ∧ (∀ p B, φ (.inr (.inl p)) B = p.1.1.2 B ^ (k + 1)) ∧
        ∀ f B, φ (.inr (.inr f)) B = f.1.1 B ^ (k + 1) :=
    ⟨Sum.elim θ (Sum.elim (fun p => p.1.1.2 ^ (k + 1)) fun f => f.1.1 ^ (k + 1)), Sum.elim 1 (Sum.elim (fun p => p.1.1.1) fun f => w f.1),
      fun a => by
        rw [mul_comm]
        rcases a with i | p | f
        exacts [(congrArg (IsForm _ _ _ · (θ i)) (one_mul _)).mpr (valuationLeOne_2 inf_le_right (h i)), isForm_3 p.1.2 _, isForm_3 (valuationLeOne_2 inf_le_left (hw f.1)) _],
      fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, ∀ a, c a ≤ W := ⟨_, fun a => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)⟩
  have e := Fintype.equivFin ((Fin r ⊕ S ⊕ S') × Fin r)
  obtain ⟨Θ, h', q1Impl⟩ : ∃ Θ : Fin _ → FrameMatrix D.L D.y₀ → ℂ, (∀ i, IsForm D.L D.y₀ (Γ ⊓ D.subMembership M) ((k + 1) * W) (Θ i)) ∧
      ∀ a j B, Θ (e (a, j)) B = φ a B * θ j B ^ (W - c a) :=
    ⟨fun i => φ (e.symm i).1 * θ (e.symm i).2 ^ (W - c (e.symm i).1), fun i => by
      have := isForm (p0 (e.symm i).1) (isForm_3 (valuationLeOne_2 inf_le_right (h (e.symm i).2)) (W - c (e.symm i).1))
      rwa [← mul_add, Nat.add_sub_cancel' (hW _)] at this, fun a j B => by simp⟩
  have nz : ∀ J B, IsFrame D.L D.y₀ J B → ∃ j, θ j B ≠ 0 := fun J B b => by_contra fun z =>
    m.ne ⟨J, b.1, B, b, 1, one_ne_zero, funext fun j => ((one_mul _).trans (by_contra fun y => z ⟨j, y⟩)).symm⟩
  obtain ⟨Z, z1Impl, z2Impl, powMemAddSubmonoid⟩ := totalDegreeEqAeval lv fr isHomogeneousIdentity evalEqOne oneMemPow powBoundInProof m (finiteDimensionalNeIsIntegral lv le_rfl f2.1 f2.2) h ch h' fun J B b z => (nz J B b).elim fun j y =>
    mul_ne_zero ((congrFun (p1 j).1 B).trans_ne y) (pow_ne_zero _ y) ((q1Impl (.inl j) j B).symm.trans (congrFun z _))
  obtain ⟨d, K, k1Impl, k2Impl⟩ := NeIffEvalMvPolynomialTheory.RelrankRelrankEqRankOfLeTheory.existsIntermediateFieldFinrankBot z1Impl.toFinset
  refine ⟨_, _, Θ, 1, d, K, k1Impl, k2Impl ζ (z1Impl.mem_toFinset.2 z2Impl), ⟨⟨_, le_rfl, h'⟩, fun J u J' u' v => ?_, fun σ x =>
    powMemAddSubmonoid σ fun z y => x z (k2Impl z (z1Impl.mem_toFinset.2 y))⟩, Set.range fun p : S' × Fin r => X (e (.inr (.inr p.1), p.2)),
      Set.forall_mem_range.2 fun p => ⟨by simp, fun μ => by rw [MvPolynomial.X, coeff_monomial]; split_ifs; exacts [one_mem K, zero_mem K]⟩,
        Set.ext fun J => and_congr_right fun u => ⟨fun x => Set.forall_mem_range.2 fun p => ?_, fun x f y => s4Impl J u (fun f y B b => ?_) ⟨f, y⟩⟩⟩
  · have pa : ∀ B B', IsFrame D.L D.y₀ J B → IsFrame D.L D.y₀ J' B' → ∃ s : ℂ, s ≠ 0 ∧
        ∀ a j, φ a B' * θ j B' ^ (W - c a) = s * (φ a B * θ j B ^ (W - c a)) := fun B B' b b' =>
      ((fderivIdentity_21 fr h' b).1 (v.ge ((fderivIdentity_21 fr h' b').2 ⟨1, one_ne_zero, rfl⟩))).imp fun s x => ⟨x.1, fun a j => by
        simpa only [q1Impl, one_mul] using congrFun x.2 (e (a, j))⟩
    obtain ⟨B, b, -⟩ := tor fr u
    obtain ⟨B', b', -⟩ := tor fr u'
    obtain ⟨s, s0, x⟩ := pa B B' b b'
    obtain ⟨j, y⟩ := nz J' B' b'
    replace x : ∀ i, θ i B' = s * θ j B ^ (W - 1) / θ j B' ^ (W - 1) * θ i B := fun i => by
      have := x (.inl i) j
      rw [(p1 i).1, (p1 i).2] at this
      rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ y), this]; ring
    obtain ⟨γ, g, rfl⟩ := m.sep J u J' u' ((indicatorIdentityMembership fr h (.refl ℂ) b' b (left_ne_zero_of_mul ((x j).symm.trans_ne y)) x).symm.trans
      (Set.image_id _))
    replace g : γ ∈ D.subMembership M := g
    obtain ⟨q, i⟩ := (powBoundInProof _ (inv_mem g)).1
    obtain ⟨β, i', z⟩ := s2 q J u fun p y B b => by
      have b' := ofRealIdentity_11 (subgroupEquiv_2 lv g) b
      obtain ⟨s, -, x⟩ := pa B (valuationStrictBound γ B) b b'
      obtain ⟨j, y'⟩ := nz J B b
      have lieLeNorm : θ j (valuationStrictBound γ B) = θ j B := (h j).inv γ g _ _ b
      have x1 := x (.inl j) j
      have x2Impl := x (.inr (.inl ⟨p, y⟩)) j
      rw [(p1 j).1, lieLeNorm, right_eq_mul₀ (mul_ne_zero y' (pow_ne_zero _ y'))] at x1
      rw [x1, lieLeNorm, one_mul, mul_left_inj' (pow_ne_zero _ y'), p2, p2] at x2Impl
      refine Eq.trans ?_ x2Impl
      rw [← inv_mul_cancel_right (o q) γ, mulIdentity_18]
      exact congrArg (· ^ (k + 1)) (p.2.inv _ i _ _ b')
    exact ⟨_, mul_mem (inv_mem i) i', by rw [arithmeticActionIdentity, ← z, ← arithmeticActionIdentity, _root_.mul_inv_rev, inv_inv, inv_mul_cancel_right]⟩
  · rintro _ ⟨_, rfl, B, b, s, -, rfl⟩
    rw [eval_X, q1Impl, p3Impl, x _ p.1.1.2 B b, zero_pow k.succ_ne_zero, zero_mul, mul_zero]
  · obtain ⟨j, y'⟩ := nz J B b
    simpa [q1Impl, p3Impl, y'] using x _ ⟨(⟨f, y⟩, j), rfl⟩ _ ⟨J, rfl, B, b, 1, one_ne_zero, rfl⟩
theorem rootElimCondition (ixImpl : mvPolynomialInProof_2.OneCardCondition) : ElimCondition_2 := fun n L J₀ _ _ h₀ _ M0 _ _ _ _ _ m _ a _ cl =>
  valEqSum (D := ⟨n, L, J₀, h₀⟩) lv fr isHomogeneousIdentity evalEqOne ixImpl M0 m a cl
end PureShimuraBounds.SubgroupEqDivIffTheory.IsHomogeneousMaxSizeTheory
