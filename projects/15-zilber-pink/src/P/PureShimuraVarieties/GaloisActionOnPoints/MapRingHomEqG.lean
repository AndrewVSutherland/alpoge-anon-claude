import P.PureShimuraVarieties.GaloisActionOnPoints.SubIdentityEval
import P.PureShimuraVarieties.GaloisActionOnPoints.CoeEqGerm

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.Ab
open Matrix Complex Filter Topology PureShimura.AutomorphicForms.P
open MvPolynomial (eval isHomogeneous_one isHomogeneous_zero)
open AutomorphicForms (adjoinEqA)
open MonodromyFramework.AlgImpl (canonicalHeightsMulNonneg)
variable {D : Dt} (K : HasDerivAtCondition D) (matrixIdentityEqToP : LamBijectiveCondition) {d : numberFieldHeight D} {ι : Type}

theorem existsConsInductionEmpty {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : ι → E → ℂ} {v : E} (a : ∀ i, AnalyticAt ℂ (F i) v)
    (s : Finset ι) (h : ∀ᶠ w in 𝓝 v, ∏ i ∈ s, F i w = 0) : ∃ i, F i =ᶠ[𝓝 v] 0 := by
  induction s using Finset.cons_induction with
  | empty => exact (one_ne_zero h.self_of_nhds).elim
  | cons i s m ih =>
    simp only [Finset.prod_cons] at h
    exact (mvPolynomialEqAdjoin (a i) (Finset.analyticAt_fun_prod s fun i _ => a i) h).elim (⟨i, ·⟩) ih
theorem minAnalyticAt {S : Set (MatrixMvPolynomialCondition D.n ℝ)} (o : submoduleInProof_28 D S) {x : MatrixMvPolynomialCondition D.n ℝ} (h : x ∈ S) : 𝓝[S] x = 𝓝[D.X] x :=
  le_antisymm (nhdsWithin_mono _ fun z e => (o z e).1) (nhdsWithin_le_of_mem (o x h).2)
theorem locallyPathConnectedSpaceInProof_2 (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) {S : Set (MatrixMvPolynomialCondition D.n ℝ)} (o : submoduleInProof_28 D S) : LocallyPathConnectedSpace S :=
  (IsOpenEmbedding.of_continuous_injective_isOpenMap (f := fun x : S => c.cd x) (c.analyticAtGtPolynomial.2.mono fun z e => (o z e).1).restrict
    (fun x z e => Subtype.ext ((c.bij.2 _ (o x x.2).1).2.1.symm.trans ((congrArg c.pt e).trans (c.bij.2 _ (o z z.2).1).2.1)))
    (.of_nhds_le fun x W m => (((iffMinpolyRootSet c (o x x.2).1).1 (minAnalyticAt o x.2 ▸ (evalIdentity_16 x (p := fun z => c.cd z ∈ W)).2 m)).and
      (c.op.1.eventually_mem (c.bij.2 _ (o x x.2).1).1)).mono fun v e => (c.bij.1 v e.2).2 ▸ e.1)).locallyPathConnectedSpace

include matrixIdentityEqToP
theorem idealMembership_17 {k : ι → ℕ} {f f' : ι → DerivationMatrixCondition D} (h : ∀ i, K.J d (k i) (f i) (f' i)) (s : Finset ι) :
    K.J d (∑ i ∈ s, k i) (fun y => ∏ i ∈ s, f i y) fun y => ∏ i ∈ s, f' i y := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa only [map_one, mul_zero, Finset.sum_empty, Finset.prod_empty] using
      (matrixIdentityEqToP D K d).2.2.2.2.1 Empty 0 0 0 0 1 (fun i => i.elim) (isHomogeneous_one _ _)
  | cons i s m ih =>
    simp only [Finset.prod_cons, Finset.sum_cons]
    exact (((matrixIdentityEqToP D K d).2.2.2.1 _ _ _ (h i)).2.2.2.2 _ _ _ 1 ih).1
theorem idealMembership_8 {k : ℕ} {f f' : ι → DerivationMatrixCondition D} (h : ∀ i, K.J d k (f i) (f' i)) (s : Finset ι) :
    K.J d k (fun y => ∑ i ∈ s, f i y) fun y => ∑ i ∈ s, f' i y := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa only [map_zero, one_mul, Finset.sum_empty] using
      (matrixIdentityEqToP D K d).2.2.2.2.1 Empty 1 k 0 0 0 (fun i => i.elim) (isHomogeneous_zero _ _ _)
  | cons i s m ih =>
    have := (((matrixIdentityEqToP D K d).2.2.2.1 _ _ _ (h i)).2.2.2.2 _ _ _ 1 ih).2 rfl
    rw [map_one, one_smul, one_smul] at this
    simp only [Finset.sum_cons]
    exact this

omit matrixIdentityEqToP in
theorem idealInclusion (cn : AutomorphicForms.BasisAevalIdentityCondition) (mulBoundInProof : AutomorphicForms.SubalgebraCastGtCondition) [Fintype ι] {k : ι → ℕ} {f : ι → DerivationMatrixCondition D} (h : ∀ i, CardMonoCondition D (k i) (f i)) :
    ∃ (B : Type) (_ : Fintype B) (ρ : B → memPts D.n), (∀ b, ρ b ∈ D.subMembership 3 ∧ ∀ i, CardMonoCondition D (k i) (AutomorphicForms.idealInProof D (ρ b) (k i) (f i))) ∧
      (∀ γ ∈ D.subMembership 3, ∃ b, ∀ i, ∀ y ∈ D.X, AutomorphicForms.idealInProof D γ (k i) (f i) y = AutomorphicForms.idealInProof D (ρ b) (k i) (f i) y) ∧
      (∀ b b', (∀ i, ∀ y ∈ D.X, AutomorphicForms.idealInProof D (ρ b) (k i) (f i) y = AutomorphicForms.idealInProof D (ρ b') (k i) (f i) y) → b = b') ∧
      ∀ w : B ⊕ B → ι, D.subringInProof_4 3 (∑ t, k (w t)) fun y => ∑ b, ∏ t, AutomorphicForms.idealInProof D (ρ b) (k (w t)) (f (w t)) y := by
  let Ψ := fun γ i (y : D.X) => AutomorphicForms.idealInProof D γ (k i) (f i) y
  have singleMembership : (Ψ '' D.subMembership 3).Finite := (Set.Finite.pi' fun i => (h i).2).subset (by rintro _ ⟨γ, a, rfl⟩ i; exact ⟨γ, a, rfl⟩)
  have := singleMembership.fintype
  choose ρ realInProof_37 impCastHomEq using fun b : Ψ '' D.subMembership 3 => b.2
  have minpolyIdentity := fun b i => ((mulBoundInProof D).2.2 _ (k i) _ (canonicalHeightsMulNonneg (realInProof_37 b))).1 (h i).1
  have c1 : ∀ γ ∈ D.subMembership 3, ∃ b, ∀ i, ∀ y ∈ D.X, AutomorphicForms.idealInProof D γ (k i) (f i) y = AutomorphicForms.idealInProof D (ρ b) (k i) (f i) y := fun γ a =>
    ⟨⟨_, γ, a, rfl⟩, fun i y hy => (congrFun (congrFun (impCastHomEq ⟨_, γ, a, rfl⟩) i) ⟨y, hy⟩).symm⟩
  have c2 : ∀ b b', (∀ i, ∀ y ∈ D.X, AutomorphicForms.idealInProof D (ρ b) (k i) (f i) y = AutomorphicForms.idealInProof D (ρ b') (k i) (f i) y) → b = b' := fun b b' e =>
    Subtype.ext ((impCastHomEq b).symm.trans ((funext fun i => funext fun y : D.X => e i y y.2).trans (impCastHomEq b')))
  refine ⟨_, this, ρ, fun b => ⟨realInProof_37 b, fun i => ⟨minpolyIdentity b i, (h i).2.subset ?_⟩⟩, c1, c2, fun w => ⟨sumIdentity_5 _ fun b =>
    Finset.prod_fn Finset.univ (fun t => AutomorphicForms.idealInProof D (ρ b) (k (w t)) (f (w t))) ▸ (subalgebraInProof_6 D).prod_mem fun t _ => minpolyIdentity b _,
      fun δ a y hy => ?_⟩⟩
  · rintro _ ⟨γ, a, rfl⟩
    exact ⟨_, mul_mem (realInProof_37 b) a, funext fun y : D.X => (mulEqAdd_3 cn a y.2).symm⟩
  choose π hπ using fun b => c1 _ (mul_mem (realInProof_37 b) a)
  have e : ∀ b i, ∀ y ∈ D.X, AutomorphicForms.idealInProof D (ρ b) (k i) (f i) (arithmeticAction δ y) = D.castGt (adjoinEqA D δ) y ^ k i * AutomorphicForms.idealInProof D (ρ (π b)) (k i) (f i) y :=
    fun b i y hy => by
      rw [← hπ b i y hy, ← mulEqAdd_3 cn a hy]
      exact (mul_div_cancel₀ _ (pow_ne_zero _ (valuationSubringValuation cn (canonicalHeightsMulNonneg a) hy).1)).symm
  have bjImpl : Function.Bijective π := Finite.injective_iff_bijective.1 fun b b' p => c2 b b' fun i y hy => by
    have m := arithmeticActionMembership (canonicalHeightsMulNonneg (inv_mem a)) hy
    rw [← arithmeticActionIdentity_2 δ⁻¹ y, inv_inv, e b i _ m, e b' i _ m, p]
  simp only [e _ _ y hy, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  exact congrArg _ (bjImpl.sum_comp fun b => ∏ t, AutomorphicForms.idealInProof D (ρ b) (k (w t)) (f (w t)) y)

omit K in
theorem mapRingHomEqG (cn : AutomorphicForms.BasisAevalIdentityCondition) (mulBoundInProof : AutomorphicForms.SubalgebraCastGtCondition) (ofRealIdentity : ToRCondition) (epImpl : IsAlgebraicSubringCondition_2) (id : DifferentiableAnalyticOnNhdCondition) (pf : submoduleSubmodule_2) (differentiableOnGtEval : IntermediateFieldCountableCondition) (un : MatrixIsNilpotentCondition) : ProConditionSubmoduleCondition :=
    fun D K k r θ logBound_713 c θ' S ι _ j f o _ ex m evalInProof rk => by
  have := locallyPathConnectedSpaceInProof_2 K.toMatrixIsOpenConvexIsConnectedData o
  obtain ⟨e, subIdentity_4, -⟩ := epImpl D
  let J : Option ι → ℕ := fun i => i.elim 0 j
  let F : Option ι → DerivationMatrixCondition D := fun i => i.elim 1 f
  have s1 : ∀ γ, AutomorphicForms.idealInProof D γ (k * J none) (F none) = 1 := fun γ => funext fun y => (congrArg (1 / ·) (pow_zero _)).trans (div_one _)
  have matrixZModEqEval_2 : ∀ i, CardMonoCondition D (k * J i) (F i) := Option.rec ⟨(subalgebraInProof_6 D).one_mem, (Set.finite_singleton 1).subset (by
    rintro _ ⟨γ, -, rfl⟩; exact funext fun y => congrFun (s1 γ) y)⟩ rk
  obtain ⟨B, _, ρ, r1, r2, addBound, zMod_4⟩ := idealInclusion cn mulBoundInProof matrixZModEqEval_2
  have : Nonempty B := (r2 1 (one_mem _)).nonempty
  simp only [← Finset.mul_sum] at zMod_4
  choose P hP ePImpl using fun w => logBound_713.2.2.2.2 _ _ (zMod_4 w)
  have cjImpl := fun (d : numberFieldHeight D) i f h => (differentiableOnGtEval D K _ f _ d.ok.1 ((pf D K k r θ logBound_713 _ d.ok.1 i).1 f h)).1 d rfl
  have submoduleEqM := fun (d : numberFieldHeight D) k f f' h => ((matrixIdentityEqToP D K d).2.2.2.1 k f f' h).2.2.2.1
  let TwoFamGenSymData := fun x (G : MatrixMvPolynomialCondition D.n ℝ → Option ι → ℂ) => ∃ d, RelativeInequalityAt K k θ θ' c.σ x d ∧ ∀ i, K.J d (k * J i) (F i) (G · i)
  have cg : ∀ x, ∀ g g', TwoFamGenSymData x g → g =ᶠ[𝓝[D.X] x] g' → TwoFamGenSymData x g' := fun x g g' ⟨d, a, b⟩ h =>
    ⟨d, a, fun i => (submoduleEqM d _ _ _ (b i) _).2 (a.2.1 ▸ h.mono fun z p => congrFun p i)⟩
  have polynomialInProof : ∀ x ∈ S, ∃ g : B → MatrixMvPolynomialCondition D.n ℝ → Option ι → ℂ, (∀ b i, AnalyticAtCondition_2 D (g b · i) x) ∧ (∀ᶠ z in 𝓝[D.X] x, (∀ b, g b z none = 1) ∧
      ∀ w : B ⊕ B → Option ι, ∑ b, ∏ t, g b z (w t) = eval (θ' z) ((P w).map (c.σ : ℂ →+* ℂ))) ∧ (∀ b, TwoFamGenSymData x (g b)) ∧
      (∀ h, TwoFamGenSymData x h → ∃ b, g b =ᶠ[𝓝[D.X] x] h) ∧ ∀ b b', g b =ᶠ[𝓝[D.X] x] g b' → b = b' := fun x hx => by
    obtain ⟨d, d1, rfl, d3⟩ := ex x hx
    choose g hg using fun b i => cjImpl d _ _ ((r1 b).2 i)
    refine ⟨fun b z i => g b i z, fun b i => ((matrixIdentityEqToP D K d).2.2.2.1 _ _ _ (hg b i)).2.1, (eventually_all.2 fun b =>
      (submoduleEqM d _ _ _ (hg b none) 1).1 ?_).and (eventually_all.2 fun w => (submoduleEqM d _ _ _ (idealMembership_8 K matrixIdentityEqToP (fun b => idealMembership_17 K matrixIdentityEqToP
        (fun t => hg b (w t)) Finset.univ) Finset.univ) _).1 ?_), fun b => ?_, fun h ⟨d', a, p⟩ => ?_, fun b b' p => addBound b b' fun i => ?_⟩
    · rw [s1]
      exact idealMembership_17 K matrixIdentityEqToP (k := fun i : Empty => 0) (f := 0) (f' := 0) (fun i => i.elim) ∅
    · rw [← Finset.mul_sum, ← d1]
      exact (iffSubMembershipSubring K matrixIdentityEqToP ((matrixIdentityEqToP D K d).2.2.2.2.1 _ _ _ _ _ _ d3 (hP w))).2 (eventually_mem_nhdsWithin.mono fun z p => (ePImpl w z p).symm)
    · obtain ⟨d', a1, a2, a3⟩ := mapDomainEqDegree K cn ofRealIdentity matrixIdentityEqToP d (r1 b).1
      exact ⟨d', ⟨a1.trans d1, a2, fun i => a3 _ _ _ ((iffSubMembershipSubring K matrixIdentityEqToP (d3 i)).2 (eventually_mem_nhdsWithin.mono fun z p =>
        (subringIdentity_5 cn (logBound_713.2.2.1 i) (r1 b).1 p).symm))⟩, fun i => a3 _ _ _ (hg b i)⟩
    · obtain ⟨-, β, b1Impl, -, -, b2Impl⟩ := un D K k r θ logBound_713 e d d' θ' subIdentity_4 d3 (a.1.trans d1.symm) a.2.1 a.2.2
      obtain ⟨b, q⟩ := r2 β b1Impl
      exact ⟨b, (eventually_all.2 fun i => (submoduleEqM d _ _ _ (hg b i) _).1 ((iffSubMembershipSubring K matrixIdentityEqToP ((b2Impl _ _ _).1 (p i))).2
        (eventually_mem_nhdsWithin.mono (q i)))).mono fun z => funext⟩
    · exact (id D _).2.2 _ D.X (fun z p => ⟨p, self_mem_nhdsWithin⟩) isPreconnected_connectedComponentIn
        (fun z p => ⟨(id D _).1.1 ((r1 b).2 i).1.1 z p, (id D _).1.1 ((r1 b').2 i).1.1 z p⟩) _ d.ok.1
        ((iffSubMembershipSubring K matrixIdentityEqToP ((submoduleEqM d _ _ _ (hg b i) _).2 (p.mono fun z q => congrFun q i))).1 (hg b' i))
  choose h₀ hh using fun i => cjImpl c _ _ (matrixZModEqEval_2 i)
  obtain ⟨G, g1, g2⟩ := mono (TwoFamGenSymData := TwoFamGenSymData) (B := B) (fun x hx g g' a b => cg x g g' a (minAnalyticAt o hx ▸ b)) (fun x₀ hx₀ => by
    obtain ⟨g₀, a1, a2, -⟩ := polynomialInProof x₀ hx₀
    refine ⟨g₀, ?_⟩
    filter_upwards [self_mem_nhdsWithin, (minAnalyticAt o hx₀).le (eventually_eventually_nhdsWithin.2 a2), (minAnalyticAt o hx₀).le
      (eventually_all.2 fun b => eventually_all.2 fun i => ((id D _).2.1 _ (o _ hx₀).1 (a1 b i)).2.1)] with x hx a2 a1
    obtain ⟨g, b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow⟩ := polynomialInProof x hx
    have valuationBound := (o x hx).1
    have : ∀ b, ∃ b', g b =ᶠ[𝓝[D.X] x] g₀ b' := fun b => by
      by_contra! n
      choose i hi using fun b' => not_forall.1 fun p : ∀ i, ∀ᶠ z in 𝓝[D.X] x, g b z i = g₀ b' z i =>
        n b' ((eventually_all.2 p).mono fun z => funext)
      obtain ⟨b', p⟩ := existsConsInductionEmpty (fun b' => ((analyticAtIff K.toMatrixIsOpenConvexIsConnectedData valuationBound).1 (b1Impl b (i b'))).sub ((analyticAtIff K.toMatrixIsOpenConvexIsConnectedData valuationBound).1 (a1 b' (i b'))))
        Finset.univ (((iffMinpolyRootSet K.toMatrixIsOpenConvexIsConnectedData valuationBound).1 (b2Impl.and a2)).mono fun v ⟨p, q⟩ =>
          (schemeSetting _ _ p.1 q.1 (fun w => (p.2 w).trans (q.2 w).symm) b).elim fun b' p =>
            Finset.prod_eq_zero (Finset.mem_univ b') (sub_eq_zero.2 (congrFun p _)))
      exact hi b' ((iffMinpolyRootSet K.toMatrixIsOpenConvexIsConnectedData valuationBound).2 (p.mono fun v => sub_eq_zero.1))
    choose π hπ using this
    have sj := Finite.injective_iff_surjective.1 fun b b' (p : π b = π b') => pointSubmoduleLePow b b' ((hπ b).trans (p ▸ (hπ b').symm))
    rw [minAnalyticAt o hx]
    refine ⟨sj.forall.2 fun b => cg _ _ _ (b3Impl b) (hπ b), fun h p => ?_⟩
    obtain ⟨b, q⟩ := b4Impl h p
    exact ⟨π b, (hπ b).symm.trans q, sj.forall.2 fun b' q' => congrArg π (pointSubmoduleLePow _ _ ((hπ b').trans (q'.trans q.symm)))⟩)
    m (g₀ := fun z i => h₀ i z) ⟨c, ⟨rfl, rfl, evalInProof⟩, hh⟩
  exact ⟨fun i z => G z (some i), fun i => (submoduleEqM c _ _ _ (hh (some i)) _).2 (minAnalyticAt o m ▸ g1.mono fun z p => congrFun p _),
    fun x hx => (g2 x hx).imp fun d a => ⟨a.1, fun i => a.2 (some i)⟩⟩

end PureShimura.GaloisActionOnPoints.Ab
