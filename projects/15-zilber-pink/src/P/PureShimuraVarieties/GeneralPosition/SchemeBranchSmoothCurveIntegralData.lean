import P.PureShimuraVarieties.HermitianSymmetricDomains.VanishingIdealSubgroupOf
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.mvPolynomialInProof_2
open Matrix Complex Set Filter Topology SymplecticEmbeddingZilberPink.B SymplecticEmbeddingZilberPink.ToROfAssociativeAlgebraTheory
open PureShimura.AutomorphicForms (adjoinEqA Bd)
open SubdomainZilberPink.DiffContDiffOnDifferentiableOnData (closedIffMvPolynomial UniformlyEncardCondition)
variable {D : Dt} {Λ Γ : Subgroup (memPts D.n)} {W : Set (MatrixMvPolynomialCondition D.n ℝ)}

theorem xInclusion {n : ℕ} (Γ : Subgroup (memPts n)) (W : Set (MatrixMvPolynomialCondition n ℝ)) : W ⊆ fixedFieldMemIcc Γ W := fun x u =>
  ⟨1, one_mem _, x, u, (arithmeticActionEqEval x).symm⟩
theorem equivMulRight (le : Λ ≤ Γ) (W : Set (MatrixMvPolynomialCondition D.n ℝ)) : fixedFieldMemIcc Γ (fixedFieldMemIcc Λ W) = fixedFieldMemIcc Γ W :=
  Subset.antisymm (fun _ ⟨γ, u, _, ⟨δ, v, x, w, e⟩, e'⟩ => ⟨γ * δ, mul_mem u (le v), x, w, by rw [arithmeticActionIdentity, ← e, e']⟩)
    fun _ ⟨γ, u, x, w, e⟩ => ⟨γ, u, x, xInclusion _ _ w, e⟩

theorem mvPolynomialEqAeval_2 : CanonicalHeightsSubgroupCondition := fun lv addBound_3 nu psImpl cn D M κ _ θ 𝒯 m0 maxLeMaxRightMap B Λ U y f N => by
  have le : Λ ≤ D.subMembership 1 := fun _ u => subMembershipMembership lv (subgroupEquiv_2 lv (f.1 u))
  obtain ⟨s, c, sp⟩ := psImpl D Λ le
  have K := (nu D).2 Λ le
  refine ⟨(c _).2 ⟨closedIffMvPolynomial.2 ⟨fun _ ⟨γ, g, x, v, e⟩ => e ▸ arithmeticActionMembership lv (le g) v.1, fun q hq n => by_contra fun z => n ?_⟩,
    equivMulRight le_rfl _⟩, ⟨y, xInclusion _ _ (yMemSubmoduleSubmodule N)⟩, fun Y Z y' z' u => ?_⟩
  · have := f.2
    obtain ⟨k, w⟩ := B.full
    obtain ⟨g, g1, g2, continuousLinearMapInProof⟩ := sp q hq ((range fun a : D.subMembership M ⧸ Λ.subgroupOf (D.subMembership M) => arithmeticAction a.out⁻¹.1 q) ∩
      {t | q ∉ fixedFieldMemIcc Λ {t}}) (fun _ ⟨⟨a, e⟩, _⟩ => e ▸ arithmeticActionMembership lv a.out⁻¹.2 hq) ((finite_range _).inter_of_left _)
      fun ⟨γ, a, t, v, e⟩ => v.2 ⟨γ, a, t, rfl, e⟩
    obtain ⟨j, -, l, -⟩ := id g1
    have mulNotMemNonunits := (minpolyIdentity D).pow_mem (s g1) k
    obtain ⟨r, tendstoGtAtTop, x, hx, e⟩ := cn D M κ θ 𝒯 m0 maxLeMaxRightMap B k j Λ U y _ mulNotMemNonunits w f (matrixInProof_263 l k) N
      (Sum.elim (θ q) fun _ => (g ^ k) q) (fun R hR => by_contra fun ne => z ⟨_, mvPolynomialMemMinpolyIdentity
        (θ := fun x => Sum.elim (θ x) fun _ : Unit => (g ^ k) x) (Sum.rec B.differentiableAtGtTop fun _ => mulNotMemNonunits) R, ne,
        fun _ ⟨γ, a, t, v, e⟩ => hR _ ⟨_, pow_ne_zero k (K.valueNeZero_11 ⟨γ, a⟩ v.1), t, v,
          e ▸ elimEqCastGt w f.1 (matrixInProof_263 l k) a v.1⟩⟩) (B.model.ne q hq) (B.model.aevalIdentity_3 q hq)
    have subgroupInProof_2 : g x ≠ 0 := fun v => pow_ne_zero k g2 ((e (.inr ())).trans (by simp [v, w.1.ne']))
    obtain ⟨γ, a, rfl⟩ := (B.sep x hx.1 q hq).1 ⟨r, tendstoGtAtTop, funext fun i => by simpa using e (.inl i)⟩
    obtain ⟨ρ, hρ⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf (D.subMembership M)) ⟨γ, a⟩
    have i : ρ.1.1⁻¹ ∈ Λ := Λ.inv_mem ρ.2
    by_contra n
    refine mul_ne_zero (pow_ne_zero j (K.valueNeZero_11 ⟨_, i⟩ hx.1)) subgroupInProof_2 ((l _ i x hx.1).symm.trans (continuousLinearMapInProof _ ⟨⟨(⟨γ, a⟩ : D.subMembership M), ?_⟩,
      fun ⟨δ, d, _, rfl, e⟩ => n ⟨_, mul_mem d i, x, hx, e.trans (arithmeticActionIdentity _ _ x).symm⟩⟩))
    simp only [hρ, _root_.mul_inv_rev, Subgroup.coe_mul, Subgroup.coe_inv, arithmeticActionIdentity, arithmeticActionIdentity_2]
  · have k : ∀ Y, SiegelModularVarieties.F.ClosedImpl D.X (coeffEqSign D Λ) Y → ¬ fixedFieldMemIcc Λ (D.submoduleSubmodule U y) ⊆ Y → ∃ f, D.OpensDifferentiableAtToMulData f ∧
        (∃ x ∈ D.submoduleSubmodule U y, f x ≠ 0) ∧ ∀ x ∈ Y, f x = 0 := fun Y a n => by
      obtain ⟨_, ⟨γ, v, x, t, rfl⟩, n⟩ := not_subset.1 n
      obtain ⟨f, ⟨_, f1⟩, f2, f3Impl⟩ := (closedIffMvPolynomial.1 a).2 x t.1 fun b => n (inrBoundIdentity.1 ((c Y).1 a).2 γ v x b)
      exact ⟨f, f1.1, ⟨x, t, f2⟩, f3Impl⟩
    by_contra n
    obtain ⟨f, f1, ⟨x, t, f2⟩, f3Impl⟩ := k Y y' fun c => n (.inl c)
    obtain ⟨f', hLogEqLogNatCastNonneg_3, ⟨x', t', hLogEqLogNatCastNonneg_2⟩, hLogEqLogNatCastNonneg_8⟩ := k Z z' fun c => n (.inr c)
    exact ((addBound_3 D U y N).2.2.2.2.2.2.2.1 f f' f1 hLogEqLogNatCastNonneg_3 fun x v => mul_eq_zero.2
      ((u (xInclusion _ _ v)).imp (f3Impl _) (hLogEqLogNatCastNonneg_8 _))).elim (fun v => f2 (v x t)) fun v => hLogEqLogNatCastNonneg_2 (v x' t')

theorem submoduleIff {a b : ℕ} {U : CoeffConstantZeroCondition a} {V : Submodule ℝ (MatrixMvPolynomialCondition b ℝ)} (A : Matrix (Fin b) (Fin a) ℝ) (h : ∀ x ∈ U, A *ᵥ isAdicCompleteIdeal x ∈ V)
    {y} (u : y ∈ submoduleInProof_2 U) : A *ᵥ y ∈ V :=
  (Submodule.span_le (p := V.comap A.mulVecLin)).2 (forall_mem_image.2 h) u
theorem submoduleSubmoduleIdentity {U y} (h : D.IntegralIdentityLogCondition U y) : D.SubSubmoduleCondition U y ∧ existsSurjectiveMapRingHom D.L D.y₀ U = D.submoduleSubmodule U y :=
  ⟨L.submoduleSpanInduction h, Set.ext fun _ => and_congr_right fun _ => ((submoduleInProof_2 U).sub_mem_iff_left h.2.2).symm⟩
theorem subIdentity_15 (lv : F.CanonicalHeightsImpl) {γ} (g : γ ∈ D.subMembership 1) {U} (h : D.Sub U) :
    ∃ U', D.Sub U' ∧ arithmeticAction γ '' existsSurjectiveMapRingHom D.L D.y₀ U = existsSurjectiveMapRingHom D.L D.y₀ U' := by
  have e : matrixInProof_4 (idealIdentity ℚ γ) = idealIdentity ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
  have k : ∀ x, x ∈ submoduleInProof_2 (U.map (idealIdentity ℚ γ).mulVecLin) ↔ ∃ y ∈ submoduleInProof_2 U, arithmeticAction γ y = x := fun x => by
    rw [L.submoduleIdentity_3, e]
    rfl
  refine ⟨U.map (idealIdentity ℚ γ).mulVecLin, ?_, Subset.antisymm (forall_mem_image.2 fun y u =>
    ⟨arithmeticActionMembership lv g u.1, (k _).2 ⟨y, u.2, rfl⟩⟩) fun x u => ?_⟩
  · rintro _ ⟨x, u, rfl⟩ _ ⟨x', v, rfl⟩
    exact ⟨_, h x u x' v, by simp only [mulVecLin_apply, mulVec_mulVec, idealIdentityIdentity_3 (subgroupEquiv_2 lv g)]⟩
  · obtain ⟨y, v, rfl⟩ := (k x).1 u.2
    exact ⟨y, ⟨(congrArg (· ∈ D.X) (arithmeticActionIdentity_2 γ y)).mp (arithmeticActionMembership lv (inv_mem g) u.1), v⟩, rfl⟩
theorem subgroupIdentity_2 {γ} (n : ∀ γ ∈ D.subMembership 1, ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ) (g : γ ∈ D.subMembership 1) (W : Set (MatrixMvPolynomialCondition D.n ℝ)) :
    arithmeticAction γ '' fixedFieldMemIcc Λ W = fixedFieldMemIcc Λ (arithmeticAction γ '' W) := Subset.antisymm (by
  rintro _ ⟨_, ⟨s, u, x, v, rfl⟩, rfl⟩
  exact ⟨_, n γ g s u, _, ⟨x, v, rfl⟩, by rw [arithmeticActionIdentity, arithmeticActionIdentity, arithmeticActionIdentity_2]⟩) (by
  rintro _ ⟨s, u, _, ⟨x, v, rfl⟩, rfl⟩
  exact ⟨_, ⟨_, n _ (inv_mem g) s u, x, v, rfl⟩, by rw [arithmeticActionIdentity, arithmeticActionIdentity, inv_inv]; exact arithmeticActionIdentity_2 γ⁻¹ _⟩)
theorem isSymmPowBound (le : Λ ≤ Γ) (S : Set (MatrixMvPolynomialCondition D.n ℝ)) : Special D.L D.y₀ Γ S ↔ ∃ S', Special D.L D.y₀ Λ S' ∧ S = fixedFieldMemIcc Γ S' :=
  ⟨fun ⟨U, a, b, e⟩ => ⟨_, ⟨U, a, b, rfl⟩, e.trans (equivMulRight le _).symm⟩,
    fun ⟨_, ⟨U, a, b, e⟩, e'⟩ => ⟨U, a, b, (e'.trans (congrArg _ e)).trans (equivMulRight le _)⟩⟩

theorem topIdentity_2 (G : Subgroup (memPts D.n)) (W : Set (MatrixMvPolynomialCondition D.n ℝ)) : SiegelModularVarieties.F.inrBound (fun γ : G => arithmeticAction γ.1) ⊤ W = fixedFieldMemIcc G W := Set.ext fun _ =>
  ⟨fun ⟨γ, _, u⟩ => ⟨γ.1, γ.2, u⟩, fun ⟨γ, g, u⟩ => ⟨⟨γ, g⟩, trivial, u⟩⟩
structure SchemeBranchSmoothCurveIntegralData (D : Dt) {κ : Type} (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) (Γ Λ : Subgroup (memPts D.n)) : Prop where
  g1 : Γ ≤ D.subMembership 1
  expLeNorm : D.subMembership 3 ≤ D.subMembership 1
  le : Λ ≤ Γ
  ltAckRightAck : Λ ≤ D.subMembership 3
  nm : ∀ γ ∈ D.subMembership 1, ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ
  c : UniformlyEncardCondition (fun γ : D.subMembership 3 => arithmeticAction γ.1) (Λ.subgroupOf _) D.X (coeffEqSign D Λ) (SiegelModularVarieties.F.isHomogeneousIdentity θ)
  c' : UniformlyEncardCondition (fun γ : Γ => arithmeticAction γ.1) (Λ.subgroupOf _) D.X (coeffEqSign D Λ) (coeffEqSign D Γ)
  n0 : SiegelModularVarieties.F.EmptyClosedUnionDimData D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ)
  n : SiegelModularVarieties.F.EmptyClosedUnionDimData D.X (coeffEqSign D Λ)
  gen : SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.GeneralPositionImpl D.X (coeffEqSign D Λ)
  sp : ∀ U y, D.SubSubmoduleCondition U y → SiegelModularVarieties.F.Subvariety D.X (coeffEqSign D Λ) (fixedFieldMemIcc Λ (D.submoduleSubmodule U y))
  e : Closed D.L D.y₀ Γ = SiegelModularVarieties.F.ClosedImpl D.X (coeffEqSign D Γ)
theorem evalEqPow (n1 : SiegelModularVarieties.F.submoduleMatrix) (kroneckerMapEqTrace : SiegelModularVarieties.F.ModelClosedConditionCondition) (p2 : SiegelModularVarieties.F.BinaryPolynomialImpl) (lv : F.CanonicalHeightsImpl) (subringInProof_18 : CharZeroFamCondition_2) (ixImpl : OneCardCondition) (ho : CastGtContinuousOnCondition) (psImpl : SubMembershipClosedCondition) (isHomogeneousIdentity : MatrixIsHomogeneousCondition)
    (sp : SubringCharZeroCondition_3) {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) (ar : DimCondition D.L D.y₀ Γ) :
    ∃ Λ, SchemeBranchSmoothCurveIntegralData D θ Γ Λ := by
  obtain ⟨g1, Λ, le, f1, f3Impl, nm⟩ := (ixImpl D).2 Γ ar
  have expLeNorm := ((ixImpl D).1 3 three_pos).1
  have cl := (psImpl D Λ f1.1).2.1
  have up : ∀ {G}, Λ ≤ G → ∀ W, SiegelModularVarieties.F.ClosedImpl D.X D.castGtDet W ∧ fixedFieldMemIcc G W = W ↔
      SiegelModularVarieties.F.ClosedImpl D.X (coeffEqSign D Λ) W ∧ SiegelModularVarieties.F.inrBound (fun γ : G => arithmeticAction γ.1) ⊤ W = W := fun {G} l W => by
    rw [topIdentity_2]
    exact and_congr_left fun e => ((cl W).trans (and_iff_left (inrBoundIdentity.2 fun γ u => inrBoundIdentity.1 e γ (l u)))).symm
  have comapIffValuation : ∀ {G 𝓕}, G ≤ D.subMembership 1 → Λ ≤ G → (∀ W, SiegelModularVarieties.F.ClosedImpl D.X 𝓕 W ↔ SiegelModularVarieties.F.ClosedImpl D.X D.castGtDet W ∧ fixedFieldMemIcc G W = W) →
      UniformlyEncardCondition (fun γ : G => arithmeticAction γ.1) (Λ.subgroupOf G) D.X (coeffEqSign D Λ) 𝓕 := fun {G 𝓕} a l e =>
    ⟨fun x u => ⟨arithmeticActionEqEval x, fun γ _ => ⟨arithmeticActionMembership lv (a γ.2) u, fun δ _ => arithmeticActionIdentity _ _ x⟩⟩,
      ⟨fun z => f1.2.index_ne_zero (Subgroup.relIndex_eq_zero_of_le_right a z)⟩,
      closedIffMvPolynomial.2 ⟨empty_subset _, fun _ _ _ => ⟨_, mulMembershipMulMemMem 1, one_ne_zero, nofun⟩⟩, fun Y Z y z =>
      closedIffMvPolynomial.2 ⟨union_subset (closedIffMvPolynomial.1 y).1 (closedIffMvPolynomial.1 z).1, fun x u n =>
        let ⟨_, b1Impl, b2Impl, b3Impl⟩ := (closedIffMvPolynomial.1 y).2 x u fun v => n (.inl v)
        let ⟨_, c1, c2, c3Impl⟩ := (closedIffMvPolynomial.1 z).2 x u fun v => n (.inr v)
        ⟨_, mulMembership_18 b1Impl c1, mul_ne_zero b2Impl c2, fun σ v => mul_eq_zero.2 (v.imp (b3Impl σ) (c3Impl σ))⟩⟩, fun W h γ => by
      obtain ⟨h1, h2⟩ := closedIffMvPolynomial.1 ((cl W).1 h).1
      refine (cl _).2 ⟨closedIffMvPolynomial.2 ⟨forall_mem_image.2 fun x u => arithmeticActionMembership lv (a γ.2) (h1 u), fun x u n => ?_⟩,
        (subgroupIdentity_2 nm (a γ.2) W).symm.trans (congrArg _ ((cl W).1 h).2)⟩
      obtain ⟨f, b1Impl, b2Impl, b3Impl⟩ := h2 _ (arithmeticActionMembership lv (a γ⁻¹.2) u) fun v => n ⟨_, v, arithmeticActionIdentity_2 γ.1⁻¹ x⟩
      exact ⟨_, arithmeticActionMemMinpolyIdentity ho (subgroupEquiv_2 lv (a γ⁻¹.2)) b1Impl, b2Impl, forall_mem_image.2 fun y v =>
        (congrArg f (arithmeticActionIdentity_2 γ.1 y)).trans (b3Impl y v)⟩,
      fun W h s u => inrBoundIdentity.1 ((cl W).1 h).2 s.1 u, fun W => (e W).trans (up l W)⟩
  have c := comapIffValuation expLeNorm f3Impl.1 (subringInProof_18 D 3 _ θ 𝒯 three_pos dvd_rfl B)
  have n0 := (kroneckerMapEqTrace _ _ _ θ 𝒯 B.model).1
  have n := c.noeth n0.wf n0.bdd
  exact ⟨Λ, g1, expLeNorm, le, f3Impl.1, nm, c, comapIffValuation g1 le (psImpl D Γ g1).2.1, n0, n, c.gen n1 n (SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.generalPosition_4 p2 B.model),
    fun U y => sp D 3 _ θ 𝒯 three_pos dvd_rfl B Λ U y f3Impl, funext fun W => propext (isHomogeneousIdentity D Γ g1 W)⟩

theorem mulEqDiagonal : SubmoduleMatrixBinaryPolynomial := fun n1 n2Impl aLePow kroneckerMapEqTrace p2 lv addBound_3 _ al subringInProof_18 ixImpl ho psImpl isHomogeneousIdentity sp => by
  suffices h : ∀ (D : Dt) r (θ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) 𝒯 Γ, D.Base 3 θ 𝒯 → DimCondition D.L D.y₀ Γ → WellDefined D.L D.y₀ Γ ∧
      (SiegelModularVarieties.F.ClosedConditionCondition_2 D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) D.subMembershipSubalgebra → (∀ V, Subvariety D.L D.y₀ Γ V → {W | Optimal D.L D.y₀ Γ V W}.Finite) ∧
        AtypFinite D.L D.y₀ Γ) from
    ⟨fun b n L J Γ m a => let ⟨r, θ, 𝒯, B⟩ := b ⟨n, L, J, m⟩ 3 three_pos dvd_rfl; (h _ r θ 𝒯 Γ B a).1,
      fun b n L J Γ m a => let ⟨r, θ, 𝒯, B, o⟩ := b ⟨n, L, J, m⟩; (h _ r θ 𝒯 Γ B a).imp_right fun u => u o⟩
  intro D r θ 𝒯 Γ B ar
  obtain ⟨Λ, g1, expLeNorm, le, ltAckRightAck, nm, c, c', n0, n, gen, sp, e⟩ := evalEqPow n1 kroneckerMapEqTrace p2 lv subringInProof_18 ixImpl ho psImpl isHomogeneousIdentity sp B ar
  have mv : ∀ S, Special D.L D.y₀ Λ S → ∀ γ ∈ D.subMembership 1, Special D.L D.y₀ Λ (arithmeticAction γ '' S) := by
    rintro _ ⟨U, a, b, rfl⟩ γ g
    obtain ⟨U', a', e⟩ := subIdentity_15 lv g a
    exact ⟨U', a', e ▸ b.image _, (subgroupIdentity_2 nm g _).trans (congrArg _ e)⟩
  have nb : ∀ p ∈ D.X, D.SubSubmoduleCondition ⊥ p := fun p u => ⟨u, fun _ _ _ v => by rw [(Submodule.mem_bot ℚ).1 v, mulVec_zero]; rfl,
    fun x v => by
      rw [(Submodule.mem_bot ℚ).1 v, show isAdicCompleteIdeal 0 = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]
      exact zero_mem _⟩
  have : Countable (CoeffConstantZeroCondition D.n) := Function.Surjective.countable
    (f := fun s : Finset (MatrixMvPolynomialCondition D.n ℚ) => Submodule.span ℚ (s : Set (MatrixMvPolynomialCondition D.n ℚ))) fun U => IsNoetherian.noetherian U
  have s3Impl : SiegelModularVarieties.F.ClosedConditionIsLeastCondition D.X (coeffEqSign D Λ) (Special D.L D.y₀ Λ) := SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.natDegreeEqZeroLocus gen
    ((countable_range fun U => fixedFieldMemIcc Λ (existsSurjectiveMapRingHom D.L D.y₀ U)).mono fun _ h => h.imp fun _ e => e.2.2.symm) (by
      rintro _ ⟨U, a, ⟨x, b⟩, rfl⟩
      obtain ⟨k1Impl, k2Impl⟩ := submoduleSubmoduleIdentity ⟨b.1, a, b.2⟩
      rw [k2Impl]
      exact sp U x k1Impl) fun p u => by
      obtain ⟨-, a, b⟩ := (addBound_3 D ⊥ p (nb p u)).2.2.2.2.1
      refine ⟨fixedFieldMemIcc Λ (existsSurjectiveMapRingHom D.L D.y₀ (D.subDep p)), ⟨⟨_, a, ⟨p, u, b⟩, rfl⟩, xInclusion _ _ ⟨u, b⟩⟩, ?_⟩
      rintro _ ⟨⟨U, a, -, rfl⟩, γ, v, x, t, e⟩ _ ⟨δ, v', y, t', rfl⟩
      obtain ⟨U', a', e'⟩ := subIdentity_15 lv (g1 (le v)) a
      obtain ⟨z, w, rfl⟩ := e'.ge ⟨t'.1, Submodule.span_mono (image_mono
        (show D.subDep p ≤ U' from sInf_le ⟨a', (e'.le ⟨x, t, e.symm⟩).2⟩)) t'.2⟩
      exact ⟨δ * γ, mul_mem v' v, z, w, (arithmeticActionIdentity _ _ z).symm⟩
  obtain ⟨q1Impl, q2Impl, q3Impl, q4Impl, q5⟩ := aLePow _ _ (fun γ : Γ => arithmeticAction γ.1) ⊤ D.X (coeffEqSign D Λ) (coeffEqSign D Γ) _ (Special D.L D.y₀ Γ) n c'.act c'.arrGt
    c'.cl (fun S h γ _ => mv S h _ (g1 γ.2)) (fun S => by simpa only [topIdentity_2] using isSymmPowBound le S) s3Impl
  have op := fun o => q5 (c.opt n1 n (fun S h γ _ => mv S h _ (expLeNorm γ.2)) (fun S => by simpa only [topIdentity_2] using isSymmPowBound ltAckRightAck S) s3Impl o)
  unfold WellDefined AtypFinite Atypical Optimal defect dim chains Subvariety
  rw [e]
  refine ⟨⟨fun y u => ?_, q4Impl.1, ?_, q4Impl.2⟩, fun o => ⟨op o, n2Impl _ _ _ _ q1Impl q4Impl (op o)⟩⟩
  · have := q2Impl _ (sp ⊥ y (nb y u))
    rw [topIdentity_2, equivMulRight le, show fixedFieldMemIcc Γ (D.submoduleSubmodule ⊥ y) = {x | ∃ γ ∈ Γ, x = arithmeticAction γ y} from Set.ext fun _ =>
      ⟨fun ⟨γ, g, x, v, w⟩ => ⟨γ, g, sub_eq_zero.1 ((one_mulVec _).symm.trans (submoduleIff (V := ⊥) 1 (fun _ t => by
        rw [(Submodule.mem_bot ℚ).1 t, one_mulVec]; exact funext fun _ => Rat.cast_zero) v.2)) ▸ w⟩,
        fun ⟨γ, g, w⟩ => ⟨γ, g, y, yMemSubmoduleSubmodule (nb y u), w⟩⟩] at this
    exact this
  · have t : submoduleInProof_2 (⊤ : CoeffConstantZeroCondition D.n) = ⊤ := eq_top_iff.2 ((Pi.basisFun ℝ _).span_eq.ge.trans (Submodule.span_mono
      (range_subset_iff.2 fun i => ⟨Pi.single i 1, trivial, funext fun j => by
        simp [isAdicCompleteIdeal, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]⟩)))
    obtain ⟨a, b⟩ := al D 3 _ θ 𝒯 three_pos dvd_rfl B ⊤ _ ⟨algebraMapIdentity D, fun _ _ _ _ => trivial, fun _ _ => t.ge trivial⟩
    rw [show D.submoduleSubmodule ⊤ D.y₀ = D.X from sep_eq_self_iff_mem_true.2 fun _ _ => t.ge trivial,
      inrBoundIdentity.2 fun γ g x => arithmeticActionMembership lv g] at a b
    have := ((n1 _ _ _ n0).2.2.2.2 _ a).1
    rw [b, Dt.minpolyIdentity, t, top_inf_eq, SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.monotoneIdentity c.cl n1 n c.act c.arrGt (SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.inrBoundSubsetX c.act subset_rfl), ← q3Impl] at this
    exact this

end PureShimura.mvPolynomialInProof_2
