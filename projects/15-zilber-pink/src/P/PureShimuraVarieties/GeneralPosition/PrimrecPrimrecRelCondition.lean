import P.PureShimuraVarieties.GeneralPosition.SchemeBranchSmoothCurveIntegralData
import P.PureShimuraVarieties.GeneralPosition.ForAllDataOverCondition
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord
import P.PureShimuraVarieties.GeneralPosition.SpecialisesMvPolynomialCondition

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.mvPolynomialInProof_2
open Matrix Complex Set Filter Topology SymplecticEmbeddingZilberPink.B SymplecticEmbeddingZilberPink.ToROfAssociativeAlgebraTheory
open PureShimura.AutomorphicForms (adjoinEqA Bd)
open SubdomainZilberPink.DiffContDiffOnDifferentiableOnData (closedIffMvPolynomial SpecialisesMvPolynomialCondition dimIdentity_2)
open Metric MvPolynomial
variable {D : Dt} {Λ Γ : Subgroup (memPts D.n)}

def PrimrecPrimrecRelCondition (D : Dt) (G : Subgroup (memPts D.n)) (U : CoeffConstantZeroCondition D.n) (S : Set (MatrixMvPolynomialCondition D.n ℝ)) : Prop := ∃ y, D.SubSubmoduleCondition U y ∧ S = fixedFieldMemIcc G (D.submoduleSubmodule U y)
theorem mulVecLinEqSubmoduleSubmodule (lv : F.CanonicalHeightsImpl) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) {γ} (g : γ ∈ D.subMembership 1) {U y} (h : D.SubSubmoduleCondition U y) :
    D.SubSubmoduleCondition (U.map (algebraMapIffMul γ).mulVecLin) (arithmeticAction γ y) ∧ arithmeticAction γ '' D.submoduleSubmodule U y = D.submoduleSubmodule (U.map (algebraMapIffMul γ).mulVecLin) (arithmeticAction γ y) := by
  obtain ⟨a, b, -⟩ := mulVecLinArithmeticAction D D _ U y ((lv D 1).2 γ (subgroupEquiv_2 lv g)) h
  rw [show matrixInProof_4 (algebraMapIffMul γ) = idealIdentity ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _] at a b
  exact ⟨a, b⟩
theorem matrixIdentity_28 {U y x} (h : x ∈ D.submoduleSubmodule U y) : D.submoduleSubmodule U x = D.submoduleSubmodule U y := Set.ext fun z => and_congr_right fun _ => by
  rw [← sub_add_sub_cancel z x y, (submoduleInProof_2 U).add_mem_iff_left h.2]
theorem inrBoundIff_4 (le : Λ ≤ Γ) (U S') : PrimrecPrimrecRelCondition D Γ U S' ↔ ∃ S, PrimrecPrimrecRelCondition D Λ U S ∧ S' = SiegelModularVarieties.F.inrBound (fun γ : Γ => arithmeticAction γ.1) ⊤ S := by
  simp only [topIdentity_2]
  exact ⟨fun ⟨y, a, e⟩ => ⟨_, ⟨y, a, rfl⟩, e.trans (equivMulRight le _).symm⟩,
    fun ⟨_, ⟨y, a, e⟩, e'⟩ => ⟨y, a, (e'.trans (congrArg _ e)).trans (equivMulRight le _)⟩⟩

theorem genClosedConditionGt (lv : F.CanonicalHeightsImpl) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) {κ : Type} {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} (K : SchemeBranchSmoothCurveIntegralData D θ Γ Λ) :
    SiegelModularVarieties.F.ClosedConditionIsLeastCondition D.X (coeffEqSign D Λ) fun S => ∃ U, PrimrecPrimrecRelCondition D Λ U S := by
  obtain ⟨g1, -, le, -, -, -, -, -, n, gen, sp, -⟩ := K
  have s1 : ∀ S, (∃ U, PrimrecPrimrecRelCondition D Λ U S) → SiegelModularVarieties.F.Subvariety D.X (coeffEqSign D Λ) S := fun S ⟨U, y, u, e⟩ => e ▸ sp U y u
  refine ⟨s1, fun W w => ?_⟩
  obtain ⟨_, ⟨⟨U, y, u, rfl⟩, l⟩, m⟩ := n.wf {S | (∃ U, PrimrecPrimrecRelCondition D Λ U S) ∧ W ⊆ S}
    ⟨_, ⟨⊤, D.y₀, ⟨algebraMapIdentity D, fun _ _ _ _ => trivial, fun _ _ => L.yMemSubmodule⟩, rfl⟩,
      fun x v => xInclusion _ _ ⟨(closedIffMvPolynomial.1 w.1).1 v, L.yMemSubmodule⟩⟩ fun S v => (s1 S v.1).1
  refine ⟨_, ⟨⟨U, y, u, rfl⟩, l⟩, ?_⟩
  rintro _ ⟨⟨U', y', u', rfl⟩, l'⟩
  have : Countable (FlipCondition D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (memPts D.n) := Units.val_injective.countable
  have k : ∀ γ ∈ {γ ∈ Λ | (D.submoduleSubmodule U y ∩ arithmeticAction γ '' D.submoduleSubmodule U' y').Nonempty},
      ∃ V, PrimrecPrimrecRelCondition D Λ V (fixedFieldMemIcc Λ (D.submoduleSubmodule U y ∩ arithmeticAction γ '' D.submoduleSubmodule U' y')) := fun γ ⟨g, x, a, b⟩ => by
    obtain ⟨p, q⟩ := mulVecLinEqSubmoduleSubmodule lv mulVecLinArithmeticAction (g1 (le g)) u'
    rw [q] at b ⊢
    refine ⟨_, x, L.submoduleIdentityMulVecLinApply ((dimInProof_3 D U y u).1 x a).1 ((dimInProof_3 D _ _ p).1 x b).1, congrArg _ ?_⟩
    rw [← matrixIdentity_28 a, ← matrixIdentity_28 b]
    exact Set.ext fun z => ⟨fun v => ⟨v.1.1, L.submoduleIdentity_4.ge ⟨v.1.2, v.2.2⟩⟩,
      fun v => ⟨⟨v.1, (L.submoduleIdentity_4.le v.2).1⟩, v.1, (L.submoduleIdentity_4.le v.2).2⟩⟩
  obtain ⟨_, ⟨γ, g, rfl⟩, z⟩ := gen W w _ ((to_countable _).image fun γ => fixedFieldMemIcc Λ (D.submoduleSubmodule U y ∩ arithmeticAction γ '' D.submoduleSubmodule U' y'))
    (forall_mem_image.2 fun γ g => (s1 _ (k γ g)).1) fun x v => by
      obtain ⟨α, a, p, hp, rfl⟩ := l v
      obtain ⟨β, b, q, hq, e⟩ := l' v
      have : p ∈ D.submoduleSubmodule U y ∩ arithmeticAction (α⁻¹ * β) '' D.submoduleSubmodule U' y' := ⟨hp, q, hq, by rw [arithmeticActionIdentity, ← e, arithmeticActionIdentity_2]⟩
      exact ⟨_, ⟨_, ⟨mul_mem (inv_mem a) b, p, this⟩, rfl⟩, α, a, p, this, rfl⟩
  refine (m ⟨k γ g, z⟩ fun _ ⟨δ, d, x, v, e⟩ => ⟨δ, d, x, v.1, e⟩).trans ?_
  rintro _ ⟨δ, d, _, ⟨-, x, v, rfl⟩, rfl⟩
  exact ⟨δ * γ, mul_mem d g.1, x, v, (arithmeticActionIdentity _ _ x).symm⟩
theorem differentiableOnGtBall (fr : SubringAddSubgroupCondition) {y : ℂ → MatrixMvPolynomialCondition D.n ℝ} {F : ℂ → FrameMatrix D.L D.y₀} (f1 : DifferentiableOn ℂ F (ball 0 1))
    (f2 : ∀ t ∈ ball (0 : ℂ) 1, IsFrame D.L D.y₀ (y t) (F t)) :
    DifferentiableOn ℂ (fun t => D.co D.y₀ (y t)) (ball 0 1) := by
  obtain ⟨_, T, d, _, -, analyticAtGtPolynomial, -, h⟩ := fr D
  have a1 : DifferentiableOn ℂ (fun t => D.co D.y₀ (y t)) (ball 0 1) := fun t u =>
    have k := fun t u => (h _ (f2 t u).1).2.2.2.2.2 _ (f2 t u)
    (((analyticAtGtPolynomial _).2 ((k t u).2.elim fun _ w => w.2.2.trans_ne w.1)).differentiableAt.comp_differentiableWithinAt t
      (f1 t u)).congr (fun s v => (k s v).1.symm) (k t u).1.symm
  exact a1
theorem aevalIffOfApplyGt (hc : Lie.PtsBijOnCondition) (aevalIff_2 : G.MetricBallCondition_2) {y : ℂ → MatrixMvPolynomialCondition D.n ℝ} {F : ℂ → FrameMatrix D.L D.y₀} (f1 : DifferentiableOn ℂ F (ball 0 1))
    (f2 : ∀ t ∈ ball (0 : ℂ) 1, IsFrame D.L D.y₀ (y t) (F t)) (f3Impl : D.MetricBallCondition y) {a : ℕ}
    (tr : MvPolynomialMetricCondition_2 a fun t (p : Fin D.n × Fin (complexDimension D.L D.y₀)) => F t p.1 p.2) : SiegelModularVarieties.MvPolynomialMetricCondition a fun t => D.co D.y₀ (y t) := by
  refine aevalIff_2 D y (fun t => of fun p q => if h : q.1 < complexDimension D.L D.y₀ then F t p ⟨q, h⟩ else 0) a f3Impl (fun p => ?_)
    (fun t u => ⟨?_, ?_⟩) fun j => ?_
  · simp only [SiegelModularVarieties.existsNeZeroInjective, of_apply]
    split_ifs
    exacts [differentiableOn_pi.1 (differentiableOn_pi.1 f1 _) _, differentiableOn_const _]
  · have : (1 - D.natDegreeNeEval_2 (y t)) * of (F t) = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, mulIdentity_99, ← comapIdentityEqOfRealHom_2, SymplecticEmbeddingZilberPink.RankConjTransposeMulSelfMatrixConjTheory.mulEqInter (D := SymplecticEmbeddingZilberPink.RankConjTransposeMulSelfMatrixConjTheory.matrixInProof_8 _) (f2 t u).2.1, sub_self]
    ext p q
    simp only [Matrix.mul_apply, of_apply]
    split_ifs with h
    exacts [congrFun (congrFun this p) ⟨q, h⟩, by simp]
  · have le : complexDimension D.L D.y₀ ≤ D.n := (Nat.div_le_self _ _).trans (rank_le_width _)
    refine ⟨(1 : FlipCondition D.n ℂ).submatrix id (Fin.castLE le) * _, Eq.trans ((Matrix.mul_assoc _ _ _).symm.trans
      (congrArg (· * _) ?_)) (mulIdentity_347 (addEqSub hc (f2 t u).1) (mvPolynomialEqAeval (f2 t u).1) (f2 t u).2.1 (f2 t u).2.2).symm⟩
    ext p q
    simp [Matrix.mul_apply, one_apply]
  · by_cases z : ∀ i, (j i).2.1 < complexDimension D.L D.y₀
    · simpa only [SiegelModularVarieties.existsNeZeroInjective, of_apply, z, dif_pos] using tr fun i => ((j i).1, ⟨_, z i⟩)
    · obtain ⟨i, z⟩ := not_forall.1 z
      exact ⟨X i, X_ne_zero i, fun t _ => (eval_X i).trans (dif_neg z)⟩
theorem ballLtDim (n1 : SiegelModularVarieties.F.submoduleMatrix) (k1Impl : SiegelModularVarieties.F.submoduleMatrix_9) (k2Impl : SiegelModularVarieties.F.ModelClosedConditionCondition_2) (kroneckerMapEqTrace : SiegelModularVarieties.F.ModelClosedConditionCondition) (hc : Lie.PtsBijOnCondition) (fr : SubringAddSubgroupCondition) (ch : BasisDifferentiableCondition) (as : SequenceOfBlowupsCondition)
    (aevalIff_2 : G.MetricBallCondition_2) {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) (K : SchemeBranchSmoothCurveIntegralData D θ Γ Λ)
    (q1Impl : SiegelModularVarieties.F.EmptyClosedUnionDimData D.X (coeffEqSign D Γ)) (q4Impl : ∀ U y, D.SubSubmoduleCondition U y → SiegelModularVarieties.F.ClosedImpl D.X (coeffEqSign D Γ) (fixedFieldMemIcc Γ (D.submoduleSubmodule U y)))
    (d3 : ∀ Z, SiegelModularVarieties.F.Subvariety D.X (coeffEqSign D Λ) Z →
      SiegelModularVarieties.F.dim D.X (coeffEqSign D Γ) (fixedFieldMemIcc Γ Z) = SiegelModularVarieties.F.dim D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) (fixedFieldMemIcc (D.subMembership 3) Z))
    (mulLePow : ∀ U y, D.SubSubmoduleCondition U y → SiegelModularVarieties.F.dim D.X (coeffEqSign D Γ) (fixedFieldMemIcc Γ (D.submoduleSubmodule U y)) = D.minpolyIdentity U y)
    (y : ℂ → MatrixMvPolynomialCondition D.n ℝ) (F : ℂ → FrameMatrix D.L D.y₀) (f1 : DifferentiableOn ℂ F (ball 0 1))
    (f2 : ∀ t ∈ ball (0 : ℂ) 1, IsFrame D.L D.y₀ (y t) (F t)) (f3Impl : ∃ t ∈ ball (0 : ℂ) 1, y t ≠ y 0) :
    ∃ S, (∃ U, PrimrecPrimrecRelCondition D Γ U S) ∧ y '' ball 0 1 ⊆ S ∧ ∀ V a, SiegelModularVarieties.F.Subvariety D.X (coeffEqSign D Γ) V → y '' ball 0 1 ⊆ V →
      MvPolynomialMetricCondition_2 a (fun t (p : Fin D.n × Fin (complexDimension D.L D.y₀)) => F t p.1 p.2) →
        SiegelModularVarieties.F.dim D.X (coeffEqSign D Γ) S < a + SiegelModularVarieties.F.dim D.X (coeffEqSign D Γ) V := by
  obtain ⟨-, -, -, -, -, c, c', -, n, -⟩ := K
  have a1 := differentiableOnGtBall fr f1 f2
  have a0 := fun a => aevalIffOfApplyGt hc aevalIff_2 f1 f2 ⟨differentiableOn_pi.1 a1, fun t u => (f2 t u).1, f3Impl⟩ (a := a)
  obtain ⟨t₀, h₀, f3Impl⟩ := f3Impl
  obtain ⟨-, -, -, -, ψ, -, c3Impl⟩ := ch D
  have o := mem_ball_self (x := (0 : ℂ)) one_pos
  have a2 : ∀ f, D.OpensDifferentiableAtToMulData f → AnalyticOnNhd ℂ (fun t => f (y t)) (ball 0 1) := fun f ⟨φ, p, q⟩ =>
    ((p.comp a1 fun t u => ⟨_, (f2 t u).1, rfl⟩).congr fun t u => q _ (f2 t u).1).analyticOnNhd isOpen_ball
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 (B.model.ne _ (f2 0 o).1)
  obtain ⟨ρ, ackBound_4, hρ⟩ := Metric.eventually_nhds_iff_ball.1 (((a2 _ (B.differentiableAtGtTop c₀).1 0 o).continuousAt.eventually_ne hc₀).and
    (ball_mem_nhds (0 : ℂ) one_pos))
  have m : ∀ t ∈ ball (0 : ℂ) 1, θ (y (ρ * t)) c₀ ≠ 0 ∧ ρ * t ∈ ball (0 : ℂ) 1 := fun t u => hρ _ (mem_ball_zero_iff.2 (by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ackBound_4.le]
    exact mul_lt_of_lt_one_right ackBound_4 (mem_ball_zero_iff.1 u)))
  have pc := (convex_ball (0 : ℂ) 1).isPreconnected
  have ext : ∀ f, D.OpensDifferentiableAtToMulData f → (∀ t ∈ ball (0 : ℂ) 1, f (y (ρ * t)) = 0) → ∀ t ∈ ball (0 : ℂ) 1, f (y t) = 0 := fun f p q =>
    (a2 f p).eqOn_zero_of_preconnected_of_eventuallyEq_zero pc o (mem_of_superset (ball_mem_nhds 0 ackBound_4) fun t u =>
      (congrArg (fun s => f (y s)) (mul_div_cancel₀ t (ofReal_ne_zero.2 ackBound_4.ne')).symm).trans (q _ (mem_ball_zero_iff.2 (by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ackBound_4.le, div_lt_one ackBound_4]
        exact mem_ball_zero_iff.1 u))))
  obtain ⟨U, u1, primrecGtUnpair, wittVector⟩ := as D 3 _ θ 𝒯 three_pos dvd_rfl B (fun t => y (ρ * t)) c₀
    ⟨differentiableOn_pi.1 (a1.comp ((differentiable_id.const_mul _).differentiableOn) fun t u => (m t u).2),
      fun t u => (f2 _ (m t u).2).1, by_contra fun z => f3Impl ((c3Impl _ (f2 t₀ h₀).1).symm.trans ((congrArg ψ (funext fun i =>
        sub_eq_zero.1 (ext (fun x => D.co D.y₀ x i - D.co D.y₀ (y 0) i)
          ⟨_, ((differentiable_apply i).sub_const _).differentiableOn, fun _ _ => rfl⟩ (fun t u => by
            rw [show y (ρ * t) = y (ρ * 0) from by_contra fun w => z ⟨t, u, w⟩, mul_zero, sub_self]) t₀ h₀))).trans
        (c3Impl _ (f2 0 o).1)))⟩ fun t u => (m t u).1
  refine ⟨_, ⟨U, _, u1, rfl⟩, forall_mem_image.2 fun t u => by_contra fun z => ?_, fun V a v l tr => ?_⟩
  · obtain ⟨f, ⟨_, p, -⟩, b1Impl, b2Impl⟩ := (closedIffMvPolynomial.1 (q4Impl U _ u1)).2 _ (f2 t u).1 z
    exact b1Impl (ext f p (fun s w => b2Impl _ (xInclusion _ _ (primrecGtUnpair s w))) t u)
  refine (mulLePow U _ u1).trans_lt (wittVector a (SiegelModularVarieties.F.dim D.X (coeffEqSign D Γ) V)
    (fun j => (a0 a tr j).imp fun P b => ⟨b.1, fun t u => b.2 _ (m t u).2⟩) fun j => ?_)
  have hl : ∀ f ∈ SiegelModularVarieties.F.isHomogeneousIdentity θ, D.OpensDifferentiableAtToMulData f := fun f ⟨_, P, _, _, e⟩ => e ▸ (mvPolynomialMemMinpolyIdentity B.differentiableAtGtTop P).1
  have z := (k2Impl _ _ _ θ 𝒯 B.model).1 (y '' ball 0 1) (forall_mem_image.2 fun t u => (f2 t u).1) ⟨_, 0, o, rfl⟩
    fun f p f' p' w => ((a2 f (hl f p)).eq_zero_or_eq_zero_of_mul_eq_zero (a2 f' (hl f' p')) (fun t u => w _ ⟨t, u, rfl⟩)
      pc).imp forall_mem_image.2 forall_mem_image.2
  have z1Impl : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ {x ∈ D.X | ∀ f ∈ SiegelModularVarieties.F.isHomogeneousIdentity θ, (∀ p ∈ y '' ball 0 1, f p = 0) → f x = 0} :=
    fun t u => ⟨(f2 t u).1, fun _ _ w => w _ ⟨t, u, rfl⟩⟩
  obtain ⟨v1, v2⟩ := (c'.cl V).1 v.1
  obtain ⟨Z, z2Impl, powMemAddSubmonoid, finCasesExacts⟩ := SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.closedConditionIdentity_2 c.cl n1 n c.act c.arrGt z v1 fun x u => by_contra fun w =>
    let ⟨f, b1Impl, b2Impl, b3Impl⟩ := (closedIffMvPolynomial.1 (c.inrBound v1)).2 x u.1 w
    b2Impl (u.2 f b1Impl fun p t => b3Impl p ((topIdentity_2 _ V).ge (xInclusion _ _ (l t))))
  rw [← finCasesExacts, topIdentity_2] at z z1Impl
  exact (rel k1Impl k2Impl kroneckerMapEqTrace B.model z ⟨_, z1Impl 0 o, hc₀⟩ ((d3 Z z2Impl).ge.trans ((n1 _ _ _ q1Impl).2.2.2.1 _ _
    ((topIdentity_2 Γ Z).ge.trans ((SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.inrBoundInclusion powMemAddSubmonoid).trans v2.le)))) j).imp fun R b => ⟨b.1, fun t s => b.2 _ (z1Impl _ (m t s).2) (m t s).1⟩

theorem matrixAckMembership (n1 : SiegelModularVarieties.F.submoduleMatrix) (aLePow : SiegelModularVarieties.F.SubgroupClosedCondition) (k1Impl : SiegelModularVarieties.F.submoduleMatrix_9) (k2Impl : SiegelModularVarieties.F.ModelClosedConditionCondition_2) (kroneckerMapEqTrace : SiegelModularVarieties.F.ModelClosedConditionCondition) (p2 : SiegelModularVarieties.F.BinaryPolynomialImpl) (hc : Lie.PtsBijOnCondition)
    (lv : F.CanonicalHeightsImpl) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (fr : SubringAddSubgroupCondition) (ch : BasisDifferentiableCondition) (ixImpl : OneCardCondition) (ho : CastGtContinuousOnCondition) (psImpl : SubMembershipClosedCondition) (isHomogeneousIdentity : MatrixIsHomogeneousCondition) (sp : SubringCharZeroCondition_3)
    (snd : SubringBaseCondition → InlIdentityUnivCondition) : G.ForAllDataOverCondition := fun boundedDegreePolynomial as al subringInProof_18 aevalIff_2 _ ge => by
  suffices h : ∀ (D : Dt) Γ, DimCondition D.L D.y₀ Γ → ClosedConditionDimCondition_4 D.L D.y₀ Γ ∧ FrameDifferentiableOnCondition D.L D.y₀ Γ ∧ ClosedConditionSubmoduleCondition_4 D.L D.y₀ Γ from
    fun n L J Γ m a => ⟨snd boundedDegreePolynomial n L J Γ m a, h ⟨n, L, J, m⟩ Γ a⟩
  intro D Γ ar
  obtain ⟨r, θ, 𝒯, B⟩ := boundedDegreePolynomial D 3 three_pos dvd_rfl
  obtain ⟨Λ, K⟩ := evalEqPow n1 kroneckerMapEqTrace p2 lv subringInProof_18 ixImpl ho psImpl isHomogeneousIdentity sp B ar
  have s3Impl := genClosedConditionGt lv dimInProof_3 mulVecLinArithmeticAction K
  have axImpl := ballLtDim n1 k1Impl k2Impl kroneckerMapEqTrace hc fr ch as aevalIff_2 B K
  obtain ⟨g1, expLeNorm, le, ltAckRightAck, nm, c, c', n0, n, gen, sp, e⟩ := K
  have t1 : ∀ {G}, G ≤ D.subMembership 1 → ∀ U (γ : G), ∃ U', ∀ S, PrimrecPrimrecRelCondition D Λ U S → PrimrecPrimrecRelCondition D Λ U' (arithmeticAction γ.1 '' S) := fun a U γ =>
    ⟨_, fun S ⟨y, u, e⟩ => ⟨_, (mulVecLinEqSubmoduleSubmodule lv mulVecLinArithmeticAction (a γ.2) u).1, by rw [e, subgroupIdentity_2 nm (a γ.2), (mulVecLinEqSubmoduleSubmodule lv mulVecLinArithmeticAction (a γ.2) u).2]⟩⟩
  obtain ⟨q1Impl, -, -, q4Impl, -⟩ := aLePow _ _ (fun γ : Γ => arithmeticAction γ.1) ⊤ D.X (coeffEqSign D Λ) (coeffEqSign D Γ) (fun S => ∃ U, PrimrecPrimrecRelCondition D Λ U S)
    (fun S => ∃ U, PrimrecPrimrecRelCondition D Γ U S) n c'.act c'.arrGt c'.cl (fun S ⟨U, h⟩ γ _ => (t1 g1 U γ).imp fun _ u => u S h) (fun S' => ⟨fun ⟨U, h⟩ => ((inrBoundIff_4 le U S').1 h).imp
      fun _ u => ⟨⟨U, u.1⟩, u.2⟩, fun ⟨S, ⟨U, h⟩, e⟩ => ⟨U, (inrBoundIff_4 le U S').2 ⟨S, h, e⟩⟩⟩) s3Impl
  have d3 : ∀ Z, SiegelModularVarieties.F.Subvariety D.X (coeffEqSign D Λ) Z →
      SiegelModularVarieties.F.dim D.X (coeffEqSign D Γ) (fixedFieldMemIcc Γ Z) = SiegelModularVarieties.F.dim D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) (fixedFieldMemIcc (D.subMembership 3) Z) := fun Z z => by
    rw [← topIdentity_2, ← topIdentity_2, dimIdentity_2 c.cl n1 n c.act c.arrGt z, dimIdentity_2 c'.cl n1 n c'.act c'.arrGt z]
  have mulLePow : ∀ U y, D.SubSubmoduleCondition U y → SiegelModularVarieties.F.dim D.X (coeffEqSign D Γ) (fixedFieldMemIcc Γ (D.submoduleSubmodule U y)) = D.minpolyIdentity U y := fun U y u => by
    rw [← equivMulRight le, d3 _ (sp U y u), equivMulRight ltAckRightAck, (al D 3 _ θ 𝒯 three_pos dvd_rfl B U y u).2]
  have natDegreeEqQ : matrixEqCard D.L D.y₀ Γ = fun U y => fixedFieldMemIcc Γ (D.submoduleSubmodule U y) := funext fun U => funext fun y => Set.ext fun _ =>
    ⟨fun ⟨γ, g, x, a, b, e⟩ => ⟨γ, g, x, ⟨a, b⟩, e⟩, fun ⟨γ, g, x, a, e⟩ => ⟨γ, g, x, a.1, a.2, e⟩⟩
  have ty := c'.actArrGt n1 n (t1 g1) (inrBoundIff_4 le) s3Impl (c.closedConditionWInclusion_2 n1 n (t1 expLeNorm) (inrBoundIff_4 ltAckRightAck) s3Impl fun V v =>
    (ge D 3 _ θ 𝒯 three_pos dvd_rfl B V v).imp fun 𝒰 u => ⟨u.1, fun W w => (u.2 W w).imp fun U a =>
      ⟨a.1, a.2.elim fun y b => ⟨_, ⟨y, b.1, rfl⟩, b.2⟩⟩⟩)
  unfold ClosedConditionDimCondition_4 FrameDifferentiableOnCondition ClosedConditionSubmoduleCondition_4 ClosedConditionCondition_5 sInfDim_2 IsLeastCondition_2 dim chains Subvariety
  rw [e, natDegreeEqQ]
  exact ⟨⟨fun U y u => ⟨q4Impl.1 _ ⟨U, y, u, rfl⟩, mulLePow U y u⟩, q4Impl.2⟩, axImpl q1Impl (fun U y u => (q4Impl.1 _ ⟨U, y, u, rfl⟩).1) d3 mulLePow, fun V v =>
    (ty V v).imp fun 𝒰 u => ⟨u.1, fun W w => (u.2 W w).imp fun U a => ⟨a.1, a.2.elim fun S b => b.1.elim fun y z =>
      ⟨y, z.1, (congrArg (IsLeast _) z.2).mp b.2⟩⟩⟩⟩

end PureShimura.mvPolynomialInProof_2
