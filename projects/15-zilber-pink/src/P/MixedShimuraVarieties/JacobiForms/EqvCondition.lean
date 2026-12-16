import P.MixedShimuraVarieties.JacobiForms.AddPos
import P.MixedShimuraVarieties.CutOutByForms.TransitionMap
import P.MixedShimuraVarieties.JacobiForms.OrderReductionHypotheses

set_option autoImplicit false
noncomputable section
namespace MixedShimura.T
open PureShimura PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition SubmoduleFinAttributeCandData Module
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F
open OptimalSubvarieties (detNeAlgebraMap)
open OptimalSubvarieties.JacobiForms (up computableGtSub closedInProof_3 closedMem transitionMapImpl mvPolynomialIffEven)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r}

theorem countableSubmodule_2 (V : Type) [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] [Countable V] : Countable (Submodule ℚ V) :=
  Function.Surjective.countable (show Function.Surjective fun s : Finset V => Submodule.span ℚ (s : Set V) from fun U => IsNoetherian.noetherian U)
theorem countableInProof_11 : Countable (B.L r) :=
  have : Countable (SiegelModularVarieties.matrixSymplecticGroup (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have := countableSubmodule_2 (SiegelModularVarieties.matrixSymplecticGroup (g + r) ℚ)
  have : Countable (SiegelModularVarieties.Lie (g + r)) := LieSubalgebra.toSubmodule_injective.countable
  have := countableSubmodule_2 (MatrixMvPolynomialCondition B.E.n ℚ)
  inferInstance
theorem sMODIffPow_2 {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] {A A' : Submodule ℂ V} (h : A ≤ A') (t : Submodule ℂ V) :
    finrank ℂ A + finrank ℂ ↥(A' ⊓ t) ≤ finrank ℂ A' + finrank ℂ ↥(A ⊓ t) := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, ← inf_assoc, inf_eq_left.2 h]
  exact Nat.add_le_add_right (Submodule.finrank_mono (sup_le h inf_le_left)) _
theorem submoduleSubmoduleInclusion_4 {l l' : B.L r} (h : l ≤ l') (z : B.P r) : submoduleSubmodule l z ⊆ submoduleSubmodule l' z := fun _ t => ⟨OptimalSubvarieties.submoduleSubmoduleInclusion h.1 _ t.1, t.2.1, TorCondition.submoduleBound h.2 t.2.2⟩
theorem submoduleSpanMonoLe_6 {V W : Set (B.P r)} (h : V ⊆ W) (z : B.P r) : SubmoduleFinAttributeCandData.aevalNeElim V z ≤ SubmoduleFinAttributeCandData.aevalNeElim W z :=
  Submodule.span_mono fun _ ⟨β, a, b, c⟩ => ⟨β, a, b.mono fun _ t => h t, c⟩
variable (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (traceMemSpan : BaseVarSubMembershipCondition) (maxLeMaxRightMap : 3 ∣ M)
include a x traceMemSpan maxLeMaxRightMap
theorem baseVarFilterMembershipMem {κ : Type} {θ : B.P r → κ → ℂ} (finsuppAntidiagIffDegree : ∀ x ∈ B.X r, ∀ z ∈ B.X r, IdealIndRenameBindData (θ x) (θ z) ↔ z ∈ fixedFieldMemIcc M (submoduleSubmodule (detNeAlgebraMap g 𝔲, ⊥) x))
    {z} (m : z ∈ B.X r) {γ} (u : γ ∈ OptimalSubvarieties.subgroupInProof_5 g r M) {δ} (v : δ ∈ B.D.subMembership M) : valuationStrictBound γ δ z ∈ B.X r ∧ IdealIndRenameBindData (θ z) (θ (valuationStrictBound γ δ z)) :=
  let ⟨_, _, _, t, _⟩ := (traceMemSpan g r B).1 γ (OptimalSubvarieties.baseVarInProof_2 a.l u) δ (subMembershipLePow x.lv _ maxLeMaxRightMap v)
  ⟨(t z m).1, (finsuppAntidiagIffDegree z m _ (t z m).1).2 ⟨γ, u, δ, v, z, ⟨OptimalSubvarieties.yMemSubmoduleSubmodule _ m.1, TorCondition.yMemSubmoduleSubmodule ((filterMembership B m.1).2 m.2)⟩, rfl⟩⟩

theorem coeffX_22 (y : SubgroupZModSpanIdentityDerivation) (l1 : LieMinpolyIdentityCondition) (l2Impl : MinpolyIdentityIsOpenCondition) (mapDomainEqDegree : MeasurableSpaceMeasureCondition) {B₂ : SubmoduleFinAttributeCandData (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (valuationLtOne_3 : SubgroupZModCondition_2 e)
    (subIsSymm : ∀ S ∈ 𝔲, S.IsSymm) {κ κ₂ : Type} [Fintype κ] [Fintype κ₂] {θ : B.P r → κ → ℂ} {Θ : B₂.P (r + r) → κ₂ → ℂ} {𝒯 hBaseInProof_4 ζ}
    (finsuppAntidiagIffDegree : ModelInProof (B.X r) θ 𝒯) (starIdentity_2 : ∀ x ∈ B.X r, ∀ z ∈ B.X r, IdealIndRenameBindData (θ x) (θ z) ↔ z ∈ fixedFieldMemIcc M (submoduleSubmodule (detNeAlgebraMap g 𝔲, ⊥) x))
    (modelInProof_51 : ModelInProof (B₂.X (r + r)) Θ hBaseInProof_4)
    (hAddMembership_2 : ∀ x ∈ B₂.X (r + r), ∀ z ∈ B₂.X (r + r), IdealIndRenameBindData (Θ x) (Θ z) ↔ z ∈ fixedFieldMemIcc M (submoduleSubmodule (detNeAlgebraMap (g + g) (primrecGtUnpair 𝔲), ⊥) x))
    (al : ∀ l x, SubSubmoduleCondition l x → detNeAlgebraMap g 𝔲 ≤ l.1 → Subvariety (B.X r) (isHomogeneousIdentity θ) (fixedFieldMemIcc M (submoduleSubmodule l x)) ∧
      dim (B.X r) (isHomogeneousIdentity θ) (fixedFieldMemIcc M (submoduleSubmodule l x)) + finrank ℚ 𝔲 = minpolyIdentity l x)
    (al₂ : ∀ l x, SubSubmoduleCondition l x → detNeAlgebraMap (g + g) (primrecGtUnpair 𝔲) ≤ l.1 → Subvariety (B₂.X (r + r)) (isHomogeneousIdentity Θ) (fixedFieldMemIcc M (submoduleSubmodule l x)) ∧
      dim (B₂.X (r + r)) (isHomogeneousIdentity Θ) (fixedFieldMemIcc M (submoduleSubmodule l x)) + finrank ℚ (primrecGtUnpair 𝔲) = minpolyIdentity l x)
    (finsuppStrictBound : ∀ W (𝒞 : Set (Set (B.P r))), Subvariety (B.X r) (isHomogeneousIdentity θ) W → 𝒞.Countable → (∀ Z ∈ 𝒞, ClosedImpl (B.X r) (isHomogeneousIdentity θ) Z) → W ⊆ ⋃₀ 𝒞 →
      ∃ Z ∈ 𝒞, W ⊆ Z) (mvPolynomialEqAeval_2 : Spec (B₂.X (r + r)) Θ (subMembershipSubalgebra M (primrecGtUnpair 𝔲)) (aevalIdentity_2 M (primrecGtUnpair 𝔲)) (EncArrTopEncData M) ζ)
    (zp : ClosedConditionCondition_2 (B₂.X (r + r)) (isHomogeneousIdentity Θ) (subMembershipSubalgebra M (primrecGtUnpair 𝔲)))
    (c2 : ∀ W, ClosedImpl (B.X r ×ˢ B.X r) (isHomogeneousIdentity fun p => evalEqSuccAbove (θ p.1) (θ p.2)) W ↔ ClosedImpl (B.X r ×ˢ B.X r) (isHomogeneousIdentity fun p => Θ (jjImpl e p.1 p.2)) W)
    {p} (hp : p ∈ B.X r) : ClosedConditionIsLeastCondition (B.X r) (isHomogeneousIdentity θ) (DifferentiableExpSubmoduleDimData M 𝔲 p) ∧ ClosedConditionCondition_2 (B.X r) (isHomogeneousIdentity θ) (DifferentiableExpSubmoduleDimData M 𝔲 p) := by
  have no := (a.G.f.coeffX_2 _ _ _ _ _ finsuppAntidiagIffDegree).1
  have hCoeffXIdentity := (a.G.f.coeffX_2 _ _ _ _ _ modelInProof_51).1
  have m : ∀ z ∈ B.X r, jjImpl e p z ∈ B₂.X (r + r) := fun z t => (arithmeticMemR_2 valuationLtOne_3).2 ⟨hp, t⟩
  have m₂ : ∀ q ∈ B.X r ×ˢ B.X r, jjImpl e q.1 q.2 ∈ B₂.X (r + r) := fun q t => (arithmeticMemR_2 valuationLtOne_3).2 t
  have ad := fun l Z => ((l1 _ (r + r) B₂).2 l Z).1
  have finrankEqProd := fun l Z => ((l1 _ (r + r) B₂).2 l Z).2
  have existsSubalgebraIsAlgebraic := @addIff_31 g r M 𝔲 B B₂ e a y valuationLtOne_3 p subIsSymm mapDomainEqDegree
  obtain ⟨𝔭, p1, p2⟩ := (a.l.extInProof_3 g r).2.1
  obtain ⟨E₂, e₂, p₂⟩ := y.pd B.E B.E
  have mapDomainEqDegree := (mapDomainEqDegree g r B B B₂ e E₂ e₂ valuationLtOne_3 p₂).1 p hp
  have cl : ∀ W, ClosedImpl (B.X r) (isHomogeneousIdentity θ) W ↔ ClosedImpl (B.X r) (isHomogeneousIdentity fun z => Θ (jjImpl e p z)) W := fun W => ⟨fun c =>
    supportEqAlgebraMap ((c2 (B.X r ×ˢ W)).1 (closedInProof_4 (closedGt_4 (φ := fun q : B.P r × B.P r => θ q.2) (ψ := fun q : B.P r × B.P r => θ q.1)
      (supportEqAlgebraMap c Prod.snd id (Set.prod_mono_right (computableGtSub c))
      fun q t => ⟨t.2, fun _ => rfl, and_iff_right t.1⟩) fun q t => finsuppAntidiagIffDegree.ne _ t.1) Prod.swap fun _ _ => mul_comm _ _)) (Prod.mk p) id (computableGtSub c)
      fun z t => ⟨⟨hp, t⟩, fun _ => rfl, (and_iff_right hp).symm⟩, fun c => closedIffMvPolynomial.2 ⟨computableGtSub c, fun z t n => by
    obtain ⟨k, P, u, v, w⟩ := (closedIffMvPolynomial.1 c).2 z t n
    obtain ⟨k', P', u', v', w'⟩ := (closedIffMvPolynomial.1 (closedInProof_8 (v := θ p) (ψ := θ) (supportEqAlgebraMap (X := B.X r) (W := {z ∈ B.X r | MvPolynomial.eval (Θ (jjImpl e p z)) P = 0}) ((c2 _).2
      ⟨{fun q : B.P r × B.P r => MvPolynomial.eval (Θ (jjImpl e q.1 q.2)) P}, Set.singleton_subset_iff.2 ⟨k, P, u, fun _ => trivial, rfl⟩, rfl⟩) (Prod.mk p) id
      (fun _ h => h.1) fun z t => ⟨⟨hp, t⟩, fun _ => rfl, and_congr (iff_of_true t ⟨hp, t⟩) (by simp)⟩))).2 z t fun h => w h.2
    exact ⟨k', P', u', fun q h => v' q ⟨computableGtSub c h, v q h⟩, w'⟩⟩⟩
  have ratFunc_6 : ClosedImpl (B₂.X (r + r)) (isHomogeneousIdentity Θ) (up (B₂.X (r + r)) Θ (jjImpl e p) (B.X r)) := by
    obtain ⟨𝔥, h⟩ := (a.l.lieCondition g r g r).2.2.2 𝔭 𝔭 𝔭 (fun A => (p1 A).1) le_rfl 𝔭.le_normalizer le_rfl
    have h1 : ∀ q ∈ B.X r ×ˢ B.X r, IntegralIdentityLogCondition (𝔥, ⊤) (jjImpl e q.1 q.2) := fun q t => ⟨(h _).2 ⟨_, _, rfl, (p2 _ t.1.1).1, (p2 _ t.2.1).1,
      (p2 _ t.1.1).2.1.ge t.2.1⟩, (filterMembership B₂ (m₂ q t).1).2 (m₂ q t).2, fun _ _ _ _ => trivial, L.yMemSubmodule⟩
    obtain ⟨o, w⟩ := ad _ _ (h1 (p, p) ⟨hp, hp⟩)
    have c := (al₂ _ _ o (subfieldInProof_56 a.l (isSymmInProof_12 subIsSymm) o.1.1 fun Y t => by
      obtain ⟨Z, u, Z', u', rfl⟩ := (submoduleSubmoduleIff_2 a.l subIsSymm hp.1 hp.1).1 t
      exact ((w _).2 (h1 ((Z, p.2), (Z', p.2)) ⟨⟨u.1, hp.2⟩, u'.1, hp.2⟩)).1)).1.1
    have c' : ClosedImpl (B₂.X (r + r)) (isHomogeneousIdentity Θ) (up (B₂.X (r + r)) Θ (fun q : B.P r × B.P r => jjImpl e q.1 q.2) (B.X r ×ˢ B.X r)) := by
      convert c using 1
      refine Set.Subset.antisymm (fun Z ⟨t, q, u, v⟩ => qMemW c (xMembership ((w _).2 (h1 q u))) t v) ?_
      rintro _ ⟨γ, u, δ, v, ⟨Z, t⟩, z, rfl⟩
      obtain ⟨T, T', rfl, -⟩ := (h Z).1 ((w _).1 z).1
      obtain ⟨t, t', rfl⟩ := uEqElimBound e t
      have s := pMembership_16 valuationLtOne_3 (p := (T, t)) (z := (T', t')) ((w _).1 z)
      obtain ⟨i, j⟩ := baseVarFilterMembershipMem a x traceMemSpan maxLeMaxRightMap hAddMembership_2 ((arithmeticMemR_2 valuationLtOne_3).2 s) u v
      exact ⟨i, ((T, t), (T', t')), s, j⟩
    convert closedInProof_3 c' ((c2 _).1 (closedGt_4 (idealInclusion (φ := fun q : B.P r × B.P r => θ q.1) (finsuppAntidiagIffDegree.ne p hp) fun q t => finsuppAntidiagIffDegree.ne _ t.1) fun q t => finsuppAntidiagIffDegree.ne _ t.2))
      using 1
    refine Set.Subset.antisymm (fun Z ⟨t, z, u, v⟩ => ⟨t, (p, z), ⟨⟨hp, u⟩, oneNeZeroOneSmul_3 _⟩, v⟩) fun Z ⟨t, q, ⟨u, v⟩, s⟩ =>
      ⟨t, q.2, u.2, OptimalSubvarieties.C.mulNeZeroSmulSmul (qMemW ((c2 _).2 (idealInclusion (modelInProof_51.ne _ (m _ u.2)) fun q t => modelInProof_51.ne _ (m₂ q t))) (p := (p, q.2))
        ⟨⟨hp, u.2⟩, oneNeZeroOneSmul_3 _⟩ u (mulNeZeroMulMulMulCommMap v (oneNeZeroOneSmul_3 _))).2 s⟩
  have isUnitDet : ∀ W, ClosedImpl (B.X r) (isHomogeneousIdentity θ) W → {z ∈ B.X r | jjImpl e p z ∈ up (B₂.X (r + r)) Θ (jjImpl e p) W} = W :=
    fun W c => Set.ext fun z => ⟨fun h => (mvPolynomialIffEven m ((cl W).1 c) h.1).1 h.2, fun h => ⟨computableGtSub c h, (mvPolynomialIffEven m ((cl W).1 c) (computableGtSub c h)).2 h⟩⟩
  have hy : OptimalSubvarieties.K.CsSupLeCsSupUnionEqRightTheory.OrderReductionHypotheses (B.X r) (isHomogeneousIdentity θ) (B₂.X (r + r)) (isHomogeneousIdentity Θ) (up (B₂.X (r + r)) Θ (jjImpl e p)) :=
    ⟨fun W W₁ => by ext T; simp only [OptimalSubvarieties.JacobiForms.up, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or, and_or_left],
      by simp [OptimalSubvarieties.JacobiForms.up], ⟨fun W c => ⟨closedInProof_3 ratFunc_6 ((cl W).1 c), fun T ⟨x, p, hp, e⟩ => ⟨x, p, computableGtSub c hp, e⟩⟩,
        fun W c W₁ c₁ e => by rw [← isUnitDet W c, e, isUnitDet W₁ c₁], fun W' c => ⟨_, (cl _).2 (transitionMapImpl m c.1), closedMem m c.1 c.2⟩⟩,
      no.union, no.empty, ⟨∅, by simp, by simp⟩⟩
  have natStarIdentityGt : ∀ l z, IntegralIdentityLogCondition l (jjImpl e p z) → detNeAlgebraMap (g + g) (primrecGtUnpair 𝔲) ≤ l.1 → Subvariety (B.X r) (isHomogeneousIdentity θ) (fixedFieldMemIcc M {w | IntegralIdentityLogCondition l (jjImpl e p w)}) ∧
      dim (B.X r) (isHomogeneousIdentity θ) (fixedFieldMemIcc M {w | IntegralIdentityLogCondition l (jjImpl e p w)}) + finrank ℚ 𝔲 =
        finrank ℂ ↥(SubmoduleFinAttributeCandData.aevalNeElim (submoduleSubmodule l (jjImpl e p z)) (jjImpl e p z) ⊓ SubmoduleFinAttributeCandData.aevalNeElim (jjImpl e p '' B.X r) (jjImpl e p z)) := fun l z h u => by
    have t := (pMembership_16 valuationLtOne_3 h).2
    obtain ⟨k, o, u', q⟩ := ringHomBound a y valuationLtOne_3 subIsSymm h u
    obtain ⟨k₁, o₁, q₁, d⟩ := mapDomainEqDegree k z o
    obtain ⟨k₂, o₂, q₂, -⟩ := mapDomainEqDegree (𝔭, ⊤) z ⟨(p2 _ t.1).1.inlEqMvPolynomial a.l, (filterMembership B t.1).2 t.2, fun _ _ _ _ => trivial, fun _ _ => L.yMemSubmodule⟩
    rw [show submoduleSubmodule (𝔭, ⊤) z = B.X r from Set.ext fun w => ⟨fun s => ⟨s.1.1, (filterMembership B s.1.1).1 s.2.1⟩,
      fun s => ⟨(p2 _ t.1).2.1.ge s.1, (filterMembership B s.1).2 s.2, L.yMemSubmodule⟩⟩] at q₂
    have q₃ : submoduleSubmodule l (jjImpl e p z) ∩ submoduleSubmodule k₂ (jjImpl e p z) = submoduleSubmodule k₁ (jjImpl e p z) := by
      rw [show submoduleSubmodule k₂ (jjImpl e p z) = _ from q₂, show submoduleSubmodule k₁ (jjImpl e p z) = _ from q₁, q]
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨s, w, -, rfl⟩
        exact ⟨w, ((ad _ _ h).2 _).1 s, rfl⟩
      · rintro _ ⟨w, s, rfl⟩
        exact ⟨((ad _ _ h).2 _).2 s, w, (pMembership_16 valuationLtOne_3 s).2, rfl⟩
    rw [← q, ← show submoduleSubmodule k₂ (jjImpl e p z) = jjImpl e p '' B.X r from q₂, ← (l2Impl _ _ B₂ l _ (ad _ _ h).1).2.2.1 k₂ o₂,
      ((finrankEqProd _ _ (ad _ _ h).1).2.2.2 k₂ o₂).2.1, q₃, (l2Impl _ _ B₂ k₁ (jjImpl e p z) o₁).2.1, show minpolyIdentity k₁ (jjImpl e p z) = _ from d]
    exact al k z o u'
  have mvPolynomialInProof_9 : ∀ S, DifferentiableExpSubmoduleDimData M 𝔲 p S → Subvariety (B.X r) (isHomogeneousIdentity θ) S := fun S h => by
    obtain ⟨l, z, k, u, rfl⟩ := existsSubalgebraIsAlgebraic.1 h
    exact (natStarIdentityGt l z k u).1
  have am : ∀ z ∈ B.X r, IntegralIdentityLogCondition (lieInProof_2 (primrecGtUnpair 𝔲) (jjImpl e p z)) (jjImpl e p z) := fun z t => ((l1 _ _ B₂).1 _ (isSymmInProof_12 subIsSymm) _ (m z t)).1
  let F := fun z => fixedFieldMemIcc M {w | IntegralIdentityLogCondition (lieInProof_2 (primrecGtUnpair 𝔲) (jjImpl e p z)) (jjImpl e p w)}
  have aevalMemSubmodule_2 : ∀ z ∈ B.X r, DifferentiableExpSubmoduleDimData M 𝔲 p (F z) := fun z t => existsSubalgebraIsAlgebraic.2 ⟨_, z, am z t, le_sup_right, rfl⟩
  have leCiSupBddAboveRangeLe : ∀ S, DifferentiableExpSubmoduleDimData M 𝔲 p S → ∀ z ∈ S, F z ⊆ S := fun S h => by
    obtain ⟨l, -, -, u, rfl⟩ := existsSubalgebraIsAlgebraic.1 h
    rintro _ ⟨γ, i, δ, j, w, s, rfl⟩
    refine (lieSubset fun t k => ?_).trans (equivMulRight a fun _ s => (pMembership_16 valuationLtOne_3 s).2)
    have toSubmoduleInProof_3 := (pMembership_16 valuationLtOne_3 s).2
    have i' := OptimalSubvarieties.baseVarInProof_2 a.l i
    have mt := (baseVarFilterMembershipMem a x traceMemSpan maxLeMaxRightMap starIdentity_2 (pMembership_16 valuationLtOne_3 k).2 (inv_mem i) (inv_mem j)).1
    have bkImpl : valuationStrictBound γ δ (valuationStrictBound γ⁻¹ δ⁻¹ t) = t := by simpa using subringEqNorm a (OptimalSubvarieties.baseVarInProof_3 a.l i') δ⁻¹ (pMembership_16 valuationLtOne_3 k).2
    obtain ⟨γ', c, δ', d, f⟩ := baseVarIdentity_2 a valuationLtOne_3 x.lv hp i' (subMembershipLePow x.lv _ maxLeMaxRightMap j)
    have k' := ((ad _ _ (am _ (baseVarFilterMembershipMem a x traceMemSpan maxLeMaxRightMap starIdentity_2 toSubmoduleInProof_3 i j).1)).2 _).2 k
    rw [f w toSubmoduleInProof_3, ← (submoduleSubmoduleIdentity_2 traceMemSpan l1 (isSymmInProof_12 subIsSymm) c d (m w toSubmoduleInProof_3)).2.1, ← bkImpl, f _ mt] at k'
    obtain ⟨Z, z, q⟩ := k'
    have z := ((ad _ _ s).2 _).1 (submoduleSubmoduleInclusion_4 (lieLeL a s u) _ z)
    refine ⟨γ, i, δ, j, _, ?_, bkImpl.symm⟩
    rwa [Set.mem_setOf_eq, ← subringEqNorm a c δ' (m _ mt), ← q, subringEqNorm a c δ' ⟨z.1.1, (filterMembership B₂ z.1.1).1 z.2.1⟩]
  have ex : ∀ W, Subvariety (B.X r) (isHomogeneousIdentity θ) W → ∃ z ∈ W, W ⊆ F z := fun W h => by
    have := @countableInProof_11 _ (r + r) B₂
    obtain ⟨_, ⟨z, u, rfl⟩, v⟩ := finsuppStrictBound W (F '' W) h ((Set.countable_range fun l => fixedFieldMemIcc M {w | IntegralIdentityLogCondition l (jjImpl e p w)}).mono
      (by rintro _ ⟨z, -, rfl⟩; exact ⟨_, rfl⟩)) (by rintro _ ⟨z, u, rfl⟩; exact (mvPolynomialInProof_9 _ (aevalMemSubmodule_2 z (computableGtSub h.1 u))).1)
      fun z u => ⟨_, ⟨z, u, rfl⟩, xMembership (am z (computableGtSub h.1 u))⟩
    exact ⟨z, u, v⟩
  have le : ∀ W, Subvariety (B.X r) (isHomogeneousIdentity θ) W → ∀ z ∈ W, W ⊆ F z → IsLeast {S | DifferentiableExpSubmoduleDimData M 𝔲 p S ∧ W ⊆ S} (F z) :=
    fun W h z u v => ⟨⟨aevalMemSubmodule_2 z (computableGtSub h.1 u), v⟩, fun S s => leCiSupBddAboveRangeLe S s.1 z (s.2 u)⟩
  have differentiableOnGtEval : ∀ W, Subvariety (B.X r) (isHomogeneousIdentity θ) W → ∀ z ∈ W, W ⊆ F z →
      defect (B₂.X (r + r)) (isHomogeneousIdentity Θ) (subMembershipSubalgebra M (primrecGtUnpair 𝔲)) (up (B₂.X (r + r)) Θ (jjImpl e p) W) + finrank ℚ (primrecGtUnpair 𝔲) + dim (B.X r) (isHomogeneousIdentity θ) (F z) =
        defect (B.X r) (isHomogeneousIdentity θ) (DifferentiableExpSubmoduleDimData M 𝔲 p) W + minpolyIdentity (lieInProof_2 (primrecGtUnpair 𝔲) (jjImpl e p z)) (jjImpl e p z) := fun W h z u v => by
    have t := computableGtSub h.1 u
    obtain ⟨s1, s2⟩ := mvPolynomialEqAeval_2.least _ (m z t)
    have c := (mvPolynomialEqAeval_2.sub _ s1.1).1.1
    have c' := (cl _).2 (transitionMapImpl m c)
    have s3Impl : ∀ w ∈ F z, jjImpl e p w ∈ aevalIdentity_2 M (primrecGtUnpair 𝔲) (jjImpl e p z) := by
      rintro _ ⟨γ, b, δ, d, w, f, rfl⟩
      obtain ⟨n1, n2Impl⟩ := baseVarFilterMembershipMem a x traceMemSpan maxLeMaxRightMap starIdentity_2 (pMembership_16 valuationLtOne_3 f).2 b d
      exact (qMemW c' ⟨(pMembership_16 valuationLtOne_3 f).2, xMembership (((ad _ _ (am z t)).2 _).2 f)⟩ n1 n2Impl).2
    rw [dimIdentity_4 a.G.f.submoduleMatrix_13 no (le W h z u v), dimIdentity_4 a.G.f.submoduleMatrix_13 hCoeffXIdentity (subMembershipSubalgebra := subMembershipSubalgebra M (primrecGtUnpair 𝔲)) (Z := aevalIdentity_2 M (primrecGtUnpair 𝔲) (jjImpl e p z))
      (W := up (B₂.X (r + r)) Θ (jjImpl e p) W)
      ⟨⟨s1.1, fun Z ⟨i, w, j, k⟩ => qMemW c (s3Impl w (v j)) i k⟩, fun S s => s2 ⟨s.1, s.2 ⟨m z t, z, u, oneNeZeroOneSmul_3 _⟩⟩⟩,
      ← (al₂ _ _ (ad _ _ (am z t)).1 le_sup_right).2]
    have := OptimalSubvarieties.K.CsSupLeCsSupUnionEqRightTheory.trdegEqAlgebraicIndependent hy h.1
    unfold SubmoduleFinAttributeCandData.aevalIdentity_2
    omega
  refine ⟨⟨mvPolynomialInProof_9, fun W h => let ⟨z, u, v⟩ := ex W h; ⟨_, le W h z u v⟩⟩, fun V hV => Set.Finite.of_finite_image
    ((zp _ ((OptimalSubvarieties.K.CsSupLeCsSupUnionEqRightTheory.closedConditionIff hy hV.1).1 hV)).subset ?_) (hy.B.injOn.mono fun W o => o.1.1)⟩
  rintro _ ⟨W, o, rfl⟩
  refine ⟨(OptimalSubvarieties.K.CsSupLeCsSupUnionEqRightTheory.closedConditionIff hy o.1.1).1 o.1, OptimalSubvarieties.K.CsSupLeCsSupUnionEqRightTheory.mono hy o.2.1, fun W' c1 c2 c3Impl => ?_⟩
  obtain ⟨W₁, c, rfl⟩ := OptimalSubvarieties.K.CsSupLeCsSupUnionEqRightTheory.surjectiveMvPolynomial hy c1.1 (c3Impl.trans (OptimalSubvarieties.K.CsSupLeCsSupUnionEqRightTheory.evalDistinct hy hV.1).2)
  have s := (OptimalSubvarieties.K.CsSupLeCsSupUnionEqRightTheory.closedConditionIff hy c).2 c1
  have ssImpl := (OptimalSubvarieties.K.CsSupLeCsSupUnionEqRightTheory.iffMonoRefl hy o.1.1 c).2 c2
  have lt := o.2.2 W₁ s ssImpl (OptimalSubvarieties.K.CsSupLeCsSupUnionEqRightTheory.reflImpl hy c hV.1 c3Impl)
  obtain ⟨z, u, v⟩ := ex W o.1
  obtain ⟨z₁, u₁, v₁⟩ := ex W₁ s
  obtain ⟨γ, b, δ, d, w, f, rfl⟩ := v₁ (ssImpl.1 u)
  have toSubmoduleInProof_3 := (pMembership_16 valuationLtOne_3 f).2
  have d1 := differentiableOnGtEval W o.1 w (qMemW o.1.1 u toSubmoduleInProof_3 (OptimalSubvarieties.C.invNeZeroSmulSmul (baseVarFilterMembershipMem a x traceMemSpan maxLeMaxRightMap starIdentity_2 toSubmoduleInProof_3 b d).2))
    (v.trans (leCiSupBddAboveRangeLe _ (aevalMemSubmodule_2 w toSubmoduleInProof_3) _ ⟨γ, b, δ, d, w, am w toSubmoduleInProof_3, rfl⟩))
  have d2 := differentiableOnGtEval W₁ s z₁ u₁ v₁
  have d3 : dim _ _ (F w) + _ = _ := (natStarIdentityGt _ w (am w toSubmoduleInProof_3) le_sup_right).2
  have mulLePow : dim _ _ (F z₁) + _ = _ := (natStarIdentityGt _ w f le_sup_right).2
  have valuationIdentity_8 := sMODIffPow_2 (submoduleSpanMonoLe_6 (submoduleSubmoduleInclusion_4 (lieLeL a f le_sup_right) (jjImpl e p w)) (jjImpl e p w)) (SubmoduleFinAttributeCandData.aevalNeElim (jjImpl e p '' B.X r) (jjImpl e p w))
  rw [(l2Impl _ _ B₂ _ _ (ad _ _ (am w toSubmoduleInProof_3)).1).2.1, (l2Impl _ _ B₂ _ _ (ad _ _ f).1).2.1,
    ← ((finrankEqProd _ _ (ad _ _ f).1).2.2.1 _ (((ad _ _ f).2 _).2 (am z₁ (computableGtSub c u₁)))).2.2.1] at valuationIdentity_8
  omega
omit traceMemSpan maxLeMaxRightMap

theorem eqvCondition (y : SubgroupZModSpanIdentityDerivation) (l2Impl : MinpolyIdentityIsOpenCondition) : EqvCondition_3 := by
  intro traceMemSpan l1 _ mapDomainEqDegree _ finsuppAntidiagIffDegree _ al finsuppStrictBound S sp zp g
  refine OptimalSubvarieties.PrimesPminLogPminData.mono (OptimalSubvarieties.PrimesPminLogPminData.depGt (OptimalSubvarieties.PrimesPminLogPminData.depGt (OptimalSubvarieties.PrimesPminLogPminData.depGt (a.b.extInProof_13 g) (OptimalSubvarieties.PrimesPminLogPminData.depGt (a.b.extInProof_13 (g + g)) (a.b.conjInProof_8 (g + g))))
    (OptimalSubvarieties.PrimesPminLogPminData.depGt (finsuppAntidiagIffDegree g) (OptimalSubvarieties.PrimesPminLogPminData.depGt (al g) (finsuppStrictBound g)))) (OptimalSubvarieties.PrimesPminLogPminData.depGt (finsuppAntidiagIffDegree (g + g)) (OptimalSubvarieties.PrimesPminLogPminData.depGt (al (g + g)) (OptimalSubvarieties.PrimesPminLogPminData.depGt (sp (g + g)) (zp (g + g)))))) ?_
  rintro M m0 ⟨⟨⟨⟨c, 𝒮, hg⟩, ⟨c₂, fderivGtValuationBound, hg₂⟩, mu⟩, finsuppAntidiagIffDegree, al, finsuppStrictBound⟩, modelInProof_51, al₂, sp, zp⟩ r 𝔲 𝒟 maxLeMaxRightMap B p hp
  obtain ⟨B₂, e, valuationLtOne_3⟩ : ∃ (B₂ : SubmoduleFinAttributeCandData (g + g)) (e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n), SubgroupZModCondition_2 e :=
    let ⟨D, e, valuationLtOne_3⟩ := y.pd B.D B.D
    let ⟨S, ρ, π, s⟩ := y.spanIdentity_13 (g + g)
    let ⟨E, f, q⟩ := y.pd S D
    ⟨⟨D, S, E, ρ, π, f, s, q⟩, e, valuationLtOne_3⟩
  obtain ⟨andInProof⟩ := mu (r + r) _ (isSymmInProof_12 𝒟.symm)
  have b := ((S.C B.D).base M m0 maxLeMaxRightMap).1
  have b₂ := ((S.C B₂.D).base M m0 maxLeMaxRightMap).1
  obtain ⟨⟨𝒯, finsuppAntidiagIffDegree⟩, starIdentity_2⟩ := finsuppAntidiagIffDegree r 𝔲 𝒟 maxLeMaxRightMap B _ _ _ b
  obtain ⟨⟨hBaseInProof_4, modelInProof_51⟩, hAddMembership_2⟩ := modelInProof_51 _ _ andInProof maxLeMaxRightMap B₂ _ _ _ b₂
  obtain ⟨ζ, -, sp⟩ := sp _ _ andInProof maxLeMaxRightMap B₂
  exact coeffX_22 a x traceMemSpan maxLeMaxRightMap y l1 l2Impl mapDomainEqDegree valuationLtOne_3 𝒟.symm finsuppAntidiagIffDegree starIdentity_2 modelInProof_51 hAddMembership_2 (al r 𝔲 𝒟 maxLeMaxRightMap B _ _ _ b) (al₂ _ _ andInProof maxLeMaxRightMap B₂ _ _ _ b₂)
    (finsuppStrictBound r 𝔲 𝒟 maxLeMaxRightMap B _ _ _ b).2 sp (zp _ _ andInProof maxLeMaxRightMap B₂)
    (addPos a x valuationLtOne_3 maxLeMaxRightMap (a.b.extInProof_2 g r M c 𝒮 hg) (a.b.extInProof_2 _ _ M c₂ fderivGtValuationBound hg₂) 𝒟 andInProof b b₂) hp
end MixedShimura.T
