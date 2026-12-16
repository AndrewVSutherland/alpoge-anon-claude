import P.MixedShimuraVarieties.DatumProducts.MatrixSubmoduleCompletionCondition
import P.MixedShimuraVarieties.CutOutByForms.SmoothHypersurfaces
import P.MixedShimuraVarieties.DatumProducts.ProveClosedDistanceConstraints
import P.MixedShimuraVarieties.CutOutByForms.DimSubfield
import P.MixedShimuraVarieties.LieAlgebraLifts.Nonnegative
import P.MixedShimuraVarieties.CutOutByForms.SubmoduleSubmoduleIdentity
import P.MixedShimuraVarieties.CutOutByForms.ToRowsToR
import P.MixedShimuraVarieties.MixedSiegelBounds.MulMembershipSumEqZero

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.B
open PureShimura hiding fixedFieldMemIcc
open MixedShimura MixedShimura.SubmoduleFinAttributeCandData Function
open SiegelModularVarieties.F (isHomogeneousIdentity)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r j M M' : ℕ} {B : SubmoduleFinAttributeCandData g} {κ κ' : Type} [Fintype κ] [Fintype κ'] {θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ} {l : B.L r} {x z w : B.P r}

theorem countableSubmodule_2 (V : Type) [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] [Countable V] : Countable (Submodule ℚ V) :=
  Surjective.countable (show Surjective fun s : Finset V => Submodule.span ℚ (s : Set V) from fun U => IsNoetherian.noetherian U)
theorem countableInProof_11 : Countable (B.L r) :=
  have : Countable (SiegelModularVarieties.matrixSymplecticGroup (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have := countableSubmodule_2 (SiegelModularVarieties.matrixSymplecticGroup (g + r) ℚ)
  have : Countable (SiegelModularVarieties.Lie (g + r)) := LieSubalgebra.toSubmodule_injective.countable
  have := countableSubmodule_2 (MatrixMvPolynomialCondition B.E.n ℚ)
  inferInstance
theorem countableInProof_12 (x : B.P r) : (fixedFieldMemIcc M {x}).Countable := by
  have : Countable (FlipCondition B.D.n ℤ) := inferInstanceAs (Countable (Fin B.D.n → Fin B.D.n → ℤ))
  have : Countable (memPts B.D.n) := Units.val_injective.countable
  have : Countable (SiegelModularVarieties.matrixSymplecticGroup (g + r) ℤ) := inferInstanceAs (Countable (SiegelModularVarieties.idealMvPowerSeries_2 (g + r) → SiegelModularVarieties.idealMvPowerSeries_2 (g + r) → ℤ))
  have : Countable (SiegelModularVarieties.submoduleAddSubmonoid (g + r)) := Subtype.countable
  refine (Set.countable_range fun c : SiegelModularVarieties.submoduleAddSubmonoid (g + r) × memPts B.D.n => valuationStrictBound c.1 c.2 x).mono ?_
  rintro _ ⟨γ, -, δ, -, _, rfl, rfl⟩
  exact ⟨(γ, δ), rfl⟩
theorem subIsSymm : OptimalSubvarieties.ThetaGaloisOrbits.IsSymmSubCondition (⊥ : OptimalSubvarieties.Sub r) := fun _ u => (Submodule.mem_bot ℚ).1 u ▸ Matrix.isSymm_zero
theorem mvPolynomialLeValuationSubring (𝔩 : SiegelModularVarieties.Lie (g + r)) : OptimalSubvarieties.detNeAlgebraMap g ⊥ ≤ 𝔩 :=
  LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, h, rfl⟩; simp [(Submodule.mem_bot ℚ).1 h])
open AdelicGaloisAction.RangeIsAlgClosedCondition PureShimuraBounds.U in
theorem arithmeticActionIdentity_134 (lv : F.CanonicalHeightsImpl) (D : Dt) : ∀ j (E : Dt) (e : Fin j × Fin D.n ≃ Fin E.n), MapBindKerTheory.submoduleInProof_12 e → ∀ δ : Fin j → memPts D.n,
    (∀ i, δ i ∈ D.subMembership 3) → ∃ η ∈ E.subMembership 3, ∀ p, arithmeticAction η (MapBindKerTheory.fromBlocksIdentity e p) = MapBindKerTheory.fromBlocksIdentity e fun i => arithmeticAction (δ i) (p i)
  | 0, _, e, _, _, _ => ⟨1, one_mem _, fun _ => funext fun k => (e.symm k).1.elim0⟩
  | j + 1, E', e', h', δ, m => by
    obtain ⟨E, e, h⟩ := MapBindKerTheory.finrankEqSubmodule D j
    obtain ⟨η, u, v⟩ := arithmeticActionIdentity_134 lv D j E e h (Fin.tail δ) fun _ => m _
    refine ⟨_, (subMembershipIff_2 (h.prodIdentity_2.2 h') lv dvd_rfl _).2 ⟨_, m 0, η, u, rfl⟩, fun p => ?_⟩
    rw [MapBindKerTheory.elimBoundIdentity_15 e, MapBindKerTheory.elimBoundIdentity_15 e, arithmeticActionEqElimBound, v]; rfl

variable (a : SubmoduleFrameSubalgebraEmbGraphData) (y : LieCanonicalHeightsAddBoundGraphData) (t : BaseVarSubMembershipCondition) (l1 : LieMinpolyIdentityCondition)
include a
theorem arithmeticActionEqMatrix_4 : ∀ j (γ : Fin j → SiegelModularVarieties.submoduleAddSubmonoid (g + r)), (∀ i, OptimalSubvarieties.baseVarInProof (γ i)) → ∃ η : SiegelModularVarieties.submoduleAddSubmonoid (g * j + r * j), OptimalSubvarieties.baseVarInProof η ∧
    ∀ p, (∀ i, p i ∈ OptimalSubvarieties.detEqUniv g r) → SiegelModularVarieties.arithmeticActionImpl η.1 (OptimalSubvarieties.matrixInProof_45.fromBlocksIdentity j p) = OptimalSubvarieties.matrixInProof_45.fromBlocksIdentity j fun i => SiegelModularVarieties.arithmeticActionImpl (γ i).1 (p i)
  | 0, _, _ => ⟨1, OptimalSubvarieties.baseVarInProof_2 (M := 1) a.l (one_mem _), fun _ _ => Matrix.ext fun i => i.elim0⟩
  | j + 1, γ, m => by
    obtain ⟨η, u, v⟩ := arithmeticActionEqMatrix_4 j (Fin.init γ) fun _ => m _
    obtain ⟨δ, s, -, q⟩ := (a.l.lieCondition (g * j) (r * j) g r).2.1 η _ u (m (Fin.last j))
    exact ⟨δ, s, fun p h => (q _ (OptimalSubvarieties.matrixInProof_45.mulMembership_4 j (Fin.init p) fun _ => h _) _ (h _)).trans
      (congrArg (OptimalSubvarieties.boundedDegreeMembership · _) (v _ fun _ => h _))⟩
theorem xMembership_29 (h : x ∈ B.X r) (u : z ∈ fixedFieldMemIcc M {x}) : x ∈ fixedFieldMemIcc M {z} := by
  obtain ⟨_, rfl, v, -⟩ := xMembership_5 a (Set.singleton_subset_iff.2 h) u
  exact v
theorem wMembership_19 {W} (h : W ⊆ B.X r) (u : z ∈ fixedFieldMemIcc M W) (v : w ∈ fixedFieldMemIcc M {z}) : w ∈ fixedFieldMemIcc M W :=
  equivMulRight a h (lieSubset (Set.singleton_subset_iff.2 u) v)
theorem submoduleSubmoduleIdentity_11 (h : x ∈ B.X r) : submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g ⊥, ⊥) x = {x} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨OptimalSubvarieties.yMemSubmoduleSubmodule _ h.1, L.filterMembership h, by simp⟩, fun z u => Prod.ext ?_ ?_⟩
  · refine OptimalSubvarieties.ModelSequenceOfBlowupsCondition.injectiveLeCard (a.l.extInProof_9 g r _ u.1.1).1 (a.l.extInProof_9 g r _ h.1).1 (sub_eq_zero.1 ((Submodule.span_le (p := ⊥)).2 ?_ u.1.2))
    rintro _ ⟨A, v, rfl⟩
    rw [(LieSubalgebra.mem_bot A).1 (mvPolynomialLeValuationSubring ⊥ v)]
    exact Matrix.map_zero _ Rat.cast_zero
  · exact (L.inrEqB _ _).symm.trans ((congrArg (· ∘ (B.e ∘ Sum.inr)) (sub_eq_zero.1 (L.xEqZero_3.le u.2.2))).trans (L.inrEqB _ _))
include l1
omit a in
theorem lieInProof_42 (h : x ∈ B.X r) : IntegralIdentityLogCondition (lieInProof_2 ⊥ x) x := ((l1 g r B).1 ⊥ subIsSymm x h).1
omit a in
theorem submoduleSubmoduleIdentity_9 (h : IntegralIdentityLogCondition l x) : SubSubmoduleCondition l x ∧ x ∈ submoduleSubmodule l x ∧ submoduleSubmodule l x ⊆ B.X r ∧ submoduleSubmodule l x = {z | IntegralIdentityLogCondition l z} :=
  have u := ((l1 g r B).2 l x).1 h
  have v := ((l1 g r B).2 l x).2 u.1
  ⟨u.1, v.1, v.2.1, Set.ext u.2⟩
theorem submoduleSubmoduleInclusion_8 (h : IntegralIdentityLogCondition l x) : submoduleSubmodule (lieInProof_2 ⊥ x) x ⊆ submoduleSubmodule l x := fun _ u =>
  have s := lieLeL a h (mvPolynomialLeValuationSubring _)
  ⟨⟨u.1.1, OptimalSubvarieties.integralBoundBound_2 s.1 u.1.2⟩, L.submoduleSubmoduleInclusion s.2 u.2⟩
variable (L : matrixInProof_25 B r M θ)
include L
theorem closedConditionEqZero (h : x ∈ B.X r) : SiegelModularVarieties.F.Subvariety (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) (fixedFieldMemIcc M {x}) ∧
    SiegelModularVarieties.F.dim (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) (fixedFieldMemIcc M {x}) = 0 := by
  obtain ⟨-, n, e, -⟩ := (l1 g r B).1 ⊥ subIsSymm x h
  have := L.alg _ _ n
  rwa [submoduleSubmoduleIdentity_11 a h, e, finrank_bot] at this
theorem subMembershipInclusion (h : x ∈ B.X r) (u : z ∈ fixedFieldMemIcc M {x}) : z ∈ B.X r := OptimalSubvarieties.JacobiForms.computableGtSub (closedConditionEqZero a l1 L h).1.1 u
theorem inrBound {W} (c : SiegelModularVarieties.F.ClosedImpl (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) W) (h : x ∈ W) (u : z ∈ fixedFieldMemIcc M {x}) : z ∈ W := by
  obtain ⟨T, s, rfl⟩ := c
  have m := subMembershipInclusion a l1 L h.1 u
  exact ⟨m, fun f v => (OptimalSubvarieties.evalIff_2 (s v) ((L.sep x h.1 z m).2 u)).2 (h.2 f v)⟩
theorem wSubsetAevalIdentity {W P} (s : SiegelModularVarieties.F.Subvariety (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) W) (h : P ⊆ B.X r) (c : W ⊆ fixedFieldMemIcc M P) :
    ∃ z ∈ P, W ⊆ aevalIdentity_2 M ⊥ z := by
  obtain ⟨𝒯, finsuppAntidiagIffDegree⟩ := L.mod
  have := countableInProof_11 (B := B) (r := r)
  obtain ⟨_, ⟨z, u, rfl⟩, v⟩ := TorCondition.wSubsetZ a.G.f.binaryPolynomial finsuppAntidiagIffDegree (𝒞 := aevalIdentity_2 M ⊥ '' P) s
    ((Set.countable_range fun l : B.L r => fixedFieldMemIcc M {z | IntegralIdentityLogCondition l z}).mono (by
      rintro _ ⟨z, u, rfl⟩
      exact ⟨_, congrArg _ (submoduleSubmoduleIdentity_9 l1 (lieInProof_42 l1 (h u))).2.2.2.symm⟩))
    (by rintro _ ⟨z, u, rfl⟩; exact (L.alg _ _ (submoduleSubmoduleIdentity_9 l1 (lieInProof_42 l1 (h u))).1).1.1) fun w m => by
      obtain ⟨z, u, -, v⟩ := xMembership_5 a h (c m)
      exact ⟨_, ⟨z, u, rfl⟩, lieSubset (Set.singleton_subset_iff.2 (submoduleSubmoduleIdentity_9 l1 (lieInProof_42 l1 (h u))).2.1) v⟩
  exact ⟨z, u, v⟩
include y t
theorem isLeastMemAevalIdentity (h : x ∈ B.X r) : IsLeast {S | subMembershipSubalgebra M ⊥ S ∧ x ∈ S} (aevalIdentity_2 M ⊥ x) := by
  refine ⟨⟨⟨_, _, lieInProof_42 l1 h, mvPolynomialLeValuationSubring _, rfl⟩, xMembership (submoduleSubmoduleIdentity_9 l1 (lieInProof_42 l1 h)).2.1⟩, ?_⟩
  rintro _ ⟨⟨l, z, o, -, rfl⟩, γ, u, δ, v, w, m, rfl⟩
  obtain ⟨-, -, s, e⟩ := submoduleSubmoduleIdentity_9 l1 o
  refine (lieSubset fun p q => ?_).trans (equivMulRight a s)
  obtain ⟨p', q', rfl⟩ := (submoduleSubmoduleIdentity_2 t l1 subIsSymm (OptimalSubvarieties.baseVarInProof_2 a.l u) (subMembershipLePow y.lv _ L.subMembership.2.1 v) (s m)).2.1.ge q
  exact ⟨γ, u, δ, v, p', e.ge ((submoduleSubmoduleIdentity_9 l1 (e.le m)).2.2.2.le (submoduleSubmoduleInclusion_8 a l1 (e.le m) q')), rfl⟩
end MixedShimuraBounds.B
