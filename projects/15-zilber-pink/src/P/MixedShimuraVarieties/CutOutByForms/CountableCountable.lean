import P.MixedShimuraVarieties.CutOutByForms.MatrixSubmoduleCompletionCondition
import P.MixedShimuraVarieties.DatumProducts.InfinitePlace7
import P.MixedShimuraVarieties.DatumProducts.InfinitePlace3

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.R2Impl
open PureShimura MixedShimura MixedShimura.SubmoduleFinAttributeCandData MixedShimura.NumberFieldLogHeightCondition_2 Matrix
open SiegelModularVarieties.F (isHomogeneousIdentity)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : SubmoduleFinAttributeCandData g} {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ}

theorem subIsSymm : OptimalSubvarieties.ThetaGaloisOrbits.IsSymmSubCondition (⊥ : OptimalSubvarieties.Sub r) := fun S h => by rw [(Submodule.mem_bot ℚ).1 h]; exact isSymm_zero
variable (a : SubmoduleFrameSubalgebraEmbGraphData) (y : LieCanonicalHeightsAddBoundGraphData) (t : BaseVarSubMembershipCondition) (l1 : LieMinpolyIdentityCondition) (h : matrixInProof_25 B r M θ)
include a y t l1 h
theorem submoduleInProof_305 : SiegelModularVarieties.F.ClosedConditionIsLeastCondition (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) (submoduleInProof_61 M ⊥) := by
  obtain ⟨𝒯, finsuppAntidiagIffDegree⟩ := h.mod
  have maxLeMaxRightMap := h.subMembership.2.1
  have mvPolynomialInProof_9 : ∀ S, submoduleInProof_61 M ⊥ S → SiegelModularVarieties.F.Subvariety (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) S := by
    rintro _ ⟨l, x, n, -, rfl⟩
    exact (h.alg l x n).1
  clear h
  refine ⟨mvPolynomialInProof_9, fun W w => ?_⟩
  have wxImpl : W ⊆ B.X r := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  obtain ⟨x₁, h₁⟩ := w.2.1
  obtain ⟨𝔭, p1, p2⟩ := (a.l.extInProof_3 g r).2.1
  obtain ⟨_, ⟨⟨l, x, n, u, rfl⟩, toSubringMembership⟩, auxTerm⟩ := (a.G.f.coeffX_2 _ _ _ _ _ finsuppAntidiagIffDegree).1.wf {S | submoduleInProof_61 M ⊥ S ∧ W ⊆ S}
    ⟨_, ⟨(𝔭, ⊤), x₁, ⟨(p2 _ (wxImpl h₁).1).1.inlEqMvPolynomial a.l, MixedShimura.L.filterMembership (wxImpl h₁), fun _ _ _ _ => trivial, fun _ _ => PureShimura.L.yMemSubmodule⟩,
      fun A h => (p1 A).2 (((l1 g r B).1 ⊥ subIsSymm x₁ (wxImpl h₁)).2.1.1.2.1 A h), rfl⟩,
      fun v h => xMembership ⟨(p2 _ (wxImpl h₁).1).2.1.ge (wxImpl h).1, MixedShimura.L.filterMembership (wxImpl h), PureShimura.L.yMemSubmodule⟩⟩ fun S h => (mvPolynomialInProof_9 S h.1).1
  refine ⟨_, ⟨⟨l, x, n, u, rfl⟩, toSubringMembership⟩, ?_⟩
  rintro _ ⟨⟨k, z, n', u', rfl⟩, countableInProof_35⟩
  have : Countable (FlipCondition B.D.n ℤ) := inferInstanceAs (Countable (Fin B.D.n → Fin B.D.n → ℤ))
  have : Countable (memPts B.D.n) := Units.val_injective.countable
  have : Countable (SiegelModularVarieties.matrixSymplecticGroup (g + r) ℤ) := inferInstanceAs (Countable (SiegelModularVarieties.idealMvPowerSeries_2 (g + r) → SiegelModularVarieties.idealMvPowerSeries_2 (g + r) → ℤ))
  have : Countable (SiegelModularVarieties.submoduleAddSubmonoid (g + r)) := Subtype.countable
  have injectiveNeSubmatrix := (((l1 g r B).2 l x).2 n).2.1
  have logLeSubmodule := (((l1 g r B).2 k z).2 n').2.1
  have key : ∀ p : OptimalSubvarieties.subgroupInProof_5 g r M × B.D.subMembership M, (submoduleSubmodule l x ∩ valuationStrictBound p.1.1 p.2.1 '' submoduleSubmodule k z).Nonempty →
      submoduleInProof_61 M ⊥ (SubmoduleFinAttributeCandData.fixedFieldMemIcc M (submoduleSubmodule l x ∩ valuationStrictBound p.1.1 p.2.1 '' submoduleSubmodule k z)) := fun p ⟨v, h, h'⟩ => by
    obtain ⟨k', m, e, mvPolynomialEqDet⟩ := existsSubmoduleSubmodule_2 a y t maxLeMaxRightMap p.1.2 p.2.2 n'
    obtain ⟨a1, a2, -⟩ := (((l1 g r B).2 l x).2 n).2.2.1 v h
    obtain ⟨b1Impl, b2Impl, -⟩ := (((l1 g r B).2 k' _).2 m).2.2.1 v (e.le h')
    obtain ⟨c1, c2⟩ := MixedShimura.L.submoduleSubmoduleIdentity_4 a a1 b1Impl
    exact ⟨_, v, c1, le_inf u (mvPolynomialEqDet _ u'), by rw [c2, a2, b2Impl, e]⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, c⟩ := PureShimura.TorCondition.wSubsetZ a.G.f.binaryPolynomial finsuppAntidiagIffDegree w ((Set.to_countable
    {p : OptimalSubvarieties.subgroupInProof_5 g r M × B.D.subMembership M | (submoduleSubmodule l x ∩ valuationStrictBound p.1.1 p.2.1 '' submoduleSubmodule k z).Nonempty}).image
      fun p => SubmoduleFinAttributeCandData.fixedFieldMemIcc M (submoduleSubmodule l x ∩ valuationStrictBound p.1.1 p.2.1 '' submoduleSubmodule k z)) (by rintro _ ⟨p, hp, rfl⟩; exact (mvPolynomialInProof_9 _ (key p hp)).1) fun v hvImpl => by
    obtain ⟨p, hp, o, o'⟩ := xMembership_5 a injectiveNeSubmatrix (toSubringMembership hvImpl)
    obtain ⟨γ, h1, δ, h2, q, hq, e⟩ := equivMulRight a logLeSubmodule (lieSubset (Set.singleton_subset_iff.2 (countableInProof_35 hvImpl)) o)
    have m : p ∈ submoduleSubmodule l x ∩ valuationStrictBound γ δ '' submoduleSubmodule k z := ⟨hp, q, hq, e.symm⟩
    exact ⟨_, ⟨(⟨γ, h1⟩, ⟨δ, h2⟩), ⟨p, m⟩, rfl⟩, lieSubset (Set.singleton_subset_iff.2 m) o'⟩
  refine Set.Subset.trans (auxTerm ⟨key p hp, c⟩ (lieSubset Set.inter_subset_left)) ((lieSubset ?_).trans (equivMulRight a logLeSubmodule))
  rintro _ ⟨-, q, hq, rfl⟩
  exact ⟨_, p.1.2, _, p.2.2, q, hq, rfl⟩
omit y in
theorem top : SiegelModularVarieties.F.Subvariety (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) (B.X r) := by
  obtain ⟨𝔭, -, q⟩ := (a.l.extInProof_3 g r).2.1
  obtain ⟨τ, hτ⟩ := (a.G.f.coefficientNormInProof_4 g).2.2.2
  have m : (_, B.D.y₀) ∈ B.X r := ⟨((a.l.extInProof_8 g r).2.1 τ hτ 0 0 isSymm_zero).1, mem_connectedComponentIn B.D.mem⟩
  have A : ∀ p ∈ B.X r, IntegralIdentityLogCondition (𝔭, ⊤) p := fun p u => ⟨(q p.1 u.1).1, MixedShimura.L.filterMembership u, fun _ _ _ _ => trivial, PureShimura.L.yMemSubmodule⟩
  obtain ⟨n, e⟩ := ((l1 g r B).2 _ _).1 (A _ m)
  have s := (h.alg _ _ n).1
  obtain ⟨T, -, c⟩ := s.1
  rwa [Set.Subset.antisymm (fun _ u => (c.le u).1) fun p u => xMembership (M := M) ((e p).2 (A p u))] at s
omit y in
theorem modMvPolynomial : SiegelModularVarieties.F.ClosedConditionIsLeastCondition (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) (subMembershipSubalgebra M ⊥) := by
  obtain ⟨𝒯, finsuppAntidiagIffDegree⟩ := h.mod
  obtain ⟨L1, L2⟩ := l1 g r B
  have mvPolynomialInProof_9 : ∀ S, subMembershipSubalgebra M ⊥ S → SiegelModularVarieties.F.Subvariety (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) S := by
    rintro _ ⟨l, x, n, -, rfl⟩
    exact (h.alg l x ((L2 _ _).1 n).1).1
  refine ⟨mvPolynomialInProof_9, fun W w => ?_⟩
  have wxImpl : W ⊆ B.X r := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  have hEqInProof_40 : ∀ p ∈ W, subMembershipSubalgebra M ⊥ (aevalIdentity_2 M ⊥ p) := fun p m => ⟨_, p, (L1 ⊥ subIsSymm p (wxImpl m)).1, le_sup_right, rfl⟩
  have cs : ∀ (E : Type) [AddCommGroup E] [Module ℚ E] [Module.Finite ℚ E] [Countable E], Countable (Submodule ℚ E) := fun E _ _ _ _ =>
    Function.Surjective.countable (f := fun s : Finset E => Submodule.span ℚ (s : Set E)) IsNoetherian.noetherian
  have : Countable (SiegelModularVarieties.matrixSymplecticGroup (g + r) ℚ) := inferInstanceAs (Countable (SiegelModularVarieties.idealMvPowerSeries_2 (g + r) → SiegelModularVarieties.idealMvPowerSeries_2 (g + r) → ℚ))
  have := cs (SiegelModularVarieties.matrixSymplecticGroup (g + r) ℚ)
  have : Countable (SiegelModularVarieties.Lie (g + r)) := LieSubalgebra.toSubmodule_injective.countable
  have := cs (MatrixMvPolynomialCondition B.E.n ℚ)
  have : Countable (B.L r) := inferInstanceAs (Countable (SiegelModularVarieties.Lie (g + r) × Submodule ℚ (MatrixMvPolynomialCondition B.E.n ℚ)))
  obtain ⟨_, ⟨p, m, rfl⟩, c⟩ := PureShimura.TorCondition.wSubsetZ a.G.f.binaryPolynomial finsuppAntidiagIffDegree w (𝒞 := aevalIdentity_2 M ⊥ '' W) ((Set.countable_range
    fun l : B.L r => SubmoduleFinAttributeCandData.fixedFieldMemIcc M {z | IntegralIdentityLogCondition l z}).mono (Set.forall_mem_image.2 fun p m =>
      Set.mem_range.2 ⟨lieInProof_2 ⊥ p, congrArg (SubmoduleFinAttributeCandData.fixedFieldMemIcc M) (Set.ext ((L2 _ _).1 (L1 ⊥ subIsSymm p (wxImpl m)).1).2).symm⟩)) (Set.forall_mem_image.2 fun p m => (mvPolynomialInProof_9 _ (hEqInProof_40 p m)).1)
    fun p m => ⟨_, ⟨p, m, rfl⟩, xMembership ((L2 _ _).2 ((L2 _ _).1 (L1 ⊥ subIsSymm p (wxImpl m)).1).1).1⟩
  refine ⟨_, ⟨hEqInProof_40 p m, c⟩, ?_⟩
  rintro _ ⟨⟨l, q, k, u, rfl⟩, s⟩
  obtain ⟨l', i, j⟩ := MatrixSpanBoundCondition.existsSubmoduleSubmodule a t l1 h.subMembership.2.1 k (s m)
  exact MatrixSpanBoundCondition.equivMulRight a ((L2 _ _).2 ((L2 _ _).1 k).1).2.1 ((MatrixSpanBoundCondition.submoduleSubmoduleInclusion (lieLeL a i.1 (j ⊥ u)) p).trans i.2)
end MixedShimuraBounds.R2Impl
