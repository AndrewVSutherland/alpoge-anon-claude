import P.MixedShimuraVarieties.CutOutByForms.RangeIdentityPderivIdentity
import P.MixedShimuraVarieties.CutOutByForms.DimSubfield
import P.MixedShimuraVarieties.DatumProducts.InfinitePlace3
import P.MixedShimuraVarieties.CutOutByForms.SubmoduleSubmoduleIdentity

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.CharZeroSubmoduleCondition
open Matrix PureShimura MixedShimura Set
open MixedShimura.SubmoduleFinAttributeCandData (IntegralIdentityLogCondition SubSubmoduleCondition submoduleSubmodule lieInProof_2 subMembershipSubalgebra intermediateFieldIdentity)
open OptimalSubvarieties.JacobiForms (computableGtSub ackMembershipMembership oneNeZeroOneSmul)
open SiegelModularVarieties.F (isHomogeneousIdentity)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {n g r M : ℕ} {D : Datum n} {μ₀ : MatrixMvPolynomialCondition n ℂ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r}
theorem botBound (𝔥 : SiegelModularVarieties.Lie (g + r)) : OptimalSubvarieties.detNeAlgebraMap g ⊥ ≤ 𝔥 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨S, h, rfl⟩
  rw [(Submodule.mem_bot ℚ).1 h]; simp)
theorem subInProof_120 : OptimalSubvarieties.ThetaGaloisOrbits.IsSymmSubCondition (⊥ : OptimalSubvarieties.Sub r) := fun S h => by rw [(Submodule.mem_bot ℚ).1 h]; exact isSymm_zero
def zeroMemLieSubalgebra (e : RankMatrixCondition D μ₀ r B 𝔲) : RankMatrixCondition D.numberFieldEqOne μ₀ r B ⊥ := ⟨e.ρ, e.α, e.σ, ⟨subInProof_120, fun A => ⟨fun h => ⟨0, zero_mem _,
  ((LieSubalgebra.mem_bot _).1 (botBound ⊥ h)).trans (map_zero _).symm⟩, fun ⟨x, u, h⟩ => by
    rw [h, show x = 0 from u, map_zero]; exact zero_mem _⟩⟩, e.colIdentity, e.inj, e.pt, e.col, e.weierstrassPIdentity⟩

variable {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ}
theorem sound (a : SubmoduleFrameSubalgebraEmbGraphData) (t : BaseVarSubMembershipCondition) (l1 : LieMinpolyIdentityCondition) (lm : matrixInProof_25 B r M θ) : SiegelModularVarieties.F.ClosedConditionIsLeastCondition (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) (subMembershipSubalgebra M ⊥) := by
  obtain ⟨𝒯, minpolyIdentity⟩ := lm.mod
  obtain ⟨L1, L2⟩ := l1 g r B
  have := @MixedShimura.mvPolynomialInProof_2.logLeFinrank
  have : Countable (SiegelModularVarieties.matrixSymplecticGroup (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have : Countable (SiegelModularVarieties.Lie (g + r)) := (Function.Surjective.countable (f := fun s : Finset (SiegelModularVarieties.matrixSymplecticGroup (g + r) ℚ) =>
    LieSubalgebra.lieSpan ℚ _ (Submodule.span ℚ (s : Set (SiegelModularVarieties.matrixSymplecticGroup (g + r) ℚ)))) fun U => (IsNoetherian.noetherian U.toSubmodule).imp
      fun s h => by simp only [h]; exact U.lieSpan_eq)
  refine SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.natDegreeEqZeroLocus (fun V v _ => PureShimura.TorCondition.wSubsetZ a.G.f.binaryPolynomial minpolyIdentity v) ((countable_range fun l : B.L r => SubmoduleFinAttributeCandData.fixedFieldMemIcc M {z | IntegralIdentityLogCondition l z}).mono ?_) ?_
    fun p u => have w := (L1 ⊥ subInProof_120 p u).1; ⟨_, ⟨⟨_, p, w, botBound _, rfl⟩, MixedShimura.xMembership ((((L2 _ _).1 w).2 _).2 w)⟩, ?_⟩
  · rintro _ ⟨l, x, h, -, rfl⟩; exact ⟨l, congrArg _ (Set.ext ((L2 l x).1 h).2).symm⟩
  · rintro _ ⟨l, x, h, -, rfl⟩; exact (lm.alg l x ((L2 _ _).1 h).1).1
  · rintro _ ⟨⟨l, q, h, -, rfl⟩, m⟩
    obtain ⟨l', k, -⟩ := MatrixSpanBoundCondition.existsSubmoduleSubmodule a t l1 lm.subMembership.2.1 h m
    exact MatrixSpanBoundCondition.equivMulRight a ((L2 _ _).2 ((L2 _ _).1 h).1).2.1 ((MatrixSpanBoundCondition.submoduleSubmoduleInclusion (lieLeL a k.1 (botBound _)) p).trans k.2)

theorem pderivIdentity_3 (a : SubmoduleFrameSubalgebraEmbGraphData) (t : BaseVarSubMembershipCondition) (l1 : LieMinpolyIdentityCondition) (autInProof : IsAlgClosedDenCondition) : SubmoduleSymCondition_2 := by
  intro n D μ₀ p g r B 𝔲 e M κ _ θ Γ lm gp
  have s0 := sound a t l1 lm
  obtain ⟨⟨-, maxLeMaxRightMap, -⟩, ⟨𝒯, minpolyIdentity⟩, sep, -⟩ := lm
  beta_reduce
  generalize intermediateFieldIdentity (OptimalSubvarieties.co M) θ = Θ at s0 minpolyIdentity sep ⊢
  obtain ⟨-, -, d3, mulLePow⟩ := autInProof n D.numberFieldEqOne μ₀ p g r B ⊥ (zeroMemLieSubalgebra e)
  have m : ∀ μ ∈ MixedShimura.hermitianDomain D μ₀, e.σ μ ∈ B.X r := fun μ u => ((e.pt μ _).1 ⟨u, rfl⟩).1
  have valuationLtOne_3 : ∀ μ ∈ MixedShimura.hermitianDomain D μ₀, ∀ μ' ∈ MixedShimura.hermitianDomain D μ₀, SiegelModularVarieties.IdealIndRenameBindData (Θ (e.σ μ)) (Θ (e.σ μ')) ↔ Eqv D.numberFieldEqOne Γ μ μ' := fun μ u μ' v =>
    (sep _ (m μ u) _ (m μ' v)).trans (gp.2.2 μ u μ' v).1
  have topIdentity_2 : ∀ W ⊆ MixedShimura.hermitianDomain D μ₀, inrBound (B.X r) Θ e.σ W = SubmoduleFinAttributeCandData.fixedFieldMemIcc M (e.σ '' W) := fun W s => Subset.antisymm
    (fun z ⟨u, x, v, q⟩ => MixedShimura.lieSubset (singleton_subset_iff.2 (mem_image_of_mem _ v)) ((sep _ (m x (s v)) _ u).1 q)) (by
      rintro _ ⟨γ, u, δ, v, _, ⟨x, w, rfl⟩, rfl⟩
      obtain ⟨η, -, -, k, -⟩ := (t g r B).1 γ (OptimalSubvarieties.baseVarInProof_2 a.l u) δ (AdelicGaloisAction.subMembershipLePow maxLeMaxRightMap v)
      have z := (k _ (m x (s w))).1
      exact ⟨z, x, w, (sep _ (m x (s w)) _ z).2 ⟨γ, u, δ, v, _, rfl, rfl⟩⟩)
  have ul : ∀ {W Z}, W ⊆ MixedShimura.hermitianDomain D μ₀ → SiegelModularVarieties.F.ClosedImpl (B.X r) (isHomogeneousIdentity Θ) Z → (∀ x ∈ W, e.σ x ∈ Z) → inrBound (B.X r) Θ e.σ W ⊆ Z :=
    fun s c h T ⟨t, x, u, q⟩ => (ackMembershipMembership c (m x (s u)) t q).2 (h x u)
  have sU : ∀ U, MixedShimura.mvPolynomialInProof_2.EmbeddingDimAddSubgroupToOverData D.numberFieldEqOne U → (MixedShimura.existsSurjectiveMapRingHom D.numberFieldEqOne μ₀ U).Nonempty → subMembershipSubalgebra M ⊥ (inrBound (B.X r) Θ e.σ (MixedShimura.existsSurjectiveMapRingHom D.numberFieldEqOne μ₀ U)) ∧
      inrBound (B.X r) Θ e.σ (OptimalSubvarieties.isGaloisLeFinrank (Eqv D.numberFieldEqOne Γ) (MixedShimura.existsSurjectiveMapRingHom D.numberFieldEqOne μ₀ U)) = inrBound (B.X r) Θ e.σ (MixedShimura.existsSurjectiveMapRingHom D.numberFieldEqOne μ₀ U) := fun U u ⟨μ, v⟩ =>
    have s : subMembershipSubalgebra M ⊥ (inrBound (B.X r) Θ e.σ (MixedShimura.existsSurjectiveMapRingHom D.numberFieldEqOne μ₀ U)) := ⟨_, _, (d3 U u.1 μ v).1, botBound _,
      (topIdentity_2 (MixedShimura.existsSurjectiveMapRingHom D.numberFieldEqOne μ₀ U) fun _ x => x.1).trans (congrArg (SubmoduleFinAttributeCandData.fixedFieldMemIcc M) (d3 U u.1 μ v).2.2.symm)⟩
    have c : OptimalSubvarieties.isGaloisLeFinrank (Eqv D.numberFieldEqOne Γ) (MixedShimura.existsSurjectiveMapRingHom D.numberFieldEqOne μ₀ U) ⊆ MixedShimura.hermitianDomain D μ₀ := fun x ⟨y, q, w⟩ => by
      obtain ⟨γ, i, rfl⟩ := eqvIffCast.1 w
      exact MixedShimura.mvPolynomialInProof_2.valuationSubringArithmeticAction.zModIff (γ := γ) (gp.1.1 γ i) q.1
    ⟨s, Subset.antisymm (ul c (s0.1 _ s).1 fun x v => v.elim fun y q => ⟨m x (c v), y, q.1, (valuationLtOne_3 _ q.1.1 _ (c v)).2 q.2⟩)
      (mulNotMemNonunits fun x v => ⟨x, v, MixedShimura.mvPolynomialInProof_2.eqvInProof_20 x⟩)⟩
  refine ⟨s0, ⟨m, fun μ u μ' v => (valuationLtOne_3 μ u μ' v).trans eqvIffCast, ?_, fun Z z s => ?_⟩,
    fun c h => ⟨fun δ V v => by rw [topIdentity_2 V (computableGtSub (countableSubfield_2 (D := D.numberFieldEqOne) v))]; exact (h δ).1 V v, fun δ => (h δ).2⟩⟩
  · rintro _ ⟨U, u, u', v, rfl⟩
    rw [(sU U ⟨u, u'⟩ v).2]
    exact (sU U ⟨u, u'⟩ v).1
  · have := @MixedShimura.mvPolynomialInProof_2.logLeFinrank
    have c := s0.1 Z s
    obtain ⟨_, ⟨U, ⟨u, v, l⟩, rfl⟩, q⟩ := PureShimura.TorCondition.wSubsetZ a.G.f.binaryPolynomial minpolyIdentity (𝒞 := (fun U => inrBound (B.X r) Θ e.σ (MixedShimura.existsSurjectiveMapRingHom D.numberFieldEqOne μ₀ U)) ''
      {U | MixedShimura.mvPolynomialInProof_2.EmbeddingDimAddSubgroupToOverData D.numberFieldEqOne U ∧ (MixedShimura.existsSurjectiveMapRingHom D.numberFieldEqOne μ₀ U).Nonempty ∧ ∀ x ∈ MixedShimura.existsSurjectiveMapRingHom D.numberFieldEqOne μ₀ U, e.σ x ∈ Z}) c ((to_countable _).image _)
      (forall_mem_image.2 fun U u => (s0.1 _ (sU U u.1 u.2.1).1).1) fun T i => by
        obtain ⟨j, x, v, q⟩ := z i
        replace i := (ackMembershipMembership c.1 (m x v) j q).1 i
        obtain ⟨l, y, h, -, rfl⟩ := s
        obtain ⟨l', w, -⟩ := MatrixSpanBoundCondition.existsSubmoduleSubmodule a t l1 maxLeMaxRightMap h i
        obtain ⟨U, u, u', k⟩ := mulLePow l' x v w.1 (botBound _)
        have o := k.ge ⟨v, ((((l1 g r B).2 _ _).1 w.1).2 _).2 w.1⟩
        exact ⟨_, ⟨U, ⟨⟨u, u'⟩, ⟨x, o⟩, fun y z => w.2 (k.le z).2⟩, rfl⟩, j, x, o, q⟩
    exact ⟨_, ⟨U, u.1, u.2, v, rfl⟩, (q.antisymm (ul (W := MixedShimura.existsSurjectiveMapRingHom D.numberFieldEqOne μ₀ U) (fun _ x => x.1) c.1 l)).trans (sU U u v).2.symm⟩
end MixedShimuraBounds.CharZeroSubmoduleCondition
