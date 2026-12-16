import P.MixedShimuraVarieties.LieAlgebraLifts.Nonnegative
import P.MixedShimuraVarieties.LieAlgebraLifts.MkMulMkReindexAlgEquiv
import P.MixedShimuraVarieties.LieAlgebraLifts.VecMulVecToR
import P.MixedShimuraVarieties.LieAlgebraLifts.MemSupportIffCoeffSum

set_option autoImplicit false
noncomputable section
namespace MixedShimura.ModelSequenceOfBlowupsCondition
open Matrix PureShimura Filter Topology MixedShimura.L
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} (a : SubmoduleFrameSubalgebraEmbGraphData)
include a
section
open SiegelModularVarieties (Pt submoduleAddSubmonoid numberFieldHeight derivationInProof MatrixIsSymmHermiteHermiteData)
open OptimalSubvarieties
variable {K : Set (Pt (g + r))} (s : K ⊆ detEqUniv g r) (k : IsCompact K)
include s k
theorem imageSubsetIffImageMem (N : ℕ) : {𝔨 | TotalDegreeCondition 𝔨 N ∧ ∃ T ∈ K, IntegralIdentityLogCondition 𝔨 T}.Finite := by
  obtain ⟨c, G, c0, hG⟩ := (a.G.f.submoduleCondition_5 g).2.2.2.1 (rankLeMinpoly '' K) (Set.image_subset_iff.2 fun T m => (s m).2)
    (k.image (continuous_id.matrix_submatrix _ _))
  obtain ⟨𝒩, f, h⟩ := (a.l.conjInProof_2 g r).2.1 c N c0
  refine k.induction_on (p := fun K => {𝔨 | TotalDegreeCondition 𝔨 N ∧ ∃ T ∈ K, IntegralIdentityLogCondition 𝔨 T}.Finite) (by simp)
    (fun _ _ u v => v.subset fun _ ⟨i, T, m, j⟩ => ⟨i, T, u m, j⟩)
    (fun _ _ u v => (u.union v).subset fun _ ⟨i, T, m, j⟩ => m.imp (fun m => ⟨i, T, m, j⟩) fun m => ⟨i, T, m, j⟩) fun T₀ m => ?_
  choose δ hδ hLe_2 using fun γ => PolynomialBounds.isOpenMemTarget a.G.f.coeffX a.l.extInProof_7 a.l.extInProof_10 a.l.extInProof_8 γ (s m)
  refine ⟨_, (((G.eventually_all.2 fun γ _ => hLe_2 γ).filter_mono (nhdsWithin_mono _ s)).and self_mem_nhdsWithin),
    (G.finite_toSet.biUnion fun γ _ => f.biUnion (t := fun 𝔫 => {𝔨 | numberFieldHeight (derivationInProof (δ γ).1) 𝔨 𝔫}) fun 𝔫 _ => Set.Subsingleton.finite
      fun 𝔨 h lieComap h' => LieSubalgebra.ext _ _ fun A => (h A).trans (h' A).symm).subset fun 𝔨 ⟨i, T, ⟨u, v⟩, j⟩ => ?_⟩
  obtain ⟨γ, g1, g2⟩ := hG _ ⟨T, v, rfl⟩
  obtain ⟨𝔫, e⟩ := existsDerivation a.G (δ γ) 𝔨
  obtain ⟨t, -, t'⟩ := traceDivisibility a.G a.l (hδ γ) e
  exact Set.mem_biUnion g1 (Set.mem_biUnion ((h 𝔫 _ (u γ g1 c g2) (t N i)).1 ((t' T j.1).2.1 j)) e)
theorem baseVarEqArithmeticAction {𝔩 : SiegelModularVarieties.Lie (g + r)} {T : Pt (g + r)} (n : SubSubmoduleCondition 𝔩 T) :
    {Z | (∃ γ, baseVarInProof γ ∧ Z = SiegelModularVarieties.arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔩 T) ∧ (Z ∩ K).Nonempty}.Finite := by
  obtain ⟨b1Impl, b2Impl, -, b3Impl⟩ := a.l.lieCondition g r g r
  obtain ⟨𝔭, p, q⟩ := (a.l.extInProof_3 g r).2.1
  have m := (q T n.1).1.normalizerInProof a.l n
  have le : 𝔩 ≤ 𝔭 ⊓ 𝔩.normalizer := le_inf (fun A u => (p A).2 (n.2.1 A u)) 𝔩.le_normalizer
  obtain ⟨𝔥, h⟩ := b3Impl _ 𝔩 _ m.2.1 le inf_le_right le_rfl
  obtain ⟨N, z⟩ := (a.l.conjInProof_2 _ _).1 𝔥
  have h' : ∀ X ∈ submoduleSubmodule 𝔩 T, IntegralIdentityLogCondition 𝔥 (boundedDegreeMembership T X) := fun X u => (h _).2 ⟨T, X, rfl, m, m.submoduleSubmoduleIff.1 (submoduleSubmoduleInclusion le T u), u⟩
  refine ((imageSubsetIffImageMem a (K := boundedDegreeMembership T '' K) (Set.image_subset_iff.2 fun X u => (b1Impl T X).1.2 ⟨n.1, s u⟩) (k.image
    ((continuous_const.matrix_fromBlocks continuous_const continuous_const continuous_id).matrix_reindex _ _)) N).image
      fun 𝔪 => {X | IntegralIdentityLogCondition 𝔪 (boundedDegreeMembership T X)}).subset ?_
  rintro _ ⟨⟨γ, u, rfl⟩, X, v, v'⟩
  obtain ⟨δ, d, -, d'⟩ := b2Impl 1 γ (fun _ => one_mulVec _) u
  simp only [arithmeticActionEqEval] at d'
  obtain ⟨𝔪, e⟩ := existsDerivation a.G δ 𝔥
  obtain ⟨t, -, t'⟩ := traceDivisibility a.G a.l d e
  have w : ∀ X ∈ SiegelModularVarieties.arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔩 T, IntegralIdentityLogCondition 𝔪 (boundedDegreeMembership T X) := Set.forall_mem_image.2 fun X u =>
    d' T n.1 X u.1 ▸ (t' _ (h' X u).1).2.1 (h' X u)
  refine ⟨𝔪, ⟨t N z, _, ⟨X, v', rfl⟩, w X v⟩, Set.ext fun X => ⟨fun u => ?_, w X⟩⟩
  have i := h' T (yMemSubmoduleSubmodule 𝔩 n.1)
  obtain ⟨Y, j, e⟩ := (t' _ i.1).2.2.1.ge (((t' _ i.1).2.1 i).submoduleSubmoduleIff.2 u)
  obtain ⟨T₁, T₂, rfl, j1Impl, j2Impl, hValuationSubringGtPowerSeries⟩ := (h _).1 (i.submoduleSubmoduleIff.1 j)
  rw [d' _ j1Impl.1 _ j2Impl.1] at e
  obtain ⟨rfl, -, -, rfl⟩ := fromBlocks_inj.1 ((reindex _ _).injective e)
  exact ⟨_, hValuationSubringGtPowerSeries, rfl⟩
end
open SubmoduleFinAttributeCandData
theorem continuousOnFilter (B : SubmoduleFinAttributeCandData g) : ContinuousOn B.filterInProof_4 (B.X r) := by
  obtain ⟨b, -, s⟩ := AdelicGaloisAction.arithmeticActionSubring.rangeInclusionIdentity B.singleIdentity_6
  obtain ⟨l, hl⟩ := (AdelicGaloisAction.arithmeticActionSubring.rangeInclusion ℝ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 s.toLtImpl.injectiveRangeInclusion)
  refine (AdelicGaloisAction.RangeIsAlgClosedCondition.toFunElimBound ℝ B.e).continuous_of_finiteDimensional.comp_continuousOn (.prodMk (.congr
    (((2 : ℝ)⁻¹ • l).continuous_of_finiteDimensional.comp_continuousOn ((a.G.f.coefficientNormInProof_4 g).2.2.1.comp (f := fun z : B.P r => OptimalSubvarieties.rankLeMinpoly z.1)
      (continuous_fst.matrix_submatrix _ _).continuousOn fun z m => m.1.2)) fun z m => ?_) continuousOn_snd)
  simp [s.ofRealIdentity (OptimalSubvarieties.rankLeMinpoly z.1) m.1.2, ← LinearMap.comp_apply l, hl]

theorem monoImageSubsetIff (y : LieCanonicalHeightsAddBoundGraphData) (t : BaseVarSubMembershipCondition) : IsCompactSubgroupCondition := fun g r B M l x _ n K s k => by
  have c := (continuousOnFilter a B).mono s
  refine ⟨((baseVarEqArithmeticAction a (K := Prod.fst '' K) (Set.image_subset_iff.2 fun z m => (s m).1) (k.image continuous_fst) n.1).image2
    (fun Z Z' => {z | z.1 ∈ Z ∧ B.filterInProof_4 z ∈ Z'}) ((y.isCompactRelBound _ _ _ n.2).1 _ (Set.image_subset_iff.2 fun z m => filterMembership (s m))
      (k.image_of_continuousOn c))).subset ?_, ?_⟩
  · rintro _ ⟨⟨γ, u, δ, v, rfl⟩, z, w, w'⟩
    replace u := OptimalSubvarieties.baseVarInProof_2 a.l u
    replace v := (((y.lv _ M).1 δ).1 v).1
    obtain ⟨η, e1, -, e2, -⟩ := (t g r B).1 γ u 1 (one_mem _)
    have i : ∀ (D : Dt) γ, γ ∈ D.subMembership 1 ↔ PureShimura.ArithmeticActionCondition_2 D.L D.y₀ γ := fun D γ => ((y.lv D 1).1 γ).trans (and_iff_left fun _ _ => one_dvd _)
    have e3Impl := (i _ _).1 (mul_mem ((i _ _).2 ((AdelicGaloisAction.RangeIsAlgClosedCondition.iffElimBoundMapMul B.prodIdentity_2 1 δ).2 ⟨(i _ _).1 (one_mem _), v⟩)) ((i _ _).2 e1))
    have o : ∀ {n} (u : MatrixMvPolynomialCondition n ℝ), arithmeticAction 1 u = u := fun u => (congrArg (· *ᵥ u) PureShimura.L.idealIdentityEqOne).trans (one_mulVec u)
    have mu : ∀ γ δ (u : MatrixMvPolynomialCondition B.E.n ℝ), arithmeticAction (γ * δ) u = arithmeticAction γ (arithmeticAction δ u) := fun γ δ u =>
      (congrArg (· *ᵥ u) (PureShimura.L.idealIdentityIdentity_2 γ δ)).trans (mulVec_mulVec _ _ _).symm
    have e4 : ∀ z ∈ B.X r, B.filterInProof_4 (valuationStrictBound γ δ z) = arithmeticAction (AdelicGaloisAction.RangeIsAlgClosedCondition.evalEqZero B.e 1 δ * η) (B.filterInProof_4 z) := fun z m => by
      rw [mu, ← (e2 z m).2]
      exact ((AdelicGaloisAction.RangeIsAlgClosedCondition.arithmeticActionEqElimBound 1 δ _ _).trans (congrArg₂ _ (o _) (congrArg _ (o _)))).symm
    generalize AdelicGaloisAction.RangeIsAlgClosedCondition.evalEqZero B.e 1 δ * η = η at e3Impl e4
    have j : ∀ z ∈ valuationStrictBound γ δ '' submoduleSubmodule l x, z.1 ∈ SiegelModularVarieties.arithmeticActionImpl γ.1 '' OptimalSubvarieties.submoduleSubmodule l.1 x.1 ∧ B.filterInProof_4 z ∈ arithmeticAction η '' B.E.submoduleSubmodule l.2 (B.filterInProof_4 x) :=
      Set.forall_mem_image.2 fun z m => ⟨⟨_, m.1, rfl⟩, _, m.2, (e4 z (xMembership_6 m.1.1 m.2.1)).symm⟩
    refine ⟨_, ⟨⟨γ, u, rfl⟩, _, (j z w).1, z, w', rfl⟩, _, ⟨⟨η, e3Impl, rfl⟩, _, (j z w).2, z, w', rfl⟩,
      Set.ext fun z => ⟨fun ⟨⟨T, p, e⟩, q, p', e'⟩ => ?_, j z⟩⟩
    obtain ⟨b, m, f⟩ := v.2.ge ((B.prodIdentity_2.2.1 _ _).1 (e'.subst (motive := (· ∈ B.E.X)) (e3Impl.2.le ⟨q, p'.1, rfl⟩))).2
    obtain rfl : valuationStrictBound γ δ (T, b) = z := Prod.ext e f
    replace e' := congrArg (arithmeticAction η⁻¹) (e'.trans (e4 _ ⟨p.1, m⟩))
    rw [← mu, ← mu, inv_mul_cancel, o, o] at e'
    exact ⟨_, ⟨p, e' ▸ p'⟩, rfl⟩
  · convert (isClosed_closure.preimage continuous_fst (t := closure (OptimalSubvarieties.submoduleSubmodule l.1 x.1))).inter
      ((c.sub (continuousOn_const (c := B.filterInProof_4 x))).preimage_isClosed_of_isClosed k.isClosed (submoduleInProof_2 l.2).closed_of_finiteDimensional) using 1
    exact Set.ext fun z => ⟨fun u => ⟨subset_closure u.1.1, u.2, u.1.2.2⟩,
      fun u => ⟨⟨(a.l.extInProof_12 g r _ _ n.1).2.2.1 _ (s u.2.1).1 u.1, filterMembership (s u.2.1), u.2.2⟩, u.2.1⟩⟩
end MixedShimura.ModelSequenceOfBlowupsCondition
