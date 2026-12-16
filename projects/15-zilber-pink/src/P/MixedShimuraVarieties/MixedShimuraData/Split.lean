import P.SiegelModularVarieties.UniformizingMaps.SqNormNormSqApply
import P.MixedShimuraVarieties.LieAlgebraLifts.ValuationSubmonoidCondition
import P.MixedShimuraVarieties.CutOutByForms.DimSubfield
import P.SiegelModularVarieties.UniformizingMaps.Chart

set_option autoImplicit false
noncomputable section
namespace MixedShimura.ModelSequenceOfBlowupsCondition
open Matrix Complex PureShimura Filter Topology SubmoduleFinAttributeCandData MixedShimura.L
open SiegelModularVarieties (Pt IdealIndRenameBindData)
open SiegelModularVarieties.SequenceOfBlowupsCondition (sym isTranscendenceBasisEqTrdeg submoduleInProof_100 symIdentity_2 symEqV)
variable {g r M : ℕ} {B : SubmoduleFinAttributeCandData g} {x z : B.P r} {l : B.L r} {γ : SiegelModularVarieties.submoduleAddSubmonoid (g + r)} {δ : memPts B.D.n}

structure subringInProof_16 : Prop where
  (j2Impl : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition) (k3 : SiegelModularVarieties.SequenceOfBlowupsCondition.DifferentiableOnMapsToCondition) (invMem : OptimalSubvarieties.UniformizingMaps.AnalyticOnNhdMapsToCondition_2) (mulNotMemNonunits : OptimalSubvarieties.UniformizingMaps.ValuationConditionSymCondition) (canonicalHeights_11 : OptimalSubvarieties.UniformizingMaps.FiniteDimensionalNumberField) (lieInProof_5 : OptimalSubvarieties.UniformizingMaps.ValuationConditionContainsSpecial)
variable (M) in
structure subalgebraInProof_8 (W : Set (B.P r)) (G : MonodromyFramework.MatrixMvPolynomialMatrixZeroLocus) (Φ : MonodromyFramework.submoduleInProof_9 G → B.P r) (π : MonodromyFramework.submoduleAddSubmonoid G →* SiegelModularVarieties.submoduleAddSubmonoid (g + r) × memPts B.D.n) : Prop where
  convexOnIcc : Convex ℝ G.X
  im : Φ '' G.X = W ∧ W ⊆ B.X r
  mulMemLinearMap : ∀ h, h ∈ π.range ↔ (h.1 ∈ OptimalSubvarieties.subgroupInProof_5 g r M ∧ h.2 ∈ B.D.subMembership M) ∧ ∀ z ∈ B.X r, z ∈ W ↔ valuationStrictBound h.1 h.2 z ∈ W
  analyticAtGtPolynomial : ∀ v ∈ G.X, AnalyticAt ℂ (fun v => contDiffAtEqFderiv (Φ v)) v ∧ Function.Injective (fderiv ℂ (fun v => contDiffAtEqFderiv (Φ v)) v) ∧
    ∀ h, Φ (MonodromyFramework.submoduleInProof_13 h v) = valuationStrictBound (π h).1 (π h).2 (Φ v)
  mvPolynomialIffAeval : ∀ K ⊆ B.X r, IsCompact K → ∃ K' ⊆ G.X ∩ Φ ⁻¹' fixedFieldMemIcc M K, IsCompact K' ∧ ∀ v ∈ G.X, ∀ γ ∈ OptimalSubvarieties.subgroupInProof_5 g r M, ∀ δ ∈ B.D.subMembership M,
    valuationStrictBound γ δ (Φ v) ∈ K → ∃ h, MonodromyFramework.submoduleInProof_13 h v ∈ K'
theorem zMembership_8 (h : z ∈ submoduleSubmodule l x) : z ∈ B.X r := xMembership_6 h.1.1 h.2.1
theorem continuousOnInProof_15 (y : LieCanonicalHeightsAddBoundGraphData) : ContinuousOn contDiffAtEqFderiv (B.X r) := continuousOn_pi.2 (Sum.rec
  (fun i => (continuous_fst.matrix_elem i.1 i.2).continuousOn)
  fun i => continuousOn_pi.1 ((y.mvPolynomialInProof_1035 B.D).1.comp continuousOn_snd fun _ m => m.2) i)
theorem split (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData B.D) : ∃ (L₁ : _ →L[ℂ] SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleInProof_9 (g + r)) (L₂ : _ →L[ℂ] Fin c.N → ℂ) (R : _ × _ →L[ℂ] _),
    ∀ z ∈ B.X r, L₁ (contDiffAtEqFderiv z) = isTranscendenceBasisEqTrdeg z.1 ∧ L₂ (contDiffAtEqFderiv z) = c.cd z.2 ∧ R (isTranscendenceBasisEqTrdeg z.1, c.cd z.2) = contDiffAtEqFderiv z := by
  obtain ⟨L, h⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  refine ⟨LinearMap.toContinuousLinearMap (LinearMap.funLeft ℂ ℂ fun p => Sum.inl p.1),
    LinearMap.toContinuousLinearMap (L ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr), LinearMap.toContinuousLinearMap (LinearMap.pi (Sum.elim
      (fun p : OptimalSubvarieties.AlgebraicNumbersCondition (g + r) => entryLinearMap ℂ ℂ p.1 p.2 ∘ₗ submoduleInProof_100 ∘ₗ .fst ℂ _ _) fun i => .proj i ∘ₗ c.B.mulVecLin ∘ₗ .snd ℂ _ _)),
    fun z m => ⟨rfl, (congrArg L (c.bij.2 _ m.2).2.2).symm.trans (LinearMap.congr_fun h _), funext (Sum.rec
      (fun p => congrFun (congrFun (symIdentity_2 m.1.1) p.1) p.2) (congrFun (c.bij.2 _ m.2).2.2))⟩⟩
variable (a : SubmoduleFrameSubalgebraEmbGraphData)
include a
theorem denNeZero (h : OptimalSubvarieties.baseVarInProof γ) {T : Pt (g + r)} (m : T ∈ OptimalSubvarieties.detEqUniv g r) : (SiegelModularVarieties.den γ.1 T).det ≠ 0 := by
  obtain ⟨-, γ₀, -, -, e, -⟩ := (a.l.extInProof_10 g r).2.2.1 γ h
  rw [(a.l.extInProof_8 g r).2.2.1 γ h, ← e]
  exact (((a.G.f.coeffX g).2.1 γ₀).2 _ m.2).1
variable (y : LieCanonicalHeightsAddBoundGraphData)
include y
theorem subgroupSubmoduleSubmoduleMem (h : γ ∈ OptimalSubvarieties.subgroupInProof_5 g r M) (h' : δ ∈ B.D.subMembership M) (m : z ∈ B.X r) : valuationStrictBound γ δ z ∈ B.X r :=
  ⟨OptimalSubvarieties.arithmeticActionMembership a.G a.l (OptimalSubvarieties.baseVarInProof_2 a.l h) m.1, (((y.lv _ M).1 δ).1 h').1.2.le ⟨_, m.2, rfl⟩⟩
omit y in
theorem submoduleSubmoduleIff_11 (h : γ ∈ OptimalSubvarieties.subgroupInProof_5 g r M) (m : z ∈ B.X r) : z ∈ valuationStrictBound γ δ '' submoduleSubmodule l x ↔ valuationStrictBound γ⁻¹ δ⁻¹ z ∈ submoduleSubmodule l x :=
  ⟨fun ⟨_, u, e⟩ => by rwa [← e, subringEqNorm a (OptimalSubvarieties.baseVarInProof_2 a.l h) _ (zMembership_8 u)],
    fun u => ⟨_, u, by simpa only [inv_inv] using subringEqNorm a (OptimalSubvarieties.baseVarInProof_2 a.l (inv_mem h)) δ⁻¹ m⟩⟩
theorem analyticAtIdentity_16 (j : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition) (h : γ ∈ OptimalSubvarieties.subgroupInProof_5 g r M) (h' : δ ∈ B.D.subMembership M) : ∃ ψ : _ → OptimalSubvarieties.AlgebraicNumbersCondition (g + r) ⊕ Fin B.D.n → ℂ,
    ∀ z ∈ B.X r, AnalyticAt ℂ ψ (contDiffAtEqFderiv z) ∧ ψ (contDiffAtEqFderiv z) = contDiffAtEqFderiv (valuationStrictBound γ δ z) := by
  obtain ⟨c, -⟩ := y.subringInProof_26 B.D
  obtain ⟨L₁, L₂, R, s⟩ := split (r := r) c
  refine ⟨fun u => R (SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleInProof_13 γ (L₁ u), c.cd (arithmeticAction δ (c.pt (L₂ u)))), fun z m => ⟨(R.analyticAt _).comp (.prod
    (((j _ _).2 γ ((symIdentity_2 m.1.1).symm ▸ denNeZero a (OptimalSubvarieties.baseVarInProof_2 a.l h) m.1)).1.comp_of_eq (L₁.analyticAt _) (s z m).1)
    ((c.differentiableAtGtTop δ (((y.lv _ M).1 δ).1 h').1 _ (c.bij.2 _ m.2).1).comp_of_eq (L₂.analyticAt _) (s z m).2.1)), ?_⟩⟩
  simp only [(s z m).1, (s z m).2.1, (c.bij.2 _ m.2).2.1, SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleInProof_13, symIdentity_2 m.1.1]
  exact (s _ (subgroupSubmoduleSubmoduleMem a y h h' m)).2.2
variable (M) in
def adjoinLeSubmodule (W : Set (B.P r)) : Subgroup (SiegelModularVarieties.submoduleAddSubmonoid (g + r) × memPts B.D.n) where
  carrier := {h | (h.1 ∈ OptimalSubvarieties.subgroupInProof_5 g r M ∧ h.2 ∈ B.D.subMembership M) ∧ ∀ z ∈ B.X r, z ∈ W ↔ valuationStrictBound h.1 h.2 z ∈ W}
  one_mem' := ⟨⟨one_mem _, one_mem _⟩, fun z _ => (nIdentity_2 z).symm.subst (motive := fun u => z ∈ W ↔ u ∈ W) .rfl⟩
  mul_mem' := fun u v => ⟨⟨mul_mem u.1.1 v.1.1, mul_mem u.1.2 v.1.2⟩, fun z m => ((v.2 z m).trans (u.2 _ (subgroupSubmoduleSubmoduleMem a y v.1.1 v.1.2 m))).trans
    (by rw [← mulIdentity_18 a (OptimalSubvarieties.baseVarInProof_2 a.l v.1.1) (OptimalSubvarieties.baseVarInProof_2 a.l u.1.1) _ _ m]; rfl)⟩
  inv_mem' := fun u => ⟨⟨inv_mem u.1.1, inv_mem u.1.2⟩, fun z m => ((u.2 _ (subgroupSubmoduleSubmoduleMem a y (inv_mem u.1.1) (inv_mem u.1.2) m)).trans
    (by rw [← mulIdentity_18 a (OptimalSubvarieties.baseVarInProof_2 a.l (inv_mem u.1.1)) (OptimalSubvarieties.baseVarInProof_2 a.l u.1.1) _ _ m, mul_inv_cancel, mul_inv_cancel, nIdentity_2])).symm⟩
theorem aMemIntermediateField (d : SubMembershipIsFormCondition) (t : BaseVarSubMembershipCondition) (lc : IsCompactSubgroupCondition) (j : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition) (M0 : 0 < M) (M3Impl : 3 ∣ M) (n : SubSubmoduleCondition l x) :
    ∃ G Φ π, subalgebraInProof_8 M (submoduleSubmodule l x) G Φ π := by
  obtain ⟨m, ch, V₀, V, φ, -, A, -, s⟩ := subFinrank a y d (xMembership_6 n.1.1 n.2.1)
  obtain ⟨W, w, k, e⟩ := s l n
  obtain ⟨Ω, Φ, oneMemPow, powBoundInProof, oneBound, mulBoundInProof_4, powBoundInProof_18, powDivisibility_2, mulLePow_13, b, addBound_44⟩ := A.chartImpl w k
  rw [← e] at powBoundInProof_18
  obtain ⟨ψ, p⟩ := A.maxLeRange
  obtain ⟨L, hL⟩ := (Fintype.linearCombination ℂ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun u e => mulLePow_13 0 oneBound
    (((differentialEqAevalAeval (powDivisibility_2 0 oneBound) (aevalNeIdeal 0 u) (by simp)).unique ((hasDerivAt_const 0 (contDiffAtEqFderiv x)).congr_of_eventuallyEq (.of_forall fun q =>
      congrArg contDiffAtEqFderiv ((addBound_44 _ x A.mem).2 (A.zero.trans (show Fintype.linearCombination ℂ b _ = 0 by simp [e]).symm)).2))).trans
        (map_zero _).symm))
  have i1Impl : ∀ v ∈ Ω, Φ v ∈ submoduleSubmodule l x := fun v m => powBoundInProof_18.le ⟨v, m, rfl⟩
  have i2Impl : ∀ v ∈ Ω, L (ψ (contDiffAtEqFderiv (Φ v))) = v := fun v m => by
    rw [(p _ (zMembership_8 (i1Impl v m))).2, (addBound_44 v _ (zMembership_8 (i1Impl v m))).1 ⟨m, rfl⟩]; exact LinearMap.congr_fun hL v
  have i3Impl : ∀ z ∈ submoduleSubmodule l x, L (ψ (contDiffAtEqFderiv z)) ∈ Ω ∧ Φ (L (ψ (contDiffAtEqFderiv z))) = z := fun z m => by
    obtain ⟨v, m', rfl⟩ := powBoundInProof_18.ge m
    rw [i2Impl v m']; exact ⟨m', rfl⟩
  have i4Impl := fun (h : adjoinLeSubmodule M a y (submoduleSubmodule l x)) v m => i3Impl _ ((h.2.2 _ (zMembership_8 (i1Impl v m))).1 (i1Impl v m))
  have analyticAtGtPolynomial : ∀ γ ∈ OptimalSubvarieties.subgroupInProof_5 g r M, ∀ δ ∈ B.D.subMembership M, ∃ ρ : _ → Fin (minpolyIdentity l x) → ℂ, ∀ z ∈ B.X r, AnalyticAt ℂ ρ (contDiffAtEqFderiv z) ∧
      ρ (contDiffAtEqFderiv z) = L (ψ (contDiffAtEqFderiv (valuationStrictBound γ δ z))) := fun γ u δ v =>
    let ⟨ρ, h⟩ := analyticAtIdentity_16 a y j u v
    ⟨fun q => L (ψ (ρ q)), fun z m => ⟨((LinearMap.toContinuousLinearMap L).analyticAt _).comp
      ((p _ (subgroupSubmoduleSubmoduleMem a y u v m)).1.comp_of_eq (h z m).1 (h z m).2), congrArg (L ∘ ψ) (h z m).2⟩⟩
  let G : MonodromyFramework.MatrixMvPolynomialMatrixZeroLocus := ⟨_, Empty, adjoinLeSubmodule M a y (submoduleSubmodule l x), Ω, fun h v => L (ψ (contDiffAtEqFderiv (valuationStrictBound h.1.1 h.1.2 (Φ v)))), 1, 1, 1, 1, oneMemPow, fun v m =>
    ⟨(congrArg (L ∘ ψ ∘ contDiffAtEqFderiv) (nIdentity_2 _)).trans (i2Impl v m), fun h => ⟨(i4Impl h v m).1,
      let ⟨ρ, k⟩ := analyticAtGtPolynomial _ h.2.1.1 _ h.2.1.2
      ((k _ (zMembership_8 (i1Impl v m))).1.comp (f := fun v => contDiffAtEqFderiv (Φ v)) (powDivisibility_2 v m)).congr ((oneMemPow.eventually_mem m).mono fun v m =>
        (k _ (zMembership_8 (i1Impl v m))).2), fun h' => by
      rw [(i4Impl h v m).2, ← mulIdentity_18 a (OptimalSubvarieties.baseVarInProof_2 a.l h.2.1.1) (OptimalSubvarieties.baseVarInProof_2 a.l h'.2.1.1) _ _ (zMembership_8 (i1Impl v m))]; rfl⟩⟩,
    one_mul _, one_mul _⟩
  refine ⟨G, Φ, Subgroup.subtype _, powBoundInProof, ⟨powBoundInProof_18, fun _ => zMembership_8⟩, Subgroup.ext_iff.1 (Subgroup.range_subtype _), fun v m => ⟨powDivisibility_2 v m, mulLePow_13 v m, fun h =>
    (congrArg Φ (MonodromyFramework.submoduleIdentity_12 (g := G) h m)).trans (i4Impl h v m).2⟩, fun K s k => ?_⟩
  have f := (lc g r B M l x M0 n K s k).1
  choose! β u δ v e using fun Z (h : Z ∈ {Z | (∃ γ ∈ OptimalSubvarieties.subgroupInProof_5 g r M, ∃ δ ∈ B.D.subMembership M, Z = valuationStrictBound γ δ '' submoduleSubmodule l x) ∧ (Z ∩ K).Nonempty}) => h.1
  have powBoundInProof_12 := fun Z h z m => (Set.ext_iff.1 (e Z h) z).trans (submoduleSubmoduleIff_11 a (u Z h) m)
  refine ⟨⋃ Z ∈ _, (fun z => L (ψ (contDiffAtEqFderiv (valuationStrictBound (β Z)⁻¹ (δ Z)⁻¹ z)))) '' (Z ∩ K), Set.iUnion₂_subset fun Z h => Set.image_subset_iff.2
    fun z m => ?_, f.isCompact_biUnion fun Z h => IsCompact.image_of_continuousOn ?_ ?_, fun w m γ' u' δ' v' q => ?_⟩
  · have := i3Impl _ ((powBoundInProof_12 Z h z (s m.2)).1 m.1)
    exact ⟨this.1, _, inv_mem (u Z h), _, inv_mem (v Z h), z, m.2, this.2⟩
  · obtain ⟨η, -, -, -, t⟩ := (t g r B).1 _ (OptimalSubvarieties.baseVarInProof_2 a.l (u Z h)) _ (subMembershipLePow y.lv _ M3Impl (v Z h))
    obtain ⟨l', -, -, -, t⟩ := t l
    rw [e Z h, (t x n).2.2.1]
    exact k.of_isClosed_subset (lc g r B M l' _ M0 (t x n).1 K s k).2 Set.inter_subset_right
  · obtain ⟨ρ, k⟩ := analyticAtGtPolynomial _ (inv_mem (u Z h)) _ (inv_mem (v Z h))
    exact ContinuousOn.congr (f := fun z => ρ (contDiffAtEqFderiv z)) (fun z m => (k z (s m.2)).1.continuousAt.comp_continuousWithinAt
      ((continuousOnInProof_15 y z (s m.2)).mono fun _ m => s m.2)) fun z m => (k z (s m.2)).2.symm
  · have h : valuationStrictBound γ' δ' '' submoduleSubmodule l x ∈ {Z | (∃ γ ∈ OptimalSubvarieties.subgroupInProof_5 g r M, ∃ δ ∈ B.D.subMembership M, Z = valuationStrictBound γ δ '' submoduleSubmodule l x) ∧ (Z ∩ K).Nonempty} :=
      ⟨⟨γ', u', δ', v', rfl⟩, _, ⟨_, i1Impl w m, rfl⟩, q⟩
    have mu := fun z m => mulIdentity_18 a (OptimalSubvarieties.baseVarInProof_2 a.l u') (OptimalSubvarieties.baseVarInProof_2 a.l (inv_mem (u _ h))) δ' (δ (valuationStrictBound γ' δ' '' submoduleSubmodule l x))⁻¹ (x := z) m
    refine ⟨⟨(_, _), ⟨mul_mem (inv_mem (u _ h)) u', mul_mem (inv_mem (v _ h)) v'⟩, fun z m => ?_⟩,
      Set.mem_biUnion h ⟨_, ⟨⟨_, i1Impl w m, rfl⟩, q⟩, by rw [MonodromyFramework.submoduleIdentity_12 (g := G) _ m]; simp only [G, mu _ (zMembership_8 (i1Impl w m))]⟩⟩
    rw [mu z m, ← powBoundInProof_12 _ h _ (subgroupSubmoduleSubmoduleMem a y u' v' m), submoduleSubmoduleIff_11 a u' (subgroupSubmoduleSubmoduleMem a y u' v' m), subringEqNorm a (OptimalSubvarieties.baseVarInProof_2 a.l u') _ m]
end MixedShimura.ModelSequenceOfBlowupsCondition
