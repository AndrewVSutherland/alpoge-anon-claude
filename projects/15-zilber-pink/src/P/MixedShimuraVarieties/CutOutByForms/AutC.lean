import P.MixedShimuraVarieties.CutOutByForms.SubmoduleCompletionContainsSpecial
import P.MixedShimuraVarieties.CutOutByForms.InrBound
import P.MixedShimuraVarieties.CutOutByForms.AutGrp

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.Q.SboSUnionTheory
open Set Pointwise PureShimuraBounds.B.toLexInProof
section
variable {G A : Type} [Group G] [MulAction G A] {Λ Γ : Subgroup G} {T T' : Finset G} {j j' : ℕ} {C C' C'' S S' S'' : Set A → Prop}
  {K K' K'' : ℕ → Set A → Prop} {V W y : Set A}
theorem xMemV_2 (q : intermediateFieldInProof_8 Λ T j C C' S S' K K') (v : C' V) (a : CoeffConstantZeroCondition C y) : submoduleInProof_28 C' S' V (rangeLeStar Λ y) ↔ submoduleInProof_28 C S V y :=
  ⟨fun o => ⟨a, wInclusion_2.trans o.2.1, fun _ b c d => q.dimIdentity a ▸ q.dimIdentity b ▸ o.2.2 _ (q.sbo b) (q.valuationStrictBound_2 b a.1 c) ((subsetAntisymmSubset d).trans (q.inv v))⟩,
    fun o => ⟨q.sbo a, (subsetAntisymmSubset o.2.1).trans (q.inv v), fun Y c d e => by
      obtain ⟨u, u1, rfl⟩ := q.aevalIdentity_5 c
      obtain ⟨t, m, l⟩ := q.selImpl a u1.1 (wInclusion_2.trans d.1)
      have s := q.smulSetSmulSetSubsetIffSubsetInv (q.t t m) u1
      rw [← mulMemMulSmulMem (W := u) (q.t t m)] at d e ⊢
      rw [q.dimIdentity a, q.dimIdentity s]
      exact o.2.2 _ s ⟨l, fun z => d.2 (subsetAntisymmSubset z)⟩ (wInclusion_2.trans e)⟩⟩
theorem starIdentity (q : intermediateFieldInProof_8 Γ T j C C' S S' K K') (q' : intermediateFieldInProof_8 Λ T' j' C C'' S S'' K K'') (l : Λ ≤ Γ) (v : C' V) :
    C'' V ∧ ∀ W, submoduleInProof_28 C' S' V W → ∃ 𝒲, (∀ W₀ ∈ 𝒲, submoduleInProof_28 C'' S'' V W₀) ∧ W = Set.sUnion 𝒲 := by
  have m : ∀ Y : Set A, rangeLeStar Λ Y ⊆ rangeLeStar Γ Y := fun _ _ ⟨γ, g, z⟩ => ⟨γ, l g, z⟩
  have v' : C'' V := ((m V).trans (q.inv v)).antisymm wInclusion_2 ▸ q'.co (q.comapIdentity v)
  refine ⟨v', fun W o => ?_⟩
  obtain ⟨y, a, rfl⟩ := q.aevalIdentity_5 o.1
  refine ⟨(fun γ => rangeLeStar Λ (γ • y)) '' (Γ : Set G), ?_, Subset.antisymm ?_ (sUnion_subset ?_)⟩
  · rintro _ ⟨γ, g, rfl⟩
    exact (xMemV_2 q' v' (q.smulSetSmulSetSubsetIffSubsetInv g a)).2 ((xMemV_2 q v (q.smulSetSmulSetSubsetIffSubsetInv g a)).1 ((mulMemMulSmulMem (W := y) g).symm ▸ o))
  · rintro _ ⟨γ, g, x, b, rfl⟩
    exact ⟨_, ⟨γ, g, rfl⟩, wInclusion_2 (smul_mem_smul_set b)⟩
  · rintro _ ⟨γ, g, rfl⟩
    exact (m _).trans_eq (mulMemMulSmulMem g)
end
open PureShimura MixedShimura MixedShimura.AddDenDvdLcmSInterSubsetOfMemTheory MixedShimuraBounds.IsSaturatedImpl
open SubdomainZilberPink.DiffContDiffOnDifferentiableOnData (wSubsetX dimIdentity_2 monotoneIdentity monotoneInclusion closedConditionIdentity)

theorem sUnionIdentity (aut : MixedShimura.SubfieldCountableCondition) (sp : ClosedConditionFormsCondition) (supportEqUpdate : FormsEmbCondition) {n : ℕ} {D : Datum n} {μ₀} (p : μ₀ ∈ MixedShimura.pts D) {Λ Γ V} (l : Λ ≤ Γ)
    (a : MixedShimura.DimCondition D μ₀ Λ) (b : MixedShimura.DimCondition D μ₀ Γ) (v : OptimalSubvarieties.Closed (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) V) :
    OptimalSubvarieties.Closed (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Λ) V ∧ ∀ W, OptimalWithin D μ₀ Γ V W → ∃ 𝒲, (∀ W₀ ∈ 𝒲, OptimalWithin D μ₀ Λ V W₀) ∧ W = Set.sUnion 𝒲 := by
  have c : SeparatingForms.EncArrTopEncData D μ₀ := ⟨(aut _ D μ₀ p).1, fun μ u => ((aut _ D μ₀ p).2.1 μ u).1, fun _ => RankTransposeToCTheory.existsFrame aut p, fun _ _ _ => RankTransposeToCTheory.detNeMul aut p⟩
  have i : ∀ {Γ}, MixedShimura.DimCondition D μ₀ Γ → ∃ i, Index D μ₀ Γ i := fun ⟨x, T, f, t⟩ =>
    ⟨_, x, f.toFinset, le_rfl, fun γ g => (t γ g).imp fun _ z => ⟨f.mem_toFinset.2 z.1, z.2⟩⟩
  obtain ⟨N, n1, n2Impl, toNNRealSubmodule⟩ := (aut _ D μ₀ p).2.2 Γ Λ b a
  obtain ⟨_, i0⟩ := i n2Impl
  obtain ⟨_, i1Impl⟩ := i b
  obtain ⟨_, i2Impl⟩ := i a
  obtain ⟨P, -, u⟩ := cardLeIntermediateField c toNNRealSubmodule aut sp supportEqUpdate p i0 i1Impl (n1.trans inf_le_left)
  obtain ⟨Q, -, q⟩ := cardLeIntermediateField c toNNRealSubmodule aut sp supportEqUpdate p i0 i2Impl (n1.trans inf_le_right)
  let := measureInProof_2 n
  exact starIdentity u q l v

theorem opt (a : SubmoduleFrameSubalgebraEmbGraphData) (sumMemMap : SubMembershipIsFormCondition) (boundedDegreePolynomial : SubringBaseCondition) (l1 : LieMinpolyIdentityCondition) (emb : MinpolyIdentityFinrankCondition) (autInProof : IsAlgClosedDenCondition) (uniformBounds_19 : RangeAdjoinCondition) (aut : MixedShimura.SubfieldCountableCondition) (psImpl : ClosedFormsCondition) (grp : AddSubgroupMatrixCondition)
    (valFderiv : AddSubgroupMatrixCondition_3) (evalGt : InfinitePlaceClosedCondition) (mvPolynomialEqAeval_2 : ClosedConditionFormsCondition) (mod : ModelSubmoduleSubmoduleCondition) (alg : MatrixOptCondition) (fderivGt : InfinitePlaceModelCondition) : IdealMvPolynomialCondition_18 := fun n D μ₀ p Λ' Γ V le a'' a' v => by
  have c := SeparatingForms.ofRealIdentity uniformBounds_19 aut p
  have n1 := a.G.f.submoduleMatrix_13
  obtain ⟨Γ₀, a₀, n₁, n₀, k, du⟩ := closedConditionEqDim a sumMemMap boundedDegreePolynomial l1 emb autInProof psImpl grp valFderiv evalGt mod alg fderivGt p
  obtain ⟨Λ, l, b, nm⟩ := (aut _ D μ₀ p).2.2 Γ Γ₀ a' a₀
  have c₁ := mvPolynomialInProof_2.valuationIdentity_6 aut psImpl p a₀ b (l.trans inf_le_right) nm
  have c₁' := mvPolynomialInProof_2.valuationIdentity_6 aut psImpl p a' b (l.trans inf_le_left) nm
  have c₀ := mvPolynomialInProof_2.valuationIdentity_6 (D := D.numberFieldEqOne) aut psImpl p a₀ b (l.trans inf_le_right) nm
  have tagInProof_10 := mvPolynomialInProof_2.valuationIdentity_6 (D := D.numberFieldEqOne) aut psImpl p a' b (l.trans inf_le_left) nm
  have o₁ := c₁.noeth n₁.wf n₁.bdd
  have finiteIndexInProof_14 := c₀.noeth n₀.wf n₀.bdd
  have st := c.isIntegralInProof_9 a'
  have op : ∀ W, OptimalWithin D μ₀ Γ V W → OptimalWithin D.numberFieldEqOne μ₀ Γ V W := fun W o => closedSInf (X := MixedShimura.hermitianDomain D μ₀) (𝓕 := MixedShimura.forms D.numberFieldEqOne μ₀ Γ)
    (𝓖 := MixedShimura.forms D μ₀ Γ) (submoduleAddSubmonoid := MixedShimura.Special D.numberFieldEqOne μ₀ Γ) (subalgebraInProof_3 := MixedShimura.Special D μ₀ Γ) (c := k) (fun W w => ((st W).1 w).1)
    (fun _ => valuationLeCard c a') (fun W w => by
      obtain ⟨Y, y, rfl⟩ := closedConditionIdentity c₁'.cl n1 o₁ c₁'.act c₁'.arrGt w
      have y0Impl := valuationLeCard c b y
      exact ⟨(dimIdentity_2 tagInProof_10.cl n1 finiteIndexInProof_14 tagInProof_10.act tagInProof_10.arrGt y0Impl).trans ((dimIdentity_2 c₀.cl n1 finiteIndexInProof_14 c₀.act c₀.arrGt y0Impl).symm.trans
        ((du _ (c₁.intermediateFieldGt y).1 (c₀.intermediateFieldGt y0Impl)).trans (congrArg (· + k) ((dimIdentity_2 c₁.cl n1 o₁ c₁.act c₁.arrGt y).trans
          (dimIdentity_2 c₁'.cl n1 o₁ c₁'.act c₁'.arrGt y).symm)))), finiteIndexInProof_14.bdd.mono ((monotoneIdentity tagInProof_10.cl n1 finiteIndexInProof_14 tagInProof_10.act tagInProof_10.arrGt
            (SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.subsetAntisymmWInclusionEq tagInProof_10.act (wSubsetX y.1)).subset).subset.trans (monotoneInclusion (wSubsetX w.1)))⟩)
    ⟨⊤, fun _ _ _ _ => trivial, le_top, ⟨μ₀, evalEqSuccAbove.ge (mem_connectedComponentIn p)⟩, by
      rw [evalEqSuccAbove, ((st (MixedShimura.hermitianDomain D μ₀)).1 ⟨∅, empty_subset _, by simp⟩).2]⟩
    (fun S s => ⟨isIntegralElemInProof_2 aut p s, mvPolynomialEqAeval_2 _ D μ₀ p Γ S a' s⟩)
    (fun S W s w l => w.2.1.elim fun μ m => mvPolynomialAut aut p a' s (mvPolynomialInProof_2.oneMemMatrix ((st W).1 w.1).2) m (wSubsetX w.1 m) l) v o
  have h := sUnionIdentity aut mvPolynomialEqAeval_2 (embSubMembership a.b.conjInProof_8 boundedDegreePolynomial emb grp evalGt aut psImpl) (D := D.numberFieldEqOne) p le a'' a' ((st V).1 v).1
  exact ⟨h.1, fun W o => h.2 W (op W o)⟩

end MixedShimuraBounds.Q.SboSUnionTheory
