import P.MixedShimuraVarieties.CutOutByForms.ConstantFamily
import P.MixedShimuraVarieties.CutOutByForms.Split
import P.MixedShimuraVarieties.CutOutByForms.CenterInvariant

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.IsSaturatedImpl
open PureShimura MixedShimura Set
open SubdomainZilberPink.DiffContDiffOnDifferentiableOnData (wSubsetX dimIdentity_2 monotoneIdentity monotoneInclusion closedConditionIdentity)

theorem inrBound (a : SubmoduleFrameSubalgebraEmbGraphData) (sumMemMap : SubMembershipIsFormCondition) (boundedDegreePolynomial : SubringBaseCondition) (l1 : LieMinpolyIdentityCondition) (emb : MinpolyIdentityFinrankCondition) (autInProof : IsAlgClosedDenCondition) (uniformBounds_19 : RangeAdjoinCondition) (aut : MixedShimura.SubfieldCountableCondition) (psImpl : ClosedFormsCondition) (grp : AddSubgroupMatrixCondition)
    (valFderiv : AddSubgroupMatrixCondition_3) (evalGt : InfinitePlaceClosedCondition) (mvPolynomialEqAeval_2 : ClosedConditionFormsCondition) (mod : ModelSubmoduleSubmoduleCondition) (alg : MatrixOptCondition) (fderivGt : InfinitePlaceModelCondition) : IsAlgClosedIntermediateField := fun n D μ₀ p Γ C a' h V v => by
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
  have elimInr_10 : V ⊆ MixedShimura.hermitianDomain D μ₀ := wSubsetX (𝓕 := MixedShimura.forms D μ₀ Γ) v
  obtain ⟨v0, v1⟩ := (st V).1 v
  obtain ⟨⟨δ, h1⟩, h2⟩ := h V v0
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
  refine ⟨⟨δ, (zInclusion_3 (D := D) (μ₀ := μ₀)).antisymm (wInclusion_8 elimInr_10 (mvPolynomialInProof_2.oneMemMatrix v1) subset_rfl) ▸ cutOutInWeight_4 c h1⟩, fun δ t => ?_⟩
  obtain ⟨f1, f2, f3Impl⟩ := h2 δ (aevalEqZero_22 t)
  refine ⟨f1.subset op, (Set.ncard_le_ncard op f1).trans f2, fun W o => ?_⟩
  obtain ⟨Z, z1Impl, z2Impl⟩ := f3Impl W (op W o)
  exact ⟨_, cutOutInWeight_4 c z1Impl, ⟨o.1, wInclusion_8 (o.2.1.trans elimInr_10) (mvPolynomialInProof_2.oneMemMatrix ((st W).1 o.1.1).2) z2Impl.1.2⟩,
    fun Y y l => z2Impl.2 ⟨valuationLeCard c a' y.1, y.2.trans zInclusion_3⟩ l⟩

end MixedShimuraBounds.IsSaturatedImpl
