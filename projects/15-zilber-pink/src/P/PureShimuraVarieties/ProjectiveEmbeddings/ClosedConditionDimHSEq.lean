import P.PureShimuraVarieties.ProjectiveEmbeddings.MaximalCondition
import P.PureShimuraVarieties.ProjectiveEmbeddings.StatementEqProofType

set_option autoImplicit false
namespace PureShimura.ProjectiveEmbedding
open Set SiegelModularVarieties.F SubdomainZilberPink.DiffContDiffOnDifferentiableOnData CommuteDiagonalDiagonalMapTheory

theorem closedConditionDimHSEq : SubmoduleMatrixBaseCondition_3 := fun n1 A G _ a Λ X 𝓕 𝓕' subMembershipSubalgebra setInProof_3 c n s1 s2 s3Impl => by
  have differentiableOnGtEval := fun {W} (w : SiegelModularVarieties.F.Subvariety X 𝓕 W) => dimHSEq c.cl n1 n c.act c.arrGt (fun S u γ _ => s1 S u γ) s2 s3Impl w
  have := c.fin
  have m : ∀ 𝒦 : Set (Set A), (∀ V ∈ 𝒦, (∀ γ, a γ '' V ∈ 𝒦) ∧ ∀ V' ∈ 𝒦, V ∩ V' ∈ 𝒦) → ∀ V ∈ 𝒦, ∀ s : Set (G ⧸ Λ),
      linearIndependentInProof a V s ∈ 𝒦 := fun 𝒦 k V v s => by
    induction s, s.toFinite using Set.Finite.induction_on with
    | empty => rwa [linearIndependentInProof, biInter_empty, inter_univ]
    | insert _ _ ih => rw [linearIndependentInProof, biInter_insert, inter_left_comm]; exact (k _ ((k V v).1 _)).2 _ ih
  have ssImpl := fun {W} (w : SiegelModularVarieties.F.Subvariety X 𝓕 W) => wInclusion c.act (wSubsetX w.1)
  refine ⟨fun V W => totalDegreeIffEval c n1 n differentiableOnGtEval, fun 𝒦 k V v W w => have i := m 𝒦 (fun V v => (k V v).2) V v _
    ⟨_, i, up c n1 n differentiableOnGtEval (k V v).1 (k _ i).1 w⟩, fun Z W z w h => ⟨⟨w, (ssImpl w).trans h.1.2⟩, fun Y y l => c.strict n.wf w.1 y.1 l
      ((ssImpl y.1).trans (h.2 ⟨c.intermediateFieldGt y.1, (inrBoundInclusion y.2).trans ((c.cl Z).1 z).2.subset⟩ (inrBoundInclusion l)))⟩, fun Z W z h =>
    ⟨{q | W ⊆ tendstoGtCoeff a Z q}, ⟨c.intermediateFieldGt h.1.1, inrBoundInclusion (subset_inter h.1.2 (subset_iInter₂ fun _ u => u))⟩, fun Y' y l => ?_⟩⟩
  obtain ⟨Y, y1Impl, y2, rfl⟩ := closedConditionIdentity_2 c.cl n1 n c.act c.arrGt y.1
    (m {V | SiegelModularVarieties.F.ClosedImpl X 𝓕 V} (fun V v => ⟨c.mv V v, fun V' => (n1 A X 𝓕 n).1 V V' v⟩) Z z _) y.2
  obtain ⟨γ, t, b⟩ := zInclusion n1 n c.arrGt h.1.1 y1Impl.1 ((ssImpl h.1.1).trans l)
  exact (subsetAntisymmMulMemEq c.act t (wSubsetX y1Impl.1)).superset.trans
    (inrBoundInclusion (h.2 ⟨closedCondition_2 c.act c.arrGt t y1Impl, pNeNatDegree_2 c z h.1.2 b y2⟩ b))

end PureShimura.ProjectiveEmbedding
