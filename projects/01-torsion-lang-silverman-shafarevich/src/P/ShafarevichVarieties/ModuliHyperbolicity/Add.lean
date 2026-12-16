import P.ShafarevichVarieties.ModuliHyperbolicity.StatementEqProofType
set_option autoImplicit false

namespace SmoothHypersurfaces.Hodge
open MvPolynomial
variable {ι S : Type} [Fintype ι] [NormedAddCommGroup S] [InnerProductSpace ℂ S] {X X' Y Y' : Module.End ℂ S}
theorem subgroupInProof_7.mprInProof {e e' a a' : ι → Module.End ℂ S} (he : ∀ i, InrInlCondition_2 (e i) (e' i)) (ha : ∀ i, InrInlCondition_2 (a i) (a' i)) (c : ∀ i, Commute (e' i) (a' i)) :
    InrInlCondition_2 (∑ i, e i * a i) (∑ i, e' i * a' i) := fun u v => by
  rw [LinearMap.sum_apply, LinearMap.sum_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(c i).eq, Module.End.mul_apply, Module.End.mul_apply, he i, ha i]
theorem subgroupInProof_7.add (h : InrInlCondition_2 X X') (h' : InrInlCondition_2 Y Y') : InrInlCondition_2 (X + Y) (X' + Y') := fun u v => by
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, h u v, h' u v]
theorem subgroupInProof_7.intermediateFieldGt (h : InrInlCondition_2 X X') (h' : InrInlCondition_2 Y Y') : InrInlCondition_2 (X - Y) (X' - Y') := fun u v => by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right, h u v, h' u v]

theorem allPderivGtMap : ModelCondition → AddSubmonoidPderivCondition_2 → AddSubmonoidCondition := by
  intro l _ n S _ _ M F
  have l := l n S M
  obtain ⟨⟨a1, a2⟩, ⟨b1Impl, b2Impl, b3Impl, b4Impl⟩, c1, c2, c3Impl, ofNatCond⟩ := ModelClosedConditionCondition_2.all (ModelClosedConditionCondition_2.pderivGt l F) (D := M.D F) (D' := M.D' F) (P := M.P F) (P' := M.P' F) rfl rfl rfl rfl rfl
  exact ⟨subgroupInProof_7.intermediateFieldGt (subgroupInProof_7.mprInProof (fun i => M.aevalIff_3.adj (.inl i)) (fun i => M.eMembership (pderiv i F)) fun i => (l.em _ _).2.2.2)
      (subgroupInProof_7.mprInProof (fun i => M.aevalIff_3.adj (.inr i)) (fun i => (l.commuteInProof_20 i).symm) fun i => (l.epImpl _ _).2.2.1), b1Impl,
    subgroupInProof_7.add (subgroupInProof_7.mprInProof (fun i => M.aevalIff_3.adj (.inl i)) l.commuteInProof_20 fun i => (l.epImpl _ _).2.2.2)
      (subgroupInProof_7.mprInProof (fun i => M.aevalIff_3.adj (.inr i)) (fun i => (M.eMembership (pderiv i F)).symm) fun i => (l.em _ _).2.2.1), b2Impl, b3Impl, b4Impl, c1, c2, (add_comm _ _).trans c3Impl, ofNatCond, a2.trans a1.symm⟩
end SmoothHypersurfaces.Hodge
