import P.EffectiveAbelianVarieties.AlgebraicTorsionValues.AckCondition
import P.EffectiveAbelianVarieties.AlgebraicTorsionValues.StatementEqProofType
import P.EffectiveAbelianVarieties.AlgebraicTorsionValues.ResidualByPow
set_option autoImplicit false

theorem CanonicalHeights.P.existsAddSubgroup (prodIdentity_2 : CanonicalHeights.UpdateFielCondition) (hul : CanonicalHeights.AddSubgroupSubmoduleCondition_2) (sub : CanonicalHeights.GeneralTypeIsAlgebraicCondition) (proveClosedDistanceConstraints : CanonicalHeights.ValuationSubringCondition_2) (matrixInProof_26 : CanonicalHeights.MatrixLogAddSubgroupCondition) : CanonicalHeights.AddSubgroupMatrixCondition_2 := by
  intro g I G _ _ e Λ u H ϑ x f L s g' Λ' u' H' sumSubtypeAddSumSubtype Γ isUnitComap f' den mulLeCast
  obtain ⟨Λ₂, lamSubmodule, H₂, bs, subIsSymm, hp⟩ := prodIdentity_2 g I G e Λ u H ϑ x f g' I G e Λ' u' H' sumSubtypeAddSumSubtype _ f' rfl
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : AddSubgroup (G × G), (Δ : Set (G × G)) = CanonicalHeights.ringHomEqSupport Γ 0 := ⟨Γ.map ((AddMonoidHom.id G).prod (AddMonoidHom.id G)),
    congrArg (· '' (Γ : Set G)) (funext fun a => congrArg (Prod.mk a) (add_zero a).symm)⟩
  have m : ∀ a ∈ Γ, (a, a) ∈ Δ := fun a q => hΔ.ge ⟨a, q, congrArg (Prod.mk a) (add_zero a)⟩
  obtain ⟨U, n, n0, rtImpl, hU⟩ := hul _ _ e Λ₂ lamSubmodule bs _ H₂ _ Δ subIsSymm
  obtain ⟨L', toExtInProof_23⟩ := (matrixInProof_26 I G x L s isUnitComap).1
  obtain ⟨Y, hY⟩ := (proveClosedDistanceConstraints _ _ _ L' toExtInProof_23).1 Δ
  obtain ⟨b, hb⟩ := CanonicalHeights.P.submoduleInProof_4.linearIndependentMemSubmodule Λ f.base.weierstrassPIdentity.1 f.base.weierstrassPIdentity.2
  obtain ⟨b', hb'⟩ := CanonicalHeights.P.submoduleInProof_4.linearIndependentMemSubmodule Λ' f'.base.weierstrassPIdentity.1 f'.base.weierstrassPIdentity.2
  exact CanonicalHeights.P.ExistsEqGraphSubDefTheory.evalDistinctEqComapSubmodule b hb b' hb' f.base.gEqInl f'.base.gEqInl f.base.ker.1 f'.base.ker f'.base.tor hp Γ Y (fun a q => hY.ge fun _ _ h => h _ (m a q))
    (fun c q => mulLeCast c ((congrArg (CanonicalHeights.isAlgClosedIsLocalRing (CanonicalHeights.matrixLog x s)) hΔ).le (hY.le q))) U n0 rtImpl (fun z p q v => hY.ge ((hU z p q).1 v)) (fun z a q v => (hU z _ v).2 (m a q))
    fun V r d => sub g G e Λ u f.base I H ϑ x V n f.aevalMemSubmodule_2 f.ne f.val f.inj n0 r fun c j p h => den c j p fun a q => h a (d a q)
