import P.EffectiveFaltingsCosets.GroupSchemeLogForms.GroupConditionCondition
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.MatrixIdentitySpan2

namespace AbelianSetting.GrpOverSpecDomainData

open CategoryTheory AlgebraicGeometry MonObj NumberField MvPolynomial Corollaries.LogCotangent
  AbelianSetting.SubgroupOfCondition_2 AbelianSetting.GroupConditionCondition

theorem matrixIdentitySpan : GroupConditionCondition := by
  intro embedsHchartIff matrixIdentity_5 K _ G X hX Γ hΓ
  obtain ⟨r, n, c, ρ, ω, H, e, hρ, span, closed, -, -, hCutEqMin⟩ := embedsHchartIff K G
  obtain ⟨n', σ, hEqInvOfMulEqOneLeftIdentity, hσ⟩ := hCutEqMin X hX
  haveI : IsAlgClosure K Algebraic := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  obtain ⟨s, hs⟩ := matrixIdentity_5 K r (Fin n) (Fin n') ρ hρ ω H span closed trivial Algebraic
    (fun i => map (algebraMap K Algebraic) (σ i)) (fun i => (hEqInvOfMulEqOneLeftIdentity i).imp fun _ h => h.map _)
    (Γ.toAddSubgroup.map e.toAddMonoidHom) (toAddSubgroupToAddMonoidHom e hΓ)
  classical
  refine ⟨s.image fun a => ((e.symm a.1).toMul, preimageImpl e a.2), fun P => ?_⟩
  have on : (e (.ofMul P)).subringInProof_3 (fun i => map (algebraMap K Algebraic) (σ i)) ↔ Set.range P.left ⊆ X := by
    rw [hσ P]
    simp only [LogForms.Point.subringInProof_3, aeval_map_algebraMap]
  have mem : e (.ofMul P) ∈ Γ.toAddSubgroup.map e.toAddMonoidHom ↔ P ∈ Γ := by
    rw [AddSubgroup.mem_map_equiv, AddEquiv.symm_apply_apply]
    rfl
  rw [← mem, ← on, hs]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨_, Finset.mem_image_of_mem _ ha, (toMulIffOfMul e a P).2 h⟩
  · rintro ⟨_, hb, h⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨a, ha, (toMulIffOfMul e a P).1 h⟩

end AbelianSetting.GrpOverSpecDomainData
