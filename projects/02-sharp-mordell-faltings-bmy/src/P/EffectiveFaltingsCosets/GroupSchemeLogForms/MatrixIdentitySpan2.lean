import P.EffectiveFaltingsCosets.GroupSchemeLogForms.Preimage

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField MvPolynomial Corollaries.LogCotangent SubgroupOfCondition_2

namespace GroupConditionCondition

theorem toMulIffOfMul {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) (a : N × AddSubgroup N)
    (P : M) : (f.symm a.1).toMul⁻¹ * P ∈ preimageImpl f a.2 ↔ f (.ofMul P) - a.1 ∈ a.2 := by
  rw [mem_preimageImpl, ofMul_mul, ofMul_inv, ofMul_toMul, map_add, map_neg, f.apply_symm_apply, neg_add_eq_sub]

theorem toAddSubgroupToAddMonoidHom {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) {Γ : Subgroup M} (hΓ : Γ.FG) :
    (Γ.toAddSubgroup.map f.toAddMonoidHom).FG := by
  obtain ⟨S, hS⟩ := (Subgroup.fg_iff_add_fg Γ).1 hΓ
  classical
  exact ⟨S.image f, by rw [Finset.coe_image, ← hS, AddMonoidHom.map_closure]; rfl⟩

end GroupConditionCondition

open GroupConditionCondition in
theorem matrixIdentitySpan : GroupConditionCondition := by
  intro valuationConditionIff aevalAevalInProof cut presentation projective K _ A X hX Γ hΓ
  obtain ⟨m, ⟨c⟩⟩ := valuationConditionIff K A
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (lamNeZero c)
  obtain ⟨n', σ, hEqInvOfMulEqOneLeftIdentity, hσ⟩ := cut K A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := mvPolynomialIffEtaleCoordinates aevalAevalInProof presentation c
  haveI : IsAlgClosure K Algebraic := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  obtain ⟨s, hs⟩ := projective K r (Fin n) (Fin n') ρ hρ ω G span closed hΛ Algebraic
    (fun i => map (algebraMap K Algebraic) (σ i)) (fun i => (hEqInvOfMulEqOneLeftIdentity i).imp fun _ h => h.map _)
    (Γ.toAddSubgroup.map f.toAddMonoidHom) (toAddSubgroupToAddMonoidHom f hΓ)
  classical
  refine ⟨s.image fun a => ((f.symm a.1).toMul, preimageImpl f a.2), fun P => ?_⟩
  have on : (f (.ofMul P)).subringInProof_3 (fun i => map (algebraMap K Algebraic) (σ i)) ↔ Set.range P.left ⊆ X := by
    rw [← subringIffEval hf hσ P]
    simp only [LogForms.Point.subringInProof_3, aeval_map_algebraMap]
  have mem : f (.ofMul P) ∈ Γ.toAddSubgroup.map f.toAddMonoidHom ↔ P ∈ Γ := by
    rw [AddSubgroup.mem_map_equiv, AddEquiv.symm_apply_apply]
    rfl
  rw [← mem, ← on, hs]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨_, Finset.mem_image_of_mem _ ha, (toMulIffOfMul f a P).2 h⟩
  · rintro ⟨_, hb, h⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨a, ha, (toMulIffOfMul f a P).1 h⟩

end AbelianSetting
