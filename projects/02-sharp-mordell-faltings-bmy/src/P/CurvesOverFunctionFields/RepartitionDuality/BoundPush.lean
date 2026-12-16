import P.CurvesOverFunctionFields.RepartitionDuality.ArithmeticPointsCondition

noncomputable section

namespace Arithmetic.FunctionFieldCurves.PointsImpl.LiftAlgEquivTransFaithfulSMulTheory

open Module IntermediateField

theorem algebraMapEqY_2 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] [IsAlgClosed L] {y : Ω}
    (hy : IsAlgebraic L y) : ∃ a : L, algebraMap L Ω a = y :=
  minpoly.mem_range_of_degree_eq_one (A := L) (x := y)
    (IsAlgClosed.degree_eq_one_of_irreducible L (minpoly.irreducible hy.isIntegral))

theorem finrankIdentity_114 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (t : Ω)
    (N : IntermediateField L⟮t⟯ Ω) (ht : t ∈ N.restrictScalars L) :
    finrank L⟮(⟨t, ht⟩ : N.restrictScalars L)⟯ (N.restrictScalars L) = finrank L⟮t⟯ N := by
  let i : L⟮(⟨t, ht⟩ : N.restrictScalars L)⟯ ≃+* L⟮t⟯ :=
    ((liftAlgEquiv _).trans (equivOfEq (lift_adjoin_simple L (N.restrictScalars L) ⟨t, ht⟩))).toRingEquiv
  let j : N.restrictScalars L ≃+* N :=
    { toFun := fun x => ⟨x.1, (mem_restrictScalars L).1 x.2⟩
      invFun := fun x => ⟨x.1, (mem_restrictScalars L).2 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact Algebra.finrank_eq_of_equiv_equiv i j (by ext; rfl)

end Arithmetic.FunctionFieldCurves.PointsImpl.LiftAlgEquivTransFaithfulSMulTheory

namespace Arithmetic.FunctionFieldCurves.PointsImpl

open Module IntermediateField LiftAlgEquivTransFaithfulSMulTheory

theorem boundPush : CombConditionCondition_2 := by
  intro evalEqPow bound boundPush_2 push lamEqResidue form cardBound g hg Ω F _ _ _ _ hG n K _ _ hK L Ω' _ _ _ _ _ _ t hb N φ hφ
    ⟨x, hx⟩
  obtain ⟨i, p, hip, hgen, -⟩ := hK
  by_cases hM : ∃ μ, Transcendental L (φ (i μ))
  · exact bound g Ω F hG L Ω' t hb N (φ.comp i) (fun μ => hφ _) hM
  have := N.2
  have := hb.isAlgClosedInProof_2
  have := hb.char
  have := hG.aevalEqAlgebraMap
  have := hG.alg
  have hA : ∀ y : K, ¬Transcendental L (φ y) → ∃ a : L, algebraMap L Ω' a = φ y := fun y h =>
    algebraMapEqY_2 (not_not.1 h)
  have hM' : ∀ μ, ∃ a : L, algebraMap L Ω' a = φ (i μ) := fun μ => hA _ fun h => hM ⟨μ, h⟩
  let ρ : L ≃+* (algebraMap L Ω').range := RingEquiv.ofBijective (algebraMap L Ω').rangeRestrict
    ⟨fun a b h => (algebraMap L Ω').injective (congrArg Subtype.val h), (algebraMap L Ω').rangeRestrict_surjective⟩
  let ψ : logBound_13 Ω F →+* L :=
    ρ.symm.toRingHom.comp ((φ.toRingHom.comp i.toRingHom).codRestrict _ fun μ => RingHom.mem_range.2 (hM' μ))
  have hψ : ∀ μ, algebraMap L Ω' (ψ μ) = φ (i μ) := fun μ =>
    congrArg Subtype.val (ρ.apply_symm_apply ⟨φ (i μ), RingHom.mem_range.2 (hM' μ)⟩)
  let _ : Algebra (logBound_13 Ω F) L := ψ.toAlgebra
  have : FaithfulSMul (logBound_13 Ω F) L := (faithfulSMul_iff_algebraMap_injective _ _).2 ψ.injective
  have : IsTorsionFree (logBound_13 Ω F) L := Module.IsTorsionFree.trans_faithfulSMul (logBound_13 Ω F) L L
  let e₀ : Ω →ₐ[logBound_13 Ω F] L := IsAlgClosed.lift
  have he₀ : ∀ μ : logBound_13 Ω F, e₀ μ.1 = ψ μ := e₀.commutes
  let e : Ω →ₐ[ℂ] L := { e₀.toRingHom with
    commutes' := fun c => (he₀ (algebraMap ℂ _ c)).trans ((algebraMap L Ω').injective (by
      rw [hψ, i.commutes, φ.commutes, ← IsScalarTower.algebraMap_apply])) }
  have he : ∀ μ : logBound_13 Ω F, algebraMap L Ω' (e μ.1) = φ (i μ) := fun μ => by
    rw [show e μ.1 = ψ μ from he₀ μ, hψ]
  have hp : ∃ l f, Transcendental L (φ (p l f)) := by
    by_contra hc
    push Not at hc
    apply hx
    have hle : (⊤ : IntermediateField ℂ K).map φ ≤ (⊥ : IntermediateField L Ω').restrictScalars ℂ := by
      rw [← hgen, adjoin_map, adjoin_le_iff]
      rintro _ ⟨y, hy, rfl⟩
      rw [SetLike.mem_coe, mem_restrictScalars ℂ, mem_bot]
      rcases hy with ⟨μ, rfl⟩ | hy
      · exact hM' μ
      · obtain ⟨l, f, rfl⟩ := Set.mem_iUnion.1 hy
        exact hA _ (hc l f)
    obtain ⟨a, ha⟩ := mem_bot.1 ((mem_restrictScalars ℂ).1 (hle ((mem_map _).2 ⟨x, mem_top, rfl⟩)))
    rw [← ha]
    exact isAlgebraic_algebraMap a
  obtain ⟨l, f, hf⟩ := hp
  obtain ⟨j, hjc, hjpImpl⟩ := cardBound g hg Ω F hG Ω' ((algebraMap L Ω').comp e.toRingHom) (φ.toRingHom.comp (p l))
    fun c f' hf' => by
      have hc : c ∈ logBound_13 Ω F := ((form g hg Ω F hG).1 c).1 (hf' ▸ f'.2)
      show φ (p l f') = algebraMap L Ω' (e c)
      rw [hip l ⟨c, hc⟩ f' hf']
      exact (he ⟨c, hc⟩).symm
  have hL : ∀ a : L, algebraMap L Ω' a ∈ N.1 := fun a => N.1.algebraMap_mem ⟨algebraMap L Ω' a, L⟮t⟯.algebraMap_mem a⟩
  have hAddLeN : ∀ y : F, j y ∈ N.1 := by
    intro y
    have hy : y ∈ Submodule.span Ω (existsMvPolynomialAeval_3 Ω F : Set F) := by rw [(form g hg Ω F hG).2.1]; trivial
    induction hy using Submodule.span_induction with
    | mem y hy => rw [hjpImpl ⟨y, hy⟩]; exact hφ _
    | zero => rw [map_zero]; exact N.1.zero_mem
    | add a b _ _ ha hb => rw [map_add]; exact N.1.add_mem ha hb
    | smul c a _ ha => rw [Algebra.smul_def, map_mul, hjc]; exact N.1.mul_mem (hL (e c)) ha
  let N' : IntermediateField L Ω' := N.1.restrictScalars L
  let F' : IntermediateField L Ω' := adjoin L (Set.range j)
  have linkInProof_3 : F' ≤ N' := adjoin_le_iff.2 (by rintro _ ⟨y, rfl⟩; exact (mem_restrictScalars L).2 (hAddLeN y))
  let j' : F →+* F' := j.codRestrict F' fun y => subset_adjoin L _ ⟨y, rfl⟩
  have fIdentity : AlgebraMapSubmoduleCondition e.toRingHom j' := by
    refine ⟨fun c => Subtype.ext (hjc c), ?_, ⟨f.1, ?_⟩⟩
    · apply lift_injective F'
      rw [lift_adjoin, lift_top, ← Set.range_comp]
      rfl
    · refine (transcendental_algebraMap_iff (algebraMap F' Ω').injective).1 ?_
      rw [show algebraMap F' Ω' (j' f.1) = φ (p l f) from hjpImpl f]
      exact hf
  obtain ⟨hPolynomialMembership, hsmoothInProof, -⟩ := evalEqPow.ext.1 Ω F L F' e.toRingHom j' fIdentity
  have ht : t ∈ N' := (mem_restrictScalars L).2 (N.1.algebraMap_mem ⟨t, mem_adjoin_simple_self L t⟩)
  have hrank : finrank L⟮(⟨t, ht⟩ : N')⟯ N' = finrank L⟮t⟯ N.1 := finrankIdentity_114 t N.1 ht
  have htrImpl : Transcendental L (⟨t, ht⟩ : N') :=
    (transcendental_algebraMap_iff (algebraMap N' Ω').injective).1 hb.trans
  have hNBound_5 : IrreducibleSubmoduleCondition L N' :=
    ⟨hb.isAlgClosedInProof_2, hb.char, ⟨⟨t, ht⟩, htrImpl, Module.finite_of_finrank_pos (hrank ▸ finrank_pos)⟩⟩
  obtain ⟨X, hX⟩ := push L F' N' (inclusion linkInProof_3) ⟨t, ht⟩ htrImpl
  have hFIdentityIdentity_3 := boundPush_2 L F' X (lamEqResidue g hg Ω F hG L F' e j' fIdentity X)
  rw [hsmoothInProof, hG.genusIdentity] at hFIdentityIdentity_3
  calc g ≤ 2 * finrank L⟮t⟯ N.1 := by omega
    _ ≤ 10 ^ 30 * finrank L⟮t⟯ N.1 := Nat.mul_le_mul_right _ (by norm_num)

end Arithmetic.FunctionFieldCurves.PointsImpl
