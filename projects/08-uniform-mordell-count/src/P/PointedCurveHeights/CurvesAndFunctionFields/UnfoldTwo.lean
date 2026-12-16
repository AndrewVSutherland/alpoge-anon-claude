import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

open IntermediateField in
theorem leAntisymmIntermediateField {k K : Type} [Field k] [Field K] [Algebra k K] {t : K}
    (h : CoeffSubfieldCondition k t) : CoeffSubfieldCondition k t⁻¹ := by
  have e : k⟮t⁻¹⟯ = k⟮t⟯ := by
    refine le_antisymm (IntermediateField.adjoin_simple_le_iff.2
      (IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k t))) ?_
    refine IntermediateField.adjoin_simple_le_iff.2 ?_
    have := IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k t⁻¹)
    rwa [inv_inv] at this
  refine ⟨fun ha => h.1 (IsAlgebraic.inv_iff.1 ha), ?_⟩
  rw [e]
  exact h.2

open KaehlerDifferential in
theorem powIdentity_663 {k K : Type} [Field k] [Field K] [Algebra k K] {t : K} (ht : t ≠ 0)
    (s : K) : (t ^ 2 * s) • D k K t⁻¹ = -(s • D k K t) := by
  rw [Derivation.leibniz_inv, smul_smul, mul_neg, neg_smul]
  congr 2
  field_simp

open IntermediateField KaehlerDifferential Module in
theorem unfoldTwo : ArithmeticConditionCondition_75 := by
  unfold ArithmeticConditionCondition_75 PerfectFieldIsFunctionFieldCondition
  intro iSupConstZero aevalSubalgebraCoe_3 overIndep_2 hSubmoduleIdentity_62 hclosedInProof_4 conjInProof_3 k K _ _ _ _
  have two : IsFunctionFieldImpl k K → FiniteDimensional k (submoduleInProof_56 k K) ∧
      ∀ A B : Subalgebra k K, ElimCondition_2 A B →
        FiniteDimensional k (H A B) ∧ finrank k (H A B) = finrank k (submoduleInProof_56 k K) := by
    intro hF
    obtain ⟨-, ⟨t, ht⟩, hbij⟩ := iSupConstZero k K hF.1
    have httImpl : Transcendental k t := ht.1
    have ht0Impl : t ≠ 0 := fun h => httImpl (h ▸ isAlgebraic_zero)
    let f : K →ₗ[k] Ω[K⁄k] :=
      { toFun := fun s => s • D k K t
        map_add' := fun a b => add_smul a b _
        map_smul' := fun c a => by simp only [RingHom.id_apply]; exact smul_assoc c a _ }
    let e : K ≃ₗ[k] Ω[K⁄k] := LinearEquiv.ofBijective f (hbij t ht)
    let N : Submodule k K := (submoduleInProof_56 k K).comap (e : K →ₗ[k] Ω[K⁄k])
    have hmem : ∀ s, s ∈ N ↔ DetIdentityCondition k t s ∧ DetIdentityCondition k t⁻¹ (t ^ 2 * s) := by
      intro s
      rw [conjInProof_3 k K hF.1 t s ht, conjInProof_3 k K hF.1 t⁻¹ _ (leAntisymmIntermediateField ht)]
      simp only [N, e, f, Submodule.mem_comap, submoduleInProof_56, Submodule.mem_iInf,
        powIdentity_663 ht0Impl, neg_mem_iff, LinearEquiv.coe_coe, LinearEquiv.ofBijective_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      exact ⟨fun h => ⟨fun W hW _ => h W hW, fun W hW _ => h W hW⟩,
        fun h W hW => (W.mem_or_inv_mem t).elim (h.1 W hW) (h.2 W hW)⟩
    obtain ⟨φ⟩ := hclosedInProof_4 k K hF.1 t N ht hmem
    have hfin : FiniteDimensional k (H (existsCharZeroIsAlgClosed_2 k t) (existsCharZeroIsAlgClosed_2 k t⁻¹)) :=
      (hSubmoduleIdentity_62 k K hF.1 hF t httImpl).1
    let Ψ : submoduleInProof_56 k K ≃ₗ[k] Module.Dual k (H (existsCharZeroIsAlgClosed_2 k t) (existsCharZeroIsAlgClosed_2 k t⁻¹)) :=
      (e.ofSubmodules N (submoduleInProof_56 k K)
        (Submodule.map_comap_eq_of_surjective e.surjective _)).symm.trans φ
    have hreg : FiniteDimensional k (submoduleInProof_56 k K) := Ψ.symm.finiteDimensional
    have hrank : finrank k (submoduleInProof_56 k K) = finrank k (H (existsCharZeroIsAlgClosed_2 k t) (existsCharZeroIsAlgClosed_2 k t⁻¹)) :=
      Ψ.finrank_eq.trans Subspace.dual_finrank_eq
    refine ⟨hreg, fun A B hAB => ?_⟩
    obtain ⟨ψ⟩ := overIndep_2 k K hF.1 A B _ _ hAB (aevalSubalgebraCoe_3 k K hF.1 t httImpl).1
    exact ⟨ψ.symm.finiteDimensional, ψ.finrank_eq.trans hrank.symm⟩
  refine ⟨fun g => ⟨fun hg => ?_, fun hg => ?_⟩, two⟩
  · obtain ⟨⟨φ, hφ⟩, hallImpl⟩ := hg
    obtain ⟨hφt, hValueNeZero_30, logHeightLeFinrank⟩ := hallImpl φ hφ
    have hF : IsFunctionFieldImpl k K := by
      refine ⟨⟨φ, hφt, hValueNeZero_30⟩, fun x hx => ?_⟩
      by_contra hNeInProof
      push Not at hNeInProof
      refine (hallImpl x fun hx' => ?_).1 hx
      obtain ⟨c, hc⟩ := RingHom.mem_range.1 hx'
      exact hNeInProof c hc
    refine ⟨hF, ?_⟩
    obtain ⟨_, hH⟩ := (two hF).2 _ _ (aevalSubalgebraCoe_3 k K hF.1 φ hφt).1
    obtain ⟨m, hm⟩ := ((hSubmoduleIdentity_62 k K hF.1 hF φ hφt).2.and logHeightLeFinrank).exists
    exact hH.symm.trans (Nat.add_left_cancel (hm.1.trans hm.2.symm))
  · obtain ⟨hF, hr⟩ := hg
    obtain ⟨-, hAB⟩ := two hF
    obtain ⟨t, httImpl, -⟩ := hF.1
    have finrankEqProd : ∀ φ : K, φ ∉ (algebraMap k K).range → Transcendental k φ :=
      fun φ hφ ha => by
      obtain ⟨c, hc⟩ := hF.2 φ ha
      exact hφ (RingHom.mem_range.2 ⟨c, hc⟩)
    refine ⟨⟨t, fun ht => ?_⟩, fun φ hφ => ?_⟩
    · obtain ⟨c, hc⟩ := RingHom.mem_range.1 ht
      exact httImpl (by rw [← hc]; exact isAlgebraic_algebraMap c)
    · have hφt := finrankEqProd φ hφ
      refine ⟨hφt, (iSupConstZero k K hF.1).1 φ hφt, ?_⟩
      obtain ⟨_, hH⟩ := hAB _ _ (aevalSubalgebraCoe_3 k K hF.1 φ hφt).1
      filter_upwards [(hSubmoduleIdentity_62 k K hF.1 hF φ hφt).2] with m hm
      rw [← hr, ← hH]
      exact hm

end Arithmetic.SmoothCurve
