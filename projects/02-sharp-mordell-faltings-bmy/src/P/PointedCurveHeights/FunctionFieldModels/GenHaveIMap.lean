import P.PointedCurveHeights.FunctionFieldModels.RingHomLeIdeal2
import P.PointedCurveHeights.FunctionFieldModels.ToFunMapOne

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.Field
open GenusImpl GenusImpl.NormalForms

theorem isDedekindDomainFiniteType (c : TopIntSmulSubData) {k : Type} [Field k] {g : ℕ} {C : MvPolynomialPolynomialConstBallData k g} (hC : C.IsAdmissibleImpl)
    (hn : IsIntegrallyClosed C.ring) : IsDedekindDomain C.ring ∧ Algebra.FiniteType k C.ring := by
  let y : C.ring := ⟨C.f (2 * g + 1), Algebra.subset_adjoin ⟨_, rfl⟩⟩
  have hfin := (((c.rootIff.extensionsInProof k g C.ring).2 C hC rfl).2.2 (2 * g + 1) y
    ((c.rootIff.genusInProof k g C hC).2.1 _ (Nat.le_succ _)) (Nat.succ_pos _)).1
  have hs : Function.Surjective (Polynomial.aeval (R := k) y).rangeRestrict := AlgHom.rangeRestrict_surjective _
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hfin
  have : IsPrincipalIdealRing (Polynomial.aeval (R := k) y).range := .of_surjective _ hs
  have : Algebra.FiniteType k (Polynomial.aeval (R := k) y).range := .of_surjective _ hs
  have hft : Algebra.FiniteType k C.ring := .trans this inferInstance
  exact ⟨(isDedekindDomain_iff _ (FractionRing C.ring)).2 ⟨inferInstance, Algebra.FiniteType.isNoetherianRing k _,
    .of_isIntegral (Polynomial.aeval (R := k) y).range _, (isIntegrallyClosed_iff _).1 hn⟩, hft⟩

theorem genHaveIMap : ArithmeticCondition_188 := by
  intro c k _ _ g C hC hn L _ _ ρ
  obtain ⟨hV, -, -, hmem, -⟩ := (c.rootIff.genusInProof k g C hC).2.2.2.2.2.1 L ρ
  obtain ⟨_, _⟩ := isDedekindDomainFiniteType c hC hn
  refine iff_of_true ⟨(), by simp⟩ (((c.extensionsInProof_3 g).1 L _ hV).1.2 fun χ => ?_)
  let ι : C.ring →+* (C.map ρ).ring :=
    ((toFunMapOne ρ).comp C.ring.val.toRingHom).codRestrict _ fun y => hmem y.1 y.2
  by_cases h : ∃ u ≠ 0, χ (ι u) = 0
  · refine ringHomLeIdeal_6 ρ ι (fun a => Subtype.ext ?_) (top_le_iff.1 ?_) χ h
    · change (algebraMap k k⸨X⸩ a).map ρ = algebraMap L L⸨X⸩ (ρ a)
      rw [algebraMapEqHahnSeries, algebraMapEqHahnSeries]
      exact HahnSeries.map_single (ρ : ZeroHom k L)
    · refine (Algebra.adjoin_adjoin_coe_preimage (R := L) (s := Set.range (C.map ρ).f)).ge.trans
        (Algebra.adjoin_mono ?_)
      rintro x ⟨j, hj⟩
      exact ⟨⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩, Subtype.ext hj⟩
  · refine ringHomLeIdeal_5 c hC ρ χ fun u hu v hvImpl h0 => by_contra fun hNeInProof => h ⟨⟨u, hu⟩, ?_, ?_⟩
    · exact fun e => hNeInProof (congrArg Subtype.val e)
    · exact (congrArg χ (Subtype.ext hvImpl.symm)).trans h0

end Arithmetic.MilnorWood.Field
