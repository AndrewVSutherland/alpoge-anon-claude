import P.FunctionFieldValuations.UltraproductFunctionFields.BoundedDegree
import P.FunctionFieldValuations.UltraproductFunctionFields.UltrafilterFunctionField

noncomputable section
namespace Arithmetic.FunctionFieldValuations.SubringMapsCondition
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open SmoothCurve SmoothCurve.NodalFamilyLemmas SmoothCurve.FamilyHeightBounds

open FunctionFieldEqInvOfMulEqOneRightTheory in
theorem existsEtaleChartLoc (h : ValuationData_4) : SubringMapsCondition.DegSubSummableDegData := by
  classical
  intro Φ y hy
  obtain ⟨χ, hχ⟩ := Φ.exists_etaleChart y
  obtain ⟨u, hu⟩ := ((locInProof_2.restrictInProof_15 _).2.2 χ y hχ).1 hy
  obtain ⟨N, hN⟩ := locInProof_2.restrictInProof_9 _ _ χ.δ χ.functionFieldInProof_3 u
  refine ⟨_, χ.ι u, N, hu, fun K L _ _ _ _ d S hq => ?_⟩
  have mU := Φ.X.basicOpen_le _ hq
  obtain ⟨t, ρ, -, r1, r2, addBound⟩ := subsingletonElimInProof_5 locInProof_2 _ χ.tocardCharZero _ _ _ _ S.base mU
  have un : IsUnitAt (comapAlgebraMap S.q) (χ.ι (χ.δ u)) := ((locInProof_2.restrictInProof_2 _).2.2 _ χ.mem _ _ mU).2.2 hq
  have ne := (evalIff_8 (r1 _)).2 un
  refine ⟨ρ u, r1 u, ?_, fun top => hN K L t ρ ⟨r2, addBound.trans top⟩ ne, ?_⟩
  · obtain ⟨γ, hγ⟩ := h.generalPosition_3 K L Φ d S
    obtain ⟨g0Impl, -, g2, -⟩ := hγ _ specializes_rfl
    have isUnitMemMaximalIdeal := ((filterUpwardsMemNhds locInProof_2 Φ.toPointedFamily).2.2 _).2.2 S.off
    have valuationIdentity_15 := valuationIdentity_14 (valuationIdentity_14 un (χ.unit _ mU)) isUnitMemMaximalIdeal
    obtain ⟨e', he⟩ := ex valuationIdentity_15.2.1
    have c0 := (locInProof_2.restrictInProof_4 Φ.toNodalFamily (comapAlgebraMap S.q)).1
    have := g2 _ _ _ _ ((χ.slope u).trans (congrArg (· • Φ.θ) (by
      have := isUnitMemMaximalIdeal.1
      simp only [PointedFamily.valuationBound_8]
      field_simp))) (r1 u) he
    intro z
    rw [z, zero_pow Φ.pos.ne'] at this
    exact pow_ne_zero _ (mul_ne_zero ((evalIff_8 he).2 valuationIdentity_15) g0Impl) this.symm
  · obtain ⟨n, P, -⟩ := χ.functionFieldInProof_3
    refine ⟨Finset.univ.image (ρ ∘ P.val), (subset_adjoin K _).trans (addBound.ge.trans (adjoin_le_iff.2 ?_)), ?_⟩
    · rintro _ ⟨b, rfl⟩
      obtain ⟨p, rfl⟩ := P.aeval_val_surjective b
      induction p using MvPolynomial.induction_on with
      | C a =>
        rw [MvPolynomial.aeval_C, show ρ (algebraMap _ _ a) = _ from RingHom.congr_fun r2 a]
        exact IntermediateField.algebraMap_mem _ _
      | add p p' a b => rw [map_add, map_add]; exact add_mem a b
      | mul_X p i a =>
        rw [map_mul, map_mul, MvPolynomial.aeval_X]
        exact mul_mem a (subset_adjoin K _ (by simp))
    · let M := adjoin K (Set.range ρ)
      let ρ' : χ.B →+* M := ρ.codRestrict M fun b => subset_adjoin K _ ⟨b, rfl⟩
      have fin := (hN K M t ρ' ⟨RingHom.ext fun a => Subtype.ext (RingHom.congr_fun r2 a), lift_injective M (by
        rw [lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]; rfl)⟩ fun z => ne (congrArg Subtype.val z)).1
      have e0 : K⟮ρ' u⟯.map M.val = K⟮ρ u⟯ := by rw [adjoin_map]; simp [ρ']
      intro z hz
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      exact (Algebra.IsAlgebraic.isAlgebraic (R := K⟮ρ' u⟯) (ρ' (P.val i))).ringHom_of_comp_eq
        ((K⟮ρ' u⟯.equivMap M.val).trans (equivOfEq e0)).toRingEquiv.toRingHom M.val.toRingHom (RingHom.injective _) rfl

end Arithmetic.FunctionFieldValuations.SubringMapsCondition
