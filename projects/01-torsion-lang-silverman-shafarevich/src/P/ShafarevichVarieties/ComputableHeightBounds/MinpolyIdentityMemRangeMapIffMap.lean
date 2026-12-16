import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData

set_option autoImplicit false

noncomputable section

open MvPolynomial IsLocalRing

namespace ProjectiveVarieties.E

theorem minpolyIdentityMemRangeMapIffMap : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → CharZeroValuationSubringCondition_14 → DetCondition_7 → ProjectiveVarietiesCondition_17 := by
  rintro evalEqPow - psImpl ⟨c, cc, st⟩
  refine ⟨c, cc, fun σ s N n d a b L _ _ F l a0 aMemIntermediateField => ⟨(st σ).1, fun O subIffIdeal ⟨pr, minpolyIdentity⟩ => ?_⟩⟩
  have hq := (st σ).2 s N n d a b
  generalize c σ = q at hq subIffIdeal
  obtain ⟨F₀, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := O.subtype) (x := F)).2 fun x hx => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 (Finset.mem_coe.1 hx)
    exact ⟨⟨_, pr.1 α⟩, rfl⟩
  have e : (colLeSpan d (map O.subtype F₀)).comap (map O.subtype) = inrBound (gen (valueEqZero_11 d F₀)) := Ideal.ext fun f => by
    rw [minpolyIdentity.cut, show {g | g ∈ (colLeSpan d (map O.subtype F₀)).comap (map O.subtype) ∧ g.IsHomogeneous d} =
      (Submodule.span O (Set.range (valueEqZero_11 d F₀)) : Set (AddSubmonoidSubmoduleCarrier N O)) from Set.ext fun g => (psImpl s N n d a b L O F₀ aMemIntermediateField pr g).symm,
      show Ideal.span (Submodule.span O (Set.range (valueEqZero_11 d F₀)) : Set (AddSubmonoidSubmoduleCarrier N O)) = gen (valueEqZero_11 d F₀) from
        Submodule.span_span_of_tower O (AddSubmonoidSubmoduleCarrier N O) _]
    rfl
  rw [e] at minpolyIdentity
  have un : ∀ y : O, O.valuation (y : L) = 1 → residue O y ≠ 0 := fun y h =>
    (residue_ne_zero_iff_isUnit y).2 ((O.valuation_eq_one_iff y).2 h)
  have mp := (evalEqPow.aevalInProof s N O F₀).2.2.2.2.2.1 _ (residue O)
  refine ⟨F₀, rfl, fun k _ φ x o => ?_, ?_⟩
  · obtain ⟨r, γ, hc⟩ := minpolyIdentity.canonical
    obtain ⟨w, c, w1Impl, w2Impl, -⟩ := (((evalEqPow.sat N O _).2.2.2.2.2.1 n a b r γ).1 hc).2 k φ x o.1 o.2
    exact ((((evalEqPow.gen N O _ _).1 k φ x).2 o).2 n w ⟨w1Impl, w2Impl⟩).2.1
  · have e2 : inrBound ((inrBound (gen (valueEqZero_11 d F₀))).map (map (residue O))) = colLeSpan d (map (residue O) F₀) := by
      obtain ⟨t, -, ht⟩ := (evalEqPow.valueEqZero_11 s N d).1
      rw [colLeSpan, show valueEqZero_11 d (map (residue O) F₀) = toAffinePoint (residue O) (valueEqZero_11 d F₀) from _root_.funext fun β => MvPolynomial.ext _ _ fun α => by
        rw [ht, toAffinePoint, coeff_map, coeff_map, ht], ((evalEqPow.gen N O _ _).2.2.2 _ (residue O)).1]
      exact le_antisymm (((evalEqPow.sat N _ _).2.2.1 _ ((evalEqPow.sat N O _).2.2.2.2.2.2 _ (residue O)).1).trans (evalEqPow.sat N _ _).2.1.le)
        ((evalEqPow.sat N _ _).2.2.1 _ (Ideal.map_mono (evalEqPow.sat N O _).1))
    obtain ⟨I, hI⟩ := hq (ResidueField O) (map (residue O) F₀) (by omega)
      (map_natCast (residue O) q ▸ un q ((congrArg O.valuation (map_natCast O.subtype q)).trans subIffIdeal)) a0 aMemIntermediateField.pos
      (mp.2.2.2.2 d ((support_map_of_injective F₀ O.subtype_injective).ge.trans aMemIntermediateField.valueEqZero_17)) (fun z => by
        obtain ⟨α, h⟩ := pr.2
        rw [coeff_map] at h
        refine un _ h ((coeff_map _ _ _).symm.trans ?_)
        rw [z]
        rfl)
      (e2 ▸ ((evalEqPow.sat N O _).2.2.2.2.2.2 _ (residue O)).2.2.2.2 n d a b minpolyIdentity)
    rw [mp.2.2.1] at hI
    exact ⟨I, (residue_ne_zero_iff_isUnit _).1 fun z => hI ((RingHom.map_det _ _).symm.trans z)⟩

end ProjectiveVarieties.E
