module
public import P.SmallPlaneModels.DifferentialsAndResidues.FinrankEqGenus

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V IntermediateField
open scoped WithZero

namespace FunctionFieldDifferentials

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
private theorem valuationIdentityIdentity_129 (P : valuationSubringInProof k F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.valuationIdentity (f / g) = P.valuationIdentity f - P.valuationIdentity g := by
  have hinv := P.valuationIdentityIdentity g (-1)
  rw [zpow_neg_one] at hinv
  rw [div_eq_mul_inv, P.orderIdentity_2 hf (inv_ne_zero hg)]
  linarith

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
private theorem finrankIdentity_138 {s : F} (hs : s ≠ 0) (V : Submodule k F) :
    Module.finrank k (V.map (LinearMap.mulLeft k s)) = Module.finrank k V :=
  (Submodule.equivMapOfInjective (LinearMap.mulLeft k s) (mul_right_injective₀ hs) V).finrank_eq.symm

private theorem canonicalHeightsEqZero {A B : Dv k F} {f : F} (hAB : A ≤ B + natDegreeBound k f)
    (hB : canonicalHeights_2 B = 0) : canonicalHeights_2 A = 0 := by
  have hle : canonicalHeights_2 A ≤ canonicalHeights_2 (B + natDegreeBound k f) := Submodule.finrank_mono (withZeroExpLeExpLe hAB)
  rw [canonicalHeightsIdentity_5 (submoduleSubsetSpanMem_7 f)] at hle
  omega

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
private theorem linearMapIdentity_36 {D D' : Dv k F} {s s' : F} (hs : s ∈ pImpl D')
    (hs' : s' ∈ pImpl D') (hs0 : s ≠ 0) (hs0Impl : s' ≠ 0)
    (transcendentalAlgebraMap_9 : ∀ P : valuationSubringInProof k F, P.valuationIdentity s = -D' P ∨ P.valuationIdentity s' = -D' P) :
    (pImpl D).map (LinearMap.mulLeft k s) ⊓ (pImpl D).map (LinearMap.mulLeft k s') =
      (pImpl (D - D')).map (LinearMap.mulLeft k (s * s')) := by
  apply le_antisymm
  · rintro x ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
    simp only [LinearMap.mulLeft_apply] at hab ⊢
    refine ⟨a / s', ?_, by simp only [LinearMap.mulLeft_apply]; field_simp⟩
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    have hb0Impl : b ≠ 0 := by
      rintro rfl
      simp [hs0, ha0] at hab
    have hba : a / s' = b / s := by
      rw [div_eq_div_iff hs0Impl hs0]
      linear_combination -hab
    show a / s' ∈ pImpl (D - D')
    rw [valuationIdentityIff_3 (div_ne_zero ha0 hs0Impl)]
    intro P
    rcases transcendentalAlgebraMap_9 P with h | h
    · rw [hba, valuationIdentityIdentity_129 P hb0Impl hs0, h, Finsupp.sub_apply]
      have := (valuationIdentityIff_3 hb0Impl).1 hb P
      linarith
    · rw [valuationIdentityIdentity_129 P ha0 hs0Impl, h, Finsupp.sub_apply]
      have := (valuationIdentityIff_3 ha0).1 ha P
      linarith
  · rintro x ⟨c, hc, rfl⟩
    have hD : D' + (D - D') = D := add_sub_cancel D' D
    refine ⟨⟨s' * c, hD ▸ mulMemAdd_2 hs' hc, ?_⟩, ⟨s * c, hD ▸ mulMemAdd_2 hs hc, ?_⟩⟩ <;>
      simp only [LinearMap.mulLeft_apply] <;> ring

theorem addEqLinearMap {W D D' : Dv k F} (hW : BaseBaseIsAlgebraicYData W) {s s' : F} (hs : s ∈ pImpl D') (hs' : s' ∈ pImpl D')
    (hs0 : s ≠ 0) (hs0Impl : s' ≠ 0) (transcendentalAlgebraMap_9 : ∀ P : valuationSubringInProof k F, P.valuationIdentity s = -D' P ∨ P.valuationIdentity s' = -D' P)
    (hvan : canonicalHeights_2 (W - D + D') = 0) :
    pImpl (D + D') = (pImpl D).map (LinearMap.mulLeft k s) ⊔ (pImpl D).map (LinearMap.mulLeft k s') := by
  have hE : 0 ≤ natDegreeBound k s + D' := (addIff_4 hs0).1 hs
  have hWD : canonicalHeights_2 (W - D) = 0 := canonicalHeightsEqZero (f := s) (B := W - D + D') (by
    rw [Finsupp.le_def] at hE ⊢
    intro P
    have := hE P
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
      Finsupp.coe_zero, Pi.zero_apply] at this ⊢
    linarith) hvan
  have hCanonicalHeightsEqAdd : canonicalHeights_2 (W - (D + D')) = 0 := canonicalHeightsEqZero (f := s * s) (B := W - D + D') (by
    rw [mulEqEval hs0 hs0]
    rw [Finsupp.le_def] at hE ⊢
    intro P
    have := hE P
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
      Finsupp.coe_zero, Pi.zero_apply] at this ⊢
    linarith) hvan
  have r1 := hW (D + D')
  have r2 := hW D
  have addBound := hW (D - D')
  rw [show W - (D - D') = W - D + D' by abel, hvan] at addBound
  rw [hCanonicalHeightsEqAdd] at r1
  rw [hWD] at r2
  rw [map_add] at r1
  rw [map_sub] at addBound
  have hinf := Submodule.finrank_sup_add_finrank_inf_eq ((pImpl D).map (LinearMap.mulLeft k s))
    ((pImpl D).map (LinearMap.mulLeft k s'))
  rw [linearMapIdentity_36 hs hs' hs0 hs0Impl transcendentalAlgebraMap_9, finrankIdentity_138 (mul_ne_zero hs0 hs0Impl),
    finrankIdentity_138 hs0, finrankIdentity_138 hs0Impl] at hinf
  have hle : (pImpl D).map (LinearMap.mulLeft k s) ⊔ (pImpl D).map (LinearMap.mulLeft k s') ≤
      pImpl (D + D') := by
    refine sup_le (Submodule.map_le_iff_le_comap.2 fun a ha => ?_)
      (Submodule.map_le_iff_le_comap.2 fun a ha => ?_) <;>
    · rw [Submodule.mem_comap, LinearMap.mulLeft_apply, add_comm]
      exact mulMemAdd_2 (by assumption) ha
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  change _ = canonicalHeights_2 (D + D')
  change _ + canonicalHeights_2 (D - D') = canonicalHeights_2 D + canonicalHeights_2 D at hinf
  omega
end FunctionFieldDifferentials
