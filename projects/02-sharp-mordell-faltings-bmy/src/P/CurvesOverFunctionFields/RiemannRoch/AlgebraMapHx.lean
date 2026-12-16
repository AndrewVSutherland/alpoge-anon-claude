import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

namespace FinrankEqOfEquivEquivEquivMapTheory

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

omit [IrreducibleSubmoduleCondition k F] in
private theorem maxIdentity_68 (D : EqnLocallyOpensToBaseData k F) (T : Finset (PlaceImpl k F))
    (hT : ∀ Q, D Q < 0 → Q ∈ T) : D.sumMax = ∑ Q ∈ T, max 0 (-D Q) := by
  unfold EqnLocallyOpensToBaseData.sumMax Finsupp.sum
  rw [← Finset.sum_filter_of_ne (p := fun Q => D Q < 0) (fun Q _ h => by
      by_contra h'; exact h (max_eq_left (by omega))),
    ← Finset.sum_filter_of_ne (s := T) (p := fun Q => D Q < 0) (fun Q _ h => by
      by_contra h'; exact h (max_eq_left (by omega)))]
  congr 1
  ext Q
  simp only [Finset.mem_filter, Finsupp.mem_support_iff]
  exact ⟨fun h => ⟨hT Q h.2, h.2⟩, fun h => ⟨by omega, h.2⟩⟩

omit [IrreducibleSubmoduleCondition k F] in
private theorem tNeZero_4 {t : F} (ht : ∀ c : k, t ≠ algebraMap k F c) : t ≠ 0 := by
  simpa using ht 0

private theorem algebraMapDistinct_21 (hX : AlgebraMapPlaceCondition_2) (hM : PlaceValuationIdentityCondition_2) {t : F}
    (ht : ∀ c : k, t ≠ algebraMap k F c) (P : PlaceImpl k F) :
    ∃ P' : PlaceImpl k F, ∃ s : F, P' ≠ P ∧ (∀ c : k, s ≠ algebraMap k F c) ∧ 0 < P'.valuationIdentity s := by
  obtain ⟨P₁, h₁⟩ := hX k F t ht
  by_cases hP : P₁ = P
  · have hti : ∀ c : k, t⁻¹ ≠ algebraMap k F c := by
      intro c hc
      apply ht c⁻¹
      rw [map_inv₀, ← hc, inv_inv]
    obtain ⟨P₂, h₂⟩ := hX k F t⁻¹ hti
    refine ⟨P₂, t⁻¹, ?_, hti, h₂⟩
    rintro rfl
    subst hP
    rw [P₁.orderIdentity hM (tNeZero_4 ht)] at h₂
    omega
  · exact ⟨P₁, t, hP, ht, h₁⟩

private theorem existsAlgebraMapValuationIdentity (hS : PlaceCondition_6) (hN : PlaceAlgebraMapCondition_2) (hX : AlgebraMapPlaceCondition_2)
    (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) (P : PlaceImpl k F) :
    ∃ x : F, (∀ c : k, x ≠ algebraMap k F c) ∧ P.valuationIdentity x < 0 ∧
      ∀ P' : PlaceImpl k F, P' ≠ P → P'.oneLeFinrank 0 x := by
  obtain ⟨t, ht, -⟩ := IrreducibleSubmoduleCondition.heightOneSpectrumEqAsIdeal (k := k) (F := F)
  have htc : ∀ c : k, t ≠ algebraMap k F c := fun c h => ht (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨P', s, hP', hscImpl, hs⟩ := algebraMapDistinct_21 hX hM htc P
  have hs0 := tNeZero_4 hscImpl
  obtain ⟨f, hf₁, hf₂⟩ := hS k F {P'} P (fun _ => s) (fun _ => P'.valuationIdentity s + 1)
    (by simpa using hP'.symm)
  have hfsImpl : P'.oneLeFinrank (P'.valuationIdentity s + 1) (f - s) := hf₁ P' (Finset.mem_singleton_self P')
  have hfm : P'.oneLeFinrank (P'.valuationIdentity s) f := by
    have := hA k F P' (P'.valuationIdentity s) (f - s) s (P'.leTransInProof (by omega) hfsImpl) (Or.inr le_rfl)
    simpa using this
  have hfc : ∀ c : k, f ≠ algebraMap k F c := by
    intro c hc
    have hc0 : c = 0 := P'.cEqZero_2 hC (hc ▸ P'.leTransInProof (by omega) hfm)
    subst hc0
    rw [map_zero] at hc
    rw [hc, zero_sub] at hfsImpl
    have := P'.unfoldMapNeg hM hfsImpl
    rw [neg_neg, P'.valuationIdentityIff hs0] at this
    omega
  have hreg : ∀ Q : PlaceImpl k F, Q ≠ P → Q.oneLeFinrank 0 f := by
    intro Q hQ
    by_cases hQ' : Q = P'
    · subst hQ'
      exact Q.leTransInProof (by omega) hfm
    · exact hf₂ Q (by simpa using hQ') hQ
  refine ⟨f, hfc, ?_, hreg⟩
  by_contra hlt
  obtain ⟨c, hc⟩ := hN k F f fun Q => by
    by_cases hQ : Q = P
    · subst hQ
      exact Or.inr (by omega)
    · exact hreg Q hQ
  exact hfc c hc

omit [IrreducibleSubmoduleCondition k F] in
private theorem finrankIdentity_85 {E : Type} [Field E] [Algebra k E] [Algebra F E]
    [IsScalarTower k F E] (x : F) :
    Module.finrank (IntermediateField.adjoin k {algebraMap F E x}) E =
      Module.finrank F E * Module.finrank (IntermediateField.adjoin k {x}) F := by
  set K := IntermediateField.adjoin k {x}
  let f := IsScalarTower.toAlgHom k F E
  have hL : K.map f = IntermediateField.adjoin k {algebraMap F E x} := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  rw [← hL]
  rw [← Algebra.finrank_eq_of_equiv_equiv (IntermediateField.equivMap K f).toRingEquiv
    (RingEquiv.refl E) (by ext; rfl), ← Module.finrank_mul_finrank K F E, mul_comm]

end FinrankEqOfEquivEquivEquivMapTheory

open FinrankEqOfEquivEquivEquivMapTheory in
theorem algebraMapHx : PlaceConditionCondition_32 := by
  intro hR hD hS hZImpl hN hX hM hA hC naturalInProof_41 k F E _ _ _ _ _ _ _ _ _ _ P
  obtain ⟨x, hxc, hxP, hxr⟩ := existsAlgebraMapValuationIdentity hS hN hX hM hA hC P
  have hx0 := tNeZero_4 hxc
  set x' := algebraMap F E x with hx'
  have valuationAlgebraMap_8 : ∀ c : k, x' ≠ algebraMap k E c := by
    intro c h
    apply hxc c
    apply (algebraMap F E).injective
    rw [← hx', h, IsScalarTower.algebraMap_apply k F E]
  have hMulNeZeroDistinct := tNeZero_4 valuationAlgebraMap_8
  have hkeyImpl : ∀ Q : PlaceImpl k E, Q.finitePlaceEqFinrank F = P ↔ Q.valuationIdentity x' < 0 := by
    intro Q
    constructor
    · intro hQ
      have hxR : x ∉ P.R := by
        rw [naturalInProof_41 k F P x, P.valuationIdentityIff hx0]
        omega
      have hHxIdentity : x' ∉ Q.R := by
        intro h
        apply hxR
        rw [← hQ]
        exact ValuationSubring.mem_comap.mpr h
      rw [naturalInProof_41 k E Q x', Q.valuationIdentityIff hMulNeZeroDistinct] at hHxIdentity
      omega
    · intro hQ
      rw [hR k F E Q x hx0] at hQ
      by_contra hNeInProof
      have h1 := ((Q.finitePlaceEqFinrank F).valuationIdentityIff hx0).mp (hxr _ hNeInProof)
      have h2 : (0 : ℤ) ≤ (Q.hasDerivAtEqEta F : ℤ) * (Q.finitePlaceEqFinrank F).valuationIdentity x := by positivity
      omega
  have hfin : {Q : PlaceImpl k E | Q.valuationIdentity x' < 0}.Finite :=
    (hZImpl k E x' hMulNeZeroDistinct).subset fun Q hQ => ne_of_lt hQ
  refine ⟨hfin.toFinset, fun Q => by simp [hkeyImpl], ?_⟩
  obtain ⟨-, hNatDegreeIdentity_3⟩ := hD k F x hxc
  obtain ⟨-, hSupportIdentity_2⟩ := hD k E x' valuationAlgebraMap_8
  have hpF : (evalLePow k x).sumMax = -P.valuationIdentity x := by
    rw [maxIdentity_68 _ {P} fun Q hQ => ?_]
    · rw [Finset.sum_singleton, valuationIdentityIdentity_4 hZImpl hx0]
      omega
    · rw [valuationIdentityIdentity_4 hZImpl hx0] at hQ
      by_contra hNeInProof
      have := (Q.valuationIdentityIff hx0).mp (hxr Q (by simpa using hNeInProof))
      omega
  have hFinrankEqBy : (evalLePow k x').sumMax = (∑ Q ∈ hfin.toFinset, (Q.hasDerivAtEqEta F : ℤ)) * -P.valuationIdentity x := by
    rw [maxIdentity_68 _ hfin.toFinset fun Q hQ => by
      rw [valuationIdentityIdentity_4 hZImpl hMulNeZeroDistinct] at hQ; simpa using hQ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    have hQ' : Q.valuationIdentity x' < 0 := by simpa using hQ
    have hb : Q.finitePlaceEqFinrank F = P := (hkeyImpl Q).mpr hQ'
    have h := hR k F E Q x hx0
    rw [hb, ← hx'] at h
    rw [valuationIdentityIdentity_4 hZImpl hMulNeZeroDistinct, h]
    rw [h] at hQ'
    rw [max_eq_right (by linarith)]
    ring
  have hm : (0 : ℤ) < -P.valuationIdentity x := by omega
  have h := hFinrankEqBy
  have hfr := finrankIdentity_85 (k := k) (E := E) x
  rw [← hx'] at hfr
  rw [hSupportIdentity_2, hfr, Nat.cast_mul, ← hNatDegreeIdentity_3, hpF] at h
  have key : ((∑ Q ∈ hfin.toFinset, Q.hasDerivAtEqEta F : ℕ) : ℤ) = (Module.finrank F E : ℤ) := by
    push_cast
    exact (mul_right_cancel₀ hm.ne' h).symm
  exact_mod_cast key

end Arithmetic.FunctionFieldCurves
