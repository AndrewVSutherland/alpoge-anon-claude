import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private lemma coeffIdentity_58 (P : PlaceImpl k F) (z f : F) (i : ℤ) :
    (P.powerSeriesExpand z f).coeff i = P.aevalEqZero_4 z i f := by
  have hsupp : (Function.support fun i => P.aevalEqZero_4 z i f).IsPWO := by
    refine (BddBelow.isWF ⟨P.valuationIdentity f, fun j hj => ?_⟩).isPWO
    by_contra hlt
    exact hj (by simp [PlaceImpl.aevalEqZero_4, lt_of_not_ge hlt])
  simp only [PlaceImpl.powerSeriesExpand, hsupp, ↓reduceDIte]

private lemma valuationIdentityIffExp (hC : PlaceValuationIdentityCondition_3) [IrreducibleSubmoduleCondition k F] (P : PlaceImpl k F) : P.valuationIdentity (1 : F) = 0 := by
  simpa using hC k F P 1 one_ne_zero

private lemma orderIdentity (hM : PlaceValuationIdentityCondition_2) (hC : PlaceValuationIdentityCondition_3) [IrreducibleSubmoduleCondition k F] (P : PlaceImpl k F) {a : F}
    (ha : a ≠ 0) : P.valuationIdentity a⁻¹ = -P.valuationIdentity a := by
  have h := hM k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, valuationIdentityIffExp hC] at h
  omega

private lemma valuationIdentityIdentity_6 (hM : PlaceValuationIdentityCondition_2) (hC : PlaceValuationIdentityCondition_3) [IrreducibleSubmoduleCondition k F] (P : PlaceImpl k F) {a : F}
    (ha : a ≠ 0) : P.valuationIdentity (-a) = P.valuationIdentity a := by
  have h1 : P.valuationIdentity (-1 : F) = 0 := by
    simpa using hC k F P (-1) (neg_ne_zero.mpr one_ne_zero)
  have h := hM k F P (-1) a (neg_ne_zero.mpr one_ne_zero) ha
  rw [neg_one_mul, h1, zero_add] at h
  exact h

private lemma aevalEqC (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) [IrreducibleSubmoduleCondition k F] (P : PlaceImpl k F)
    {a : F} {c : k} (h : P.oneLeFinrank 1 (a - algebraMap k F c)) : P.val a = c := by
  have hex : ∃ c : k, P.oneLeFinrank 1 (a - algebraMap k F c) := ⟨c, h⟩
  have hc' := Classical.choose_spec hex
  have hvImpl : P.val a = Classical.choose hex := by simp only [PlaceImpl.val, hex, ↓reduceDIte]
  rw [hvImpl]
  set c' := Classical.choose hex
  have hneg : P.oneLeFinrank 1 (-(a - algebraMap k F c)) := by
    rcases h with h | h
    · left; rw [h, neg_zero]
    · by_cases h0 : a - algebraMap k F c = 0
      · left; rw [h0, neg_zero]
      · right; rwa [valuationIdentityIdentity_6 hM hC P h0]
  have hsum := hA k F P 1 _ _ hc' hneg
  have heq : a - algebraMap k F c' + -(a - algebraMap k F c) = algebraMap k F (c - c') := by
    rw [map_sub]; ring
  rw [heq] at hsum
  by_contra hNeInProof
  have hd : c - c' ≠ 0 := sub_ne_zero.mpr (Ne.symm hNeInProof)
  rcases hsum with h0 | h0
  · exact hd ((map_eq_zero_iff _ (algebraMap k F).injective).mp h0)
  · rw [hC k F P _ hd] at h0
    omega

private lemma valuationIdentityIdentity_48 (hP : PlaceValuationIdentityCondition_5) [IrreducibleSubmoduleCondition k F] (P : PlaceImpl k F) : P.valuationIdentity P.aevalIff_4 = 1 := by
  have hex := hP k F P
  simp only [PlaceImpl.aevalIff_4, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

private lemma addEqAlgebraMap_2 (hE : PlaceValuationIdentityCondition_7) [IrreducibleSubmoduleCondition k F] (P : PlaceImpl k F) {z : F} (hz : P.valuationIdentity z = 1)
    (i : ℤ) (f g : F) (c : k) :
    P.aevalEqZero_4 z i (f + g) = P.aevalEqZero_4 z i f + P.aevalEqZero_4 z i g ∧
      P.aevalEqZero_4 z i (algebraMap k F c * f) = c * P.aevalEqZero_4 z i f := by
  obtain ⟨φ, hφ, -⟩ := hE k F P z hz
  refine ⟨?_, ?_⟩
  · rw [← coeffIdentity_58, ← coeffIdentity_58, ← coeffIdentity_58, ← hφ, ← hφ, ← hφ, map_add,
      HahnSeries.coeff_add]
  · rw [← coeffIdentity_58, ← coeffIdentity_58, ← hφ, ← hφ, map_mul, AlgHom.commutes,
      LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

private lemma valueEqZero_111 (hE : PlaceValuationIdentityCondition_7) [IrreducibleSubmoduleCondition k F] (P : PlaceImpl k F) {z : F} (hz : P.valuationIdentity z = 1)
    (i : ℤ) : P.aevalEqZero_4 z i 0 = 0 := by
  have h := (addEqAlgebraMap_2 hE P hz i 0 0 0).1
  rw [add_zero] at h
  simpa using h

private lemma aNeZero (hE : PlaceValuationIdentityCondition_7) [IrreducibleSubmoduleCondition k F] (P : PlaceImpl k F) {z : F}
    (hz : P.valuationIdentity z = 1) : z ≠ 0 := by
  rintro rfl
  obtain ⟨φ, -, h1⟩ := hE k F P 0 hz
  rw [map_zero] at h1
  have := congrArg (fun s : LaurentSeries k => s.coeff 1) h1
  simp at this

theorem frameFinrankBound : PlaceConditionCondition_37 := by
  intro hE _ hU hR hK hM hA hC _ hV hP
  refine ⟨?_, ?_, ?_⟩
  · intro k F _ _ _ _ Φ P f g c
    have hz := valuationIdentityIdentity_48 hP P
    refine ⟨?_, ?_⟩
    · simp only [Frame.finrankBound, add_div]
      exact (addEqAlgebraMap_2 hE P hz _ _ _ 0).1
    · simp only [Frame.finrankBound, mul_div_assoc]
      exact (addEqAlgebraMap_2 hE P hz _ _ 0 c).2
  · intro k F _ _ _ _ Φ P f hf
    have hz := valuationIdentityIdentity_48 hP P
    simp only [Frame.finrankBound]
    rw [hK k F Φ P _ hz, neg_neg] at hf
    by_cases hg : f / Φ.D P.aevalIff_4 = 0
    · rw [hg]; exact valueEqZero_111 hE P hz _
    · have rEqZero : f ≠ 0 := fun h => hg (by rw [h, zero_div])
      have hD0 : Φ.D P.aevalIff_4 ≠ 0 := fun h => hg (by rw [h, div_zero])
      have hordImpl : P.valuationIdentity (f / Φ.D P.aevalIff_4) = P.valuationIdentity f - P.valuationIdentity (Φ.D P.aevalIff_4) := by
        rw [div_eq_mul_inv, hM k F P _ _ rEqZero (inv_ne_zero hD0), orderIdentity hM hC P hD0]; ring
      have hle : P.valuationIdentity (Φ.D P.aevalIff_4) ≤ P.valuationIdentity f := hf.resolve_left rEqZero
      simp only [PlaceImpl.aevalEqZero_4]
      simp [show (-1 : ℤ) < P.valuationIdentity (f / Φ.D P.aevalIff_4) by omega]
  · intro k F _ _ _ _ Φ P z f hz hf
    have hz0Impl := valuationIdentityIdentity_48 hP P
    have hzneImpl := aNeZero hE P hz
    have hres : Φ.finrankBound P f = P.aevalEqZero_4 z (-1) (f / Φ.D z) := hR k F Φ P _ _ f hz0Impl hz
    rw [hres, show f * z / Φ.D z = f / Φ.D z * z by ring]
    rw [hK k F Φ P z hz, neg_neg] at hf
    set g := f / Φ.D z with hgdef
    by_cases hg : g = 0
    · rw [hg, valueEqZero_111 hE P hz, zero_mul]
      exact (aevalEqC hM hA hC P (c := 0) (by left; simp)).symm
    · have rEqZero : f ≠ 0 := fun h => hg (by rw [hgdef, h, zero_div])
      have hD0 : Φ.D z ≠ 0 := fun h => hg (by rw [hgdef, h, div_zero])
      have hordImpl : P.valuationIdentity g = P.valuationIdentity f - P.valuationIdentity (Φ.D z) := by
        rw [hgdef, div_eq_mul_inv, hM k F P _ _ rEqZero (inv_ne_zero hD0), orderIdentity hM hC P hD0]; ring
      have hle : P.valuationIdentity (Φ.D z) - 1 ≤ P.valuationIdentity f := hf.resolve_left rEqZero
      have hgzImpl : P.oneLeFinrank 0 (g * z) := by
        right; rw [hM k F P _ _ hg hzneImpl, hz]; omega
      set c := P.val (g * z) with hCEqAdd
      have h1 := hV k F P _ hgzImpl
      rw [← hCEqAdd] at h1
      have hrem : P.oneLeFinrank 0 ((g * z - algebraMap k F c) * z⁻¹) := by
        by_cases h0 : g * z - algebraMap k F c = 0
        · left; rw [h0, zero_mul]
        · right
          rw [hM k F P _ _ h0 (inv_ne_zero hzneImpl), orderIdentity hM hC P hzneImpl, hz]
          have := h1.resolve_left h0
          omega
      have hsplit : g = (∑ i ∈ Finset.Ico (-1 : ℤ) 0, algebraMap k F ((fun _ => c) i) * z ^ i) +
          z ^ (0 : ℤ) * ((g * z - algebraMap k F c) * z⁻¹) := by
        have : Finset.Ico (-1 : ℤ) 0 = {-1} := by decide
        rw [this, Finset.sum_singleton, zpow_neg_one, zpow_zero]
        field_simp
        ring
      have := (hU k F P z g _ (-1) 0 (fun _ => c) hz hrem (by norm_num) hsplit).2 (-1)
        (by simp)
      exact this

end Arithmetic.FunctionFieldCurves
