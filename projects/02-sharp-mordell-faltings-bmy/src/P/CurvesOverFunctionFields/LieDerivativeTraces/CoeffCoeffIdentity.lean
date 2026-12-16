import P.CurvesOverFunctionFields.LieDerivativeTraces.ArithmeticConditionCondition

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open scoped Classical

namespace SingleZpowIsPWOTheory

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

theorem valueEqZero_412 (P : PlaceImpl k F) (z : F) {i : ℤ} {f : F} (h : i < P.valuationIdentity f) : P.aevalEqZero_4 z i f = 0 := by
  unfold PlaceImpl.aevalEqZero_4; rw [if_pos h]

theorem coeffIdentity_58 (P : PlaceImpl k F) (z f : F) (i : ℤ) : (P.powerSeriesExpand z f).coeff i = P.aevalEqZero_4 z i f := by
  have hb : BddBelow (Function.support fun i => P.aevalEqZero_4 z i f) := by
    refine ⟨P.valuationIdentity f, fun l hl => ?_⟩
    by_contra h
    exact hl (valueEqZero_412 P z (lt_of_not_ge h))
  unfold PlaceImpl.powerSeriesExpand
  rw [dif_pos hb.isWF.isPWO]

theorem valueNeZero_12 (P : PlaceImpl k F) {z : F} (hz : P.valuationIdentity z = 1) : z ≠ 0 := by
  rintro rfl; rw [P.valuationEqWithZero] at hz; exact absurd hz (by norm_num)

end SingleZpowIsPWOTheory

open SingleZpowIsPWOTheory in
theorem coeffCoeffIdentity : EndConditionCondition_5 := by
  intro hC k F _ _ _ _ X P z hz
  have hM := hC.unfoldVAdd; have hA := hC.addValuationWithTop; have hK := hC.ratFunc; have hV := hC.ratFunc_2
  obtain ⟨φ, hφ, expInProof_152⟩ := hC.ratFunc_30 k F P z hz
  have hc : ∀ i f, P.aevalEqZero_4 z i f = (φ f).coeff i := fun i f => by rw [hφ, coeffIdentity_58]
  have z0 := valueNeZero_12 P hz
  have hA' : ∀ c : k, algebraMap k (LaurentSeries k) c = HahnSeries.single 0 c := fun c => by
    first
    | rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
    | rw [HahnSeries.algebraMap_apply, HahnSeries.C_apply]; rfl
    | simp [HahnSeries.C_apply]
  have c1 : ∀ i f g, P.aevalEqZero_4 z i (f + g) = P.aevalEqZero_4 z i f + P.aevalEqZero_4 z i g := by
    intro i f g; simp only [hc, map_add, HahnSeries.coeff_add]
  have c2 : ∀ i (c : k) f, P.aevalEqZero_4 z i (c • f) = c * P.aevalEqZero_4 z i f := by
    intro i c f
    rw [hc, hc, Algebra.smul_def, map_mul, AlgHom.commutes, hA', HahnSeries.coeff_single_mul, sub_zero]
  have c3Impl : ∀ (i j : ℤ) f, P.aevalEqZero_4 z i (z ^ j * f) = P.aevalEqZero_4 z (i - j) f := by
    intro i j f
    rw [hc, hc, map_mul, map_zpow₀, expInProof_152, ← RatFunc.single_zpow, HahnSeries.coeff_single_mul, one_mul]
  have ofNatCond : ∀ i c, P.aevalEqZero_4 z i (algebraMap k F c) = if i = 0 then c else 0 := by
    intro i c
    rw [hc, AlgHom.commutes]
    rw [hA', HahnSeries.coeff_single]
    by_cases h : i = 0 <;> simp [h]
  have ofNatCond_2 : ∀ i f, P.oneLeFinrank i f ↔ ∀ l < i, P.aevalEqZero_4 z l f = 0 := by
    intro i f
    by_cases hf : f = 0
    · subst hf
      simp only [P.inlInProof_5, true_iff]
      intro l _
      rw [hc, map_zero, HahnSeries.coeff_zero]
    · rw [P.valuationIdentityIff hf]
      obtain ⟨h1, h2⟩ := hC.ratFunc_17 k F P z f hz hf
      constructor
      · intro h l hl; exact h1 l (by omega)
      · intro h; by_contra h'; exact h2 (h _ (by omega))
  have dvdRflMk : ∀ f, P.oneLeFinrank 0 f → P.val f = P.aevalEqZero_4 z 0 f := by
    intro f hf
    have h1 := P.algebraMapInProof_8 hV hf
    have hg : P.oneLeFinrank 0 ((f - algebraMap k F (P.val f)) * z⁻¹) := by
      have hi : P.oneLeFinrank (-1) z⁻¹ := Or.inr (by rw [P.orderIdentity hM z0, hz])
      simpa using P.algebraMapInProof_3 hM h1 hi
    have he : f = (∑ i ∈ Finset.Ico (0 : ℤ) 1, algebraMap k F ((fun _ => P.val f) i) * z ^ i) +
        z ^ (1 : ℤ) * ((f - algebraMap k F (P.val f)) * z⁻¹) := by
      simp only [show Finset.Ico (0 : ℤ) 1 = {0} from rfl, Finset.sum_singleton, zpow_zero,
        mul_one, zpow_one]
      field_simp
      ring
    have := (hC.ratFunc_21 k F P z f _ 0 1 _ hz hg (by norm_num) he).2 0 (by simp)
    exact this.symm
  refine ⟨c1, c2, c3Impl, ofNatCond, ofNatCond_2, ?_, dvdRflMk, ?_, ?_, ?_⟩
  · intro i f
    have hD := (X.valuationIdentityDistinct hK hC.frameCondition hC.derivationCondition hC.ratFunc_9 P hz).1
    let a : Derivation ℤ F F := valuationIdentity_11 X (X.D z)⁻¹
    have ha : ∀ c : k, a (algebraMap k F c) = algebraMap k F ((0 : Derivation ℤ k k) c) := by
      intro c; simp [a, valuationIdentity_11]
    have h := (hC.ratFunc_11 k F P z a 0 hz ha).2 f i
    have hHouseEqBy : a z = 1 := by simp [a, valuationIdentity_11, hD]
    have haf : a f = X.D f / X.D z := by simp [a, valuationIdentity_11, div_eq_inv_mul]
    rw [haf, hHouseEqBy, P.valuationIdentityIffExp hM] at h
    rw [h]
    simp only [Derivation.zero_apply, zero_add]
    have hHahnSeries_14 : ∀ j : ℤ, P.aevalEqZero_4 z j (1 : F) = if j = 0 then 1 else 0 := fun j => by
      simpa using ofNatCond j 1
    simp only [hHahnSeries_14, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_Icc]
    split_ifs with hh
    · simp
    · rw [valueEqZero_412 P z (show i + 1 < P.valuationIdentity f by omega), mul_zero]
  · intro i j f g hf hg
    have hzi : ∀ m : ℤ, P.oneLeFinrank (-m) (z ^ (-m)) := fun m => Or.inr (by rw [P.valuationIdentityIdentity hM z0, hz]; ring_nf; rfl)
    have e1 : ∀ (m : ℤ) h, P.aevalEqZero_4 z m h = P.aevalEqZero_4 z 0 (z ^ (-m) * h) := fun m h => by
      rw [c3Impl]; ring_nf
    have hf' : P.oneLeFinrank 0 (z ^ (-i) * f) := by simpa using P.algebraMapInProof_3 hM (hzi i) hf
    have hg' : P.oneLeFinrank 0 (z ^ (-j) * g) := by simpa using P.algebraMapInProof_3 hM (hzi j) hg
    have hfg : z ^ (-(i + j)) * (f * g) = (z ^ (-i) * f) * (z ^ (-j) * g) := by
      rw [neg_add, zpow_add₀ z0]; ring
    rw [e1 (i + j), e1 i, e1 j, hfg, ← dvdRflMk _ hf', ← dvdRflMk _ hg', ← dvdRflMk _ (by simpa using P.algebraMapInProof_3 hM hf' hg'),
      P.algebraMapInProof_2 hM hA hK hV hf' hg']
  · intro n i q
    obtain ⟨hD, hKP⟩ := X.valuationIdentityDistinct hK hC.frameCondition hC.derivationCondition hC.ratFunc_9 P hz
    by_cases hq : q = 0
    · subst hq; simp [P.inlInProof_5]
    · have hq' : q / X.D z ^ n ≠ 0 := div_ne_zero hq (zpow_ne_zero _ hD)
      rw [P.valuationIdentityIff hq, P.valuationIdentityIff hq', P.valuationIdentityIdentity_2 hM hq (zpow_ne_zero _ hD), P.valuationIdentityIdentity hM hD, hKP]
      constructor <;> intro h <;> linarith
  · intro f
    exact hC.ratFunc_43 k F X P P.aevalIff_4 z f (P.evalIdentity_6 hC.ratFunc_3) hz
