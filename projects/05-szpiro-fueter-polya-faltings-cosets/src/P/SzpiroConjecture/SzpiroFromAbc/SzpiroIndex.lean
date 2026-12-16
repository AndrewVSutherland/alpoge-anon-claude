module
public import P.SzpiroConjecture.SzpiroFromAbc.CorollariesCondition

namespace Corollaries

open AbcStatement NumberField Real Module

private lemma addPos_5 {δ : ℝ} (hδ : 0 < δ) : 0 < δ / (36 + 5 * δ) := by
  positivity

private lemma addStrictBound_5 {δ : ℝ} (hδ : 0 < δ) : δ / (36 + 5 * δ) < 1 / 5 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma mLeAdd_4 {δ M Z c : ℝ} (hδ : 0 < δ)
    (h : (1 - 5 * (δ / (36 + 5 * δ))) / 6 * M ≤ (1 + δ / (36 + 5 * δ)) * Z + c) :
    M ≤ (6 + δ) * Z + (36 + 5 * δ) / 6 * c := by
  have hpos : 0 < 36 + 5 * δ := by positivity
  have hl : (1 - 5 * (δ / (36 + 5 * δ))) / 6 * M = 6 * M / (36 + 5 * δ) := by
    field_simp
    ring
  have hr : (1 + δ / (36 + 5 * δ)) * Z = (36 + 6 * δ) * Z / (36 + 5 * δ) := by
    field_simp
    ring
  rw [hl, hr, div_le_iff₀ hpos] at h
  · rw [add_mul, div_mul_cancel₀ _ hpos.ne'] at h
    nlinarith

private lemma logNonneg (F : Type) [Field F] [NumberField F] :
    0 ≤ log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

private lemma jInvDistinct_2 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) (h4 : W.c₄ ≠ 0) (h6Impl : W.c₆ ≠ 0) :
    jInv W / 1728 ≠ 0 ∧ jInv W / 1728 ≠ 1 := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  refine ⟨div_ne_zero (div_ne_zero (pow_ne_zero 3 h4) hΔ) h1728, fun h => h6Impl ?_⟩
  rw [jInv, div_div, div_eq_one_iff_eq (mul_ne_zero hΔ h1728)] at h
  have hr := W.c_relation
  have h2 : W.c₆ ^ 2 = 0 := by linear_combination h + hr
  exact pow_eq_zero_iff (by norm_num) |>.mp h2

private lemma naiveCurveHeightLeLogTameCond {F : Type} [Field F] [NumberField F] (hN : NumberFieldWeierstrassCurveCondition_15)
    (W : WeierstrassCurve F) (hW : W.Δ ≠ 0) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c)
    (hx : ∀ x : F, x ≠ 0 → x ≠ 1 → ht x ≤ (1 + δ / (36 + 5 * δ)) * logarithmicRadical x + c) :
    naiveCurveHeight W ≤ (6 + δ) * (logTameCond W + 9) + (36 + 5 * δ) / 6 * c := by
  have hB : -(1 + δ / (36 + 5 * δ)) * log 2 ≤ c := by
    have h0 : 0 ≤ (1 + δ / (36 + 5 * δ)) * log 2 :=
      mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
    linarith
  apply mLeAdd_4 hδ
  exact hN F W _ c hW (addPos_5 hδ) (addStrictBound_5 hδ) hB fun h4 h6Impl =>
    hx _ (jInvDistinct_2 W hW h4 h6Impl).1 (jInvDistinct_2 W hW h4 h6Impl).2

private lemma szpiroIndexEqAdd {m : ℕ} {δ : ℝ} (hδ : δ = 1 / ((m : ℝ) + 1)) :
    1 / ((szpiroIndex m : ℝ) + 1) = δ / (36 + 5 * δ) := by
  subst hδ
  unfold szpiroIndex
  push_cast
  field_simp
  ring

private lemma addIdentity_514 {m : ℕ} {δ : ℝ} (hδ : δ = 1 / ((m : ℝ) + 1)) :
    1 / ((corollariesInProof_35 m : ℝ) + 1) = 12 * δ / (36 + 5 * (12 * δ)) := by
  subst hδ
  unfold corollariesInProof_35
  push_cast
  field_simp
  ring

private lemma addPos_8 {m : ℕ} : 0 < 1 / ((m : ℝ) + 1) ∧ 1 / ((m : ℝ) + 1) ≤ 1 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  linarith

private lemma logBound_434 : log (1729 : ℝ) ≤ 11 := by
  have h2 : log (1729 : ℝ) ≤ log ((2 : ℝ) ^ 11) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h2
  have := Real.log_two_lt_d9
  push_cast at h2
  linarith

private lemma szpiroIndexInProof_5 (hN : NumberFieldWeierstrassCurveCondition_15) (A : ℕ → ℕ → ℕ)
    (hA : ∀ d t : ℕ, RelativeInequalityAt d (1 / ((t : ℝ) + 1)) (A d t)) :
    NumberFieldFinrankCondition_87 (szpiroIndexInProof A) := by
  intro d m F _ _ hd W hW
  obtain ⟨hδ, hδ1⟩ := addPos_8 (m := m)
  set δ : ℝ := 1 / ((m : ℝ) + 1) with hAddIdentity_8
  set L : ℝ := log |(discr F : ℝ)| with hL
  have hD : 0 ≤ L := logNonneg F
  set a : ℝ := (A d (szpiroIndex m) : ℝ) with ha
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hc : 0 ≤ a * (1 + L) := mul_nonneg ha0 (by linarith)
  have h := naiveCurveHeightLeLogTameCond hN W hW hδ hc fun x hx0 hx1 => by
    have h1 := hA d (szpiroIndex m) F hd x hx0 hx1
    rwa [szpiroIndexEqAdd hAddIdentity_8] at h1
  have hk : (36 + 5 * δ) / 6 * (a * (1 + L)) ≤ 7 * (a * (1 + L)) :=
    mul_le_mul_of_nonneg_right (by linarith) hc
  have h9Impl : (6 + δ) * 9 ≤ 84 * (1 + L) := by nlinarith
  unfold szpiroIndexInProof
  push_cast
  nlinarith

private lemma addPosLog (hN : NumberFieldWeierstrassCurveCondition_15) (hF : NumberFieldWeierstrassCurveCondition_22)
    (A : ℕ → ℕ → ℕ) (hA : ∀ d t : ℕ, RelativeInequalityAt d (1 / ((t : ℝ) + 1)) (A d t)) :
    NumberFieldFinrankCondition_110 (corollariesInProof_40 A) := by
  intro d m F _ _ hd W hW
  obtain ⟨hδ, hδ1⟩ := addPos_8 (m := m)
  set δ : ℝ := 1 / ((m : ℝ) + 1) with hAddIdentity_8
  set L : ℝ := log |(discr F : ℝ)| with hL
  have hD : 0 ≤ L := logNonneg F
  set a : ℝ := (A d (corollariesInProof_35 m) : ℝ) with ha
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hc : 0 ≤ a * (1 + L) := mul_nonneg ha0 (by linarith)
  have h := naiveCurveHeightLeLogTameCond hN W hW (by positivity : 0 < 12 * δ) hc fun x hx0 hx1 => by
    have h1 := hA d (corollariesInProof_35 m) F hd x hx0 hx1
    rwa [addIdentity_514 hAddIdentity_8] at h1
  have hf := hF F W hW
  have hl := logBound_434
  have hk : (36 + 5 * (12 * δ)) / 6 * (a * (1 + L)) ≤ 16 * (a * (1 + L)) :=
    mul_le_mul_of_nonneg_right (by linarith) hc
  have h9Impl : (6 + 12 * δ) * 9 + 11 ≤ 288 * (1 + L) := by nlinarith
  unfold corollariesInProof_40
  push_cast
  nlinarith

public theorem szpiroIndexInProof_4 : CorollariesCondition_95 := by
  intro hN hF A hA
  exact ⟨szpiroIndexInProof_5 hN A hA, addPosLog hN hF A hA⟩

end Corollaries
