module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.ValuationComapCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces.FilterCondition_5
open ValuationFilterCondition_2
open scoped NNReal

variable {Ω : Type} [Field Ω]

private theorem huHcardEqIsLocalRing (w : Valuation Ω ℝ≥0) {x : Ω} (hx : w x ≤ 1) :
    huHcard w x = IsLocalRing.residue w.valuationSubring ⟨x, (w.mem_valuationSubring_iff x).2 hx⟩ :=
  dif_pos hx

private theorem huHcardIff (w : Valuation Ω ℝ≥0) {x : Ω} (hx : w x ≤ 1) :
    huHcard w x = 0 ↔ w x < 1 := by
  rw [huHcardEqIsLocalRing w hx, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring w).lt_one_iff_lt_one]

private theorem huHcardEqZero (w : Valuation Ω ℝ≥0) : huHcard w 0 = 0 :=
  (huHcardIff w (by simp)).2 (by simp)

private theorem huHcardEqOne_2 (w : Valuation Ω ℝ≥0) : huHcard w 1 = 1 := by
  rw [huHcardEqIsLocalRing w (by simp)]
  exact map_one _

private theorem huHcardIdentity_5 (w : Valuation Ω ℝ≥0) {x y : Ω} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    huHcard w (x + y) = huHcard w x + huHcard w y := by
  rw [huHcardEqIsLocalRing w ((w.map_add x y).trans (max_le hx hy)), huHcardEqIsLocalRing w hx, huHcardEqIsLocalRing w hy,
    ← map_add (IsLocalRing.residue w.valuationSubring)]
  rfl

private theorem huHcardIdentity_4 (w : Valuation Ω ℝ≥0) {x y : Ω} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    huHcard w (x * y) = huHcard w x * huHcard w y := by
  rw [huHcardEqIsLocalRing w ((map_mul w x y).trans_le (mul_le_one' hx hy)), huHcardEqIsLocalRing w hx, huHcardEqIsLocalRing w hy,
    ← map_mul (IsLocalRing.residue w.valuationSubring)]
  rfl

private theorem huHcardIdentity_9 (w : Valuation Ω ℝ≥0) {x : Ω} (hx : w x ≤ 1) :
    huHcard w (-x) = -huHcard w x := by
  rw [huHcardEqIsLocalRing w ((Valuation.map_neg w x).trans_le hx), huHcardEqIsLocalRing w hx,
    ← map_neg (IsLocalRing.residue w.valuationSubring)]
  rfl

private def subringInProof_427 {Φ : Type} [Field Φ] (l : Φ →+* Ω) (w : Valuation Ω ℝ≥0)
    (K : Subfield (IsLocalRing.ResidueField w.valuationSubring)) : Subring Φ where
  carrier := {y | w (l y) ≤ 1 ∧ huHcard w (l y) ∈ K}
  mul_mem' := by
    rintro y z ⟨hy, hy'⟩ ⟨hz, hz'⟩
    refine ⟨by rw [map_mul, map_mul]; exact mul_le_one' hy hz, ?_⟩
    rw [map_mul, huHcardIdentity_4 w hy hz]
    exact K.mul_mem hy' hz'
  one_mem' := ⟨by simp, by rw [map_one, huHcardEqOne_2]; exact K.one_mem⟩
  add_mem' := by
    rintro y z ⟨hy, hy'⟩ ⟨hz, hz'⟩
    refine ⟨by rw [map_add]; exact (w.map_add _ _).trans (max_le hy hz), ?_⟩
    rw [map_add, huHcardIdentity_5 w hy hz]
    exact K.add_mem hy' hz'
  zero_mem' := ⟨by simp, by rw [map_zero, huHcardEqZero]; exact K.zero_mem⟩
  neg_mem' := by
    rintro y ⟨hy, hy'⟩
    refine ⟨by rw [map_neg, Valuation.map_neg]; exact hy, ?_⟩
    rw [map_neg, huHcardIdentity_9 w hy]
    exact K.neg_mem hy'

private theorem subringIffHuHcard {Φ : Type} [Field Φ] (l : Φ →+* Ω) (w : Valuation Ω ℝ≥0)
    (K : Subfield (IsLocalRing.ResidueField w.valuationSubring)) {y : Φ} :
    y ∈ subringInProof_427 l w K ↔ w (l y) ≤ 1 ∧ huHcard w (l y) ∈ K :=
  Iff.rfl

theorem subfieldClosure_11 : ValuationComapCondition_5 := by
  intro Φ Ω _ _ _ l w S hS hF x hx
  set K := Subfield.closure (huHcard w '' (l '' S)) with hK
  have hsub : Subring.closure S ≤ subringInProof_427 l w K :=
    Subring.closure_le.2 fun y hy => (subringIffHuHcard l w K).2
      ⟨hS y hy, Subfield.subset_closure ⟨l y, ⟨y, hy, rfl⟩, rfl⟩⟩
  obtain ⟨a, ha, b, hb, hb1, hxb⟩ := hF x (Set.mem_univ x) (by rwa [Valuation.comap_apply])
  rw [Valuation.comap_apply] at hb1
  have haK := ((subringIffHuHcard l w K).1 (hsub ha)).2
  have hValueEqZero_18 := ((subringIffHuHcard l w K).1 (hsub hb)).2
  have hmul : huHcard w (l x) * huHcard w (l b) = huHcard w (l a) := by
    rw [← huHcardIdentity_4 w hx hb1.le, ← map_mul, hxb]
  have hNeInProof : huHcard w (l b) ≠ 0 := fun h => by
    have h' := (huHcardIff w hb1.le).1 h
    rw [hb1] at h'
    exact lt_irrefl _ h'
  have hx' : huHcard w (l x) = huHcard w (l a) * (huHcard w (l b))⁻¹ := by
    rw [← hmul, mul_inv_cancel_right₀ hNeInProof]
  rw [hx']
  exact K.mul_mem haK (K.inv_mem hValueEqZero_18)

end Arithmetic.AbelianHeights.SmoothPlaces.FilterCondition_5
