import P.PointedCurveHeights.SharpnessExamples.HeightBelow

noncomputable section

namespace Arithmetic.MilnorWood.SharpnessExamples

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open Arithmetic.MilnorWood.Field Arithmetic.MilnorWood.GenusImpl

theorem valuationBound_110 {L : Type} [Field L] (O : ValuationSubring L) {x y u c w : L}
    (hy : y ≠ 0) (hu : u ≠ 0)
    (h : O.valuation x * O.valuation u ≤ O.valuation c * O.valuation y) :
    O.valuation (x / y * w) ≤ O.valuation (c * w / u) := by
  have e1 : x / y * w = (x * u) * (w / (y * u)) := by field_simp
  have e2 : c * w / u = (c * y) * (w / (y * u)) := by field_simp
  rw [e1, e2, map_mul, map_mul O.valuation (c * y), map_mul, map_mul]
  exact mul_le_mul_left h _

theorem ofNatEqZero_3 {L : Type} [Field L] (D : Derivation ℤ L L) (n : ℕ) [n.AtLeastTwo] :
    D (OfNat.ofNat n : L) = 0 := by
  rw [← Nat.cast_ofNat]; exact Derivation.map_natCast D n

theorem colIdentityMemBallSelf : IsCompactIndLinearIndependentYData := by
  intro L _ D O t x y hy0 hy h6Impl ht hx
  have hfam : y ^ 2 = (4 * x ^ 2 - 4 * x + 3) * ((t : L) * (x - 1) ^ 2 + x * (x + 2)) *
      ((t : L) * ((x - 1) * (x - 3)) + x ^ 2) := by
    rw [hy]; simp [finsuppMembership, map_ofNat]
  set v := O.valuation with hvImpl
  set q1Impl : L := 4 * x ^ 2 - 4 * x + 3 with hq1Impl
  set q2Impl : L := (t : L) * (x - 1) ^ 2 + x * (x + 2) with hq2Impl
  set q3Impl : L := (t : L) * ((x - 1) * (x - 3)) + x ^ 2 with hq3
  have hxO : x ∈ O := O.mem_of_valuation_le_one _ hx.le
  have hOMembership_3 : (t : L) ∈ O := intCast_mem O t
  have hle : ∀ a ∈ O, v a ≤ 1 := fun a ha => (O.valuation_le_one_iff a).2 ha
  have h23 : v 2 * v 3 = 1 := by
    rw [← map_mul]; norm_num; exact h6Impl
  have hEquivEqBy : v 2 ≤ 1 := hle _ (ofNat_mem O 2)
  have hValuationEqValuationLeOne : v 3 ≤ 1 := hle _ (ofNat_mem O 3)
  have h2 : v 2 = 1 := le_antisymm hEquivEqBy (h23 ▸ mul_le_of_le_one_right' hValuationEqValuationLeOne)
  have h3 : v 3 = 1 := by rw [h2, one_mul] at h23; exact h23
  have hxcl : x ∈ Subfield.closure ({x, y} : Set L) := Subfield.subset_closure (by simp)
  have hOfNatMem_2 : v q1Impl = 1 := by
    have e : q1Impl = 3 + x * (4 * x - 4) := by rw [hq1Impl]; ring
    rw [e, Valuation.map_add_eq_of_lt_left _ ?_, h3]
    rw [h3, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _ (by
      exact sub_mem (mul_mem (ofNat_mem O 4) hxO) (ofNat_mem O 4)))) hx
  have hNeInProof : ∀ a, y ^ 2 = a → a ≠ 0 := fun a ha h0 => hy0 (by rw [h0] at ha; simpa using ha)
  have hMulNeZeroDistinct_5 : q2Impl ≠ 0 := fun h0 => hNeInProof _ hfam (by rw [h0]; ring)
  have hOfNatMem : q3Impl ≠ 0 := fun h0 => hNeInProof _ hfam (by rw [h0]; ring)
  have hyv : v y ^ 2 = v q2Impl * v q3Impl := by
    rw [← map_pow, hfam, map_mul, map_mul, hOfNatMem_2, one_mul]
  rcases le_or_gt (v x ^ 2) (v q3Impl) with hA | hB
  ·
    refine ⟨q2Impl, ?_, ?_⟩
    · exact add_mem (mul_mem (intCast_mem _ t) (pow_mem (sub_mem hxcl (one_mem _)) 2))
        (mul_mem hxcl (add_mem hxcl (ofNat_mem _ 2)))
    have hD : D q2Impl = (2 * (t : L) * (x - 1) + 2 * x + 2) * D x := by
      rw [hq2Impl]
      simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
        Derivation.map_intCast, Derivation.map_one_eq_zero, smul_eq_mul, ofNatEqZero_3 D 2]
      push_cast; ring
    rw [hD]
    apply valuationBound_110 O hy0 hMulNeZeroDistinct_5
    have hc : v (2 * (t : L) * (x - 1) + 2 * x + 2) = 1 := by
      have e : 2 * (t : L) * (x - 1) + 2 * x + 2 = 2 + (x * 2 + (t : L) * (2 * (x - 1))) := by
        ring
      rw [e, Valuation.map_add_eq_of_lt_left _ ?_, h2]
      rw [h2]
      apply Valuation.map_add_lt
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hEquivEqBy) hx
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right'
          (hle _ (mul_mem (ofNat_mem O 2) (sub_mem hxO (one_mem O))))) ht
    rw [hc, one_mul]
    apply le_of_pow_le_pow_left₀ two_ne_zero zero_le
    rw [mul_pow, hyv]
    have hAddMemIdentity_2 : v q2Impl ≤ 1 := hle _ (add_mem (mul_mem hOMembership_3 (pow_mem (sub_mem hxO (one_mem O)) 2))
      (mul_mem hxO (add_mem hxO (ofNat_mem O 2))))
    calc v x ^ 2 * v q2Impl ^ 2 = v q2Impl * (v x ^ 2 * v q2Impl) := by rw [sq (v q2Impl), mul_left_comm]
      _ ≤ v q2Impl * v q3Impl := mul_le_mul_right (le_trans (mul_le_of_le_one_right' hAddMemIdentity_2) hA) _
  ·
    have hx0 : x ≠ 0 := by
      intro h0; rw [h0, map_zero, zero_pow two_ne_zero] at hB; exact not_lt_zero hB
    have hvx : 0 < v x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0)
    have hxx : v x ^ 2 < v x := pow_lt_self_of_lt_one₀ hvx hx one_lt_two
    have htx : v (t : L) < v x := by
      by_contra hc'
      have hc : v x ≤ v (t : L) := not_lt.mp hc'
      have hvt : 0 < v (t : L) := lt_of_lt_of_le hvx hc
      have e : q3Impl = 3 * (t : L) + (x ^ 2 + (t : L) * (x * (x - 4))) := by rw [hq3]; ring
      have hs : v (x ^ 2 + (t : L) * (x * (x - 4))) < v (3 * (t : L)) := by
        rw [map_mul, h3, one_mul]
        apply Valuation.map_add_lt
        · rw [map_pow]; exact lt_of_lt_of_le hxx hc
        · rw [map_mul]
          refine lt_of_le_of_lt (mul_le_mul_right (?_ : v (x * (x - 4)) ≤ v x) _)
            (mul_lt_of_lt_one_right hvt hx)
          rw [map_mul]; exact mul_le_of_le_one_right' (hle _ (sub_mem hxO (ofNat_mem O 4)))
      have hOfNatMem_3 : v q3Impl = v (t : L) := by
        rw [e, Valuation.map_add_eq_of_lt_left _ hs, map_mul, h3, one_mul]
      have hlt := lt_of_lt_of_le (lt_trans hB hxx) hc
      rw [← hOfNatMem_3] at hlt
      exact lt_irrefl _ hlt
    have hc : v (2 * x + (t : L) * (2 * x - 4)) = v x := by
      rw [Valuation.map_add_eq_of_lt_left _ ?_, map_mul, h2, one_mul]
      rw [map_mul, map_mul, h2, one_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right'
        (hle _ (sub_mem (mul_mem (ofNat_mem O 2) hxO) (ofNat_mem O 4)))) htx
    have hOfNatMem_4 : v q2Impl = v x := by
      have e : q2Impl = 2 * x + (x ^ 2 + (t : L) * (x - 1) ^ 2) := by rw [hq2Impl]; ring
      rw [e, Valuation.map_add_eq_of_lt_left _ ?_, map_mul, h2, one_mul]
      rw [map_mul, h2, one_mul]
      apply Valuation.map_add_lt
      · rw [map_pow]; exact hxx
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right'
          (hle _ (pow_mem (sub_mem hxO (one_mem O)) 2))) htx
    refine ⟨q3Impl, ?_, ?_⟩
    · exact add_mem (mul_mem (intCast_mem _ t)
        (mul_mem (sub_mem hxcl (one_mem _)) (sub_mem hxcl (ofNat_mem _ 3)))) (pow_mem hxcl 2)
    have hD : D q3Impl = (2 * x + (t : L) * (2 * x - 4)) * D x := by
      rw [hq3]
      simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
        Derivation.map_intCast, Derivation.map_one_eq_zero, smul_eq_mul, ofNatEqZero_3 D 3]
      push_cast; ring
    rw [hD]
    apply valuationBound_110 O hy0 hOfNatMem
    rw [hc]
    refine mul_le_mul_right ?_ _
    apply le_of_pow_le_pow_left₀ two_ne_zero zero_le
    rw [hyv, hOfNatMem_4, sq]
    exact mul_le_mul_left (le_of_lt (lt_trans hB hxx)) _

end Arithmetic.MilnorWood.SharpnessExamples
