module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.SubfieldAlgebraicIndependent
import P.FaltingsHeightBounds.GaussValuationResidues.FactsHprod

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces.ValuationFilterCondition_2
open Dual IsLocalRing Polynomial
open scoped NNReal

namespace ValuationIsAlgebraicCondition

variable {Φ : Type} [Field Φ] (w : Valuation Φ ℝ≥0)

theorem huHcardEqResidue (y : w.valuationSubring) : huHcard w (y : Φ) = residue w.valuationSubring y := by
  unfold huHcard
  rw [dif_pos ((Valuation.mem_valuationSubring_iff w _).1 y.2)]

theorem isUnitIffAlgebraMap (y : w.valuationSubring) : IsUnit y ↔ w y = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h : w ((u : w.valuationSubring) : Φ) * w (((u⁻¹ : (w.valuationSubring)ˣ) : w.valuationSubring) : Φ) = 1 := by
      rw [← map_mul, ← MulMemClass.coe_mul, u.mul_inv, OneMemClass.coe_one, map_one]
    refine le_antisymm ((Valuation.mem_valuationSubring_iff w _).1 (u : w.valuationSubring).2) ?_
    calc (1 : ℝ≥0) = _ := h.symm
      _ ≤ _ := mul_le_of_le_one_right' ((Valuation.mem_valuationSubring_iff w _).1 (↑u⁻¹ : w.valuationSubring).2)
  · intro h
    have hy0 : (y : Φ) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h
      exact zero_ne_one h
    exact isUnit_iff_exists_inv.2 ⟨⟨(y : Φ)⁻¹, (Valuation.mem_valuationSubring_iff w _).2 (by rw [map_inv₀, h, inv_one])⟩,
      Subtype.ext (mul_inv_cancel₀ hy0)⟩

theorem isLocalRingIff_4 (y : w.valuationSubring) : residue w.valuationSubring y = 0 ↔ w y < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, isUnitIffAlgebraMap]
  exact ⟨fun h => lt_of_le_of_ne ((Valuation.mem_valuationSubring_iff w _).1 y.2) h, ne_of_lt⟩

def subringInProof_494 (k : Subfield (ResidueField w.valuationSubring)) : Subring Φ :=
  (k.toSubring.comap (residue w.valuationSubring)).map w.valuationSubring.subtype

variable {w}

theorem subringIffHuHcard_2 {k : Subfield (ResidueField w.valuationSubring)} {x : Φ} :
    x ∈ subringInProof_494 w k ↔ ∃ _ : w x ≤ 1, huHcard w x ∈ k := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(Valuation.mem_valuationSubring_iff w _).1 y.2, ?_⟩
    show huHcard w (y : Φ) ∈ k
    rw [huHcardEqResidue]
    exact hy
  · rintro ⟨h, hk⟩
    refine ⟨⟨x, (Valuation.mem_valuationSubring_iff w _).2 h⟩, ?_, rfl⟩
    show residue w.valuationSubring ⟨x, _⟩ ∈ k
    rw [← huHcardEqResidue]
    exact hk

theorem detDistinct {k : Subfield (ResidueField w.valuationSubring)} {x : Φ} (hx : x ∈ subringInProof_494 w k)
    (h : w x = 1) : x⁻¹ ∈ subringInProof_494 w k := by
  obtain ⟨y, hy, rfl⟩ := hx
  change w (y : Φ) = 1 at h
  have hy0 : (y : Φ) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h
    exact zero_ne_one h
  have h1 : (y : Φ)⁻¹ ∈ w.valuationSubring := (Valuation.mem_valuationSubring_iff w _).2 (by rw [map_inv₀, h, inv_one])
  refine ⟨⟨_, h1⟩, ?_, rfl⟩
  have e : residue w.valuationSubring ⟨_, h1⟩ = (residue w.valuationSubring y)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← map_one (residue w.valuationSubring)]
    congr 1
    exact Subtype.ext (inv_mul_cancel₀ hy0)
  show residue w.valuationSubring ⟨_, h1⟩ ∈ k
  rw [e]
  exact k.inv_mem hy

end ValuationIsAlgebraicCondition

open ValuationIsAlgebraicCondition in
public theorem haveICharZero_3 : ValuationIsAlgebraicCondition := by
  intro F Φ _ _ _ _ c s w g T hT f hf
  haveI : CharZero Φ := charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier Φ).injective
  set k := Subfield.closure (Set.range (huHcard w ∘ c ∘ T))
  have hvImpl : ∀ x : AlgebraicClosureCarrier, w (algebraMap AlgebraicClosureCarrier Φ x) = s.v x := fun x => by
    rw [← c.commutes]; exact hT.place.const x
  have hint : ∀ n : ℤ, w (n : Φ) = s.v (n : AlgebraicClosureCarrier) := fun n => by rw [← hvImpl, map_intCast (algebraMap AlgebraicClosureCarrier Φ) n]
  have hnatImpl : ∀ n : ℕ, w (n : Φ) = s.v (n : AlgebraicClosureCarrier) := fun n => by rw [← hvImpl, map_natCast (algebraMap AlgebraicClosureCarrier Φ) n]
  have algebraicIndependentIdentity : ∀ Y : MvPolynomial (Fin g) ℤ,
      w (c (MvPolynomial.aeval T Y)) = Y.support.sup fun d => s.v (Y.coeff d : AlgebraicClosureCarrier) := by
    intro Y
    have h := hT.algebraicIndependentIdentity (Y.map (algebraMap ℤ AlgebraicClosureCarrier))
    rw [MvPolynomial.aeval_map_algebraMap, MvPolynomial.support_map_of_injective _ (algebraMap ℤ AlgebraicClosureCarrier).injective_int] at h
    refine h.trans ?_
    congr 1
  have ncardInProof_5 : ∀ i, c (T i) ∈ subringInProof_494 w k := fun i =>
    subringIffHuHcard_2.2 ⟨hT.frame.mem i, Subfield.subset_closure ⟨i, rfl⟩⟩
  have hq : ∀ m n : ℤ, n ≠ 0 → s.v (m : AlgebraicClosureCarrier) ≤ s.v (n : AlgebraicClosureCarrier) → (m : Φ) * (n : Φ)⁻¹ ∈ subringInProof_494 w k := by
    intro m n hn hmn
    set r : ℚ := m / n with hr
    have submoduleZMod_125 : s.v (n : AlgebraicClosureCarrier) ≠ 0 := (Valuation.ne_zero_iff _).2 (Int.cast_ne_zero.2 hn)
    have hr1 : s.v (r : AlgebraicClosureCarrier) ≤ 1 := by
      rw [hr, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, map_div₀]
      exact (div_le_one (pos_iff_ne_zero.2 submoduleZMod_125)).2 hmn
    have hden : s.v ((r.den : ℕ) : AlgebraicClosureCarrier) = 1 := by
      by_cases hp : s.p ∣ r.den
      · exfalso
        have hnum : ¬ s.p ∣ r.num.natAbs := fun h => Nat.not_coprime_of_dvd_of_dvd s.prime.one_lt h hp r.reduced
        have v1 : s.v (r.num : AlgebraicClosureCarrier) = 1 := by
          rcases Int.natAbs_eq r.num with h | h
          · conv_lhs => rw [h]
            rw [Int.cast_natCast]
            exact ArithmeticConditionCondition_5.oneIdentity_187 s hnum
          · conv_lhs => rw [h]
            rw [Int.cast_neg, Int.cast_natCast, Valuation.map_neg]
            exact ArithmeticConditionCondition_5.oneIdentity_187 s hnum
        have v2 : s.v ((r.den : ℕ) : AlgebraicClosureCarrier) < 1 := by
          obtain ⟨k', hk'⟩ := hp
          rw [hk', Nat.cast_mul, map_mul]
          exact (mul_le_of_le_one_right' (ArithmeticConditionCondition_5.valuationLeOne_12 s k')).trans_lt s.lt
        have v3 : s.v ((r.den : ℕ) : AlgebraicClosureCarrier) ≠ 0 :=
          (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 r.den_nz)
        rw [Rat.cast_def, map_div₀, v1] at hr1
        exact not_lt.2 ((div_le_one (pos_iff_ne_zero.2 v3)).1 hr1) v2
      · exact ArithmeticConditionCondition_5.oneIdentity_187 s hp
    have e : (m : Φ) * (n : Φ)⁻¹ = (r.num : Φ) * ((r.den : ℕ) : Φ)⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← Rat.cast_def, hr, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
    rw [e]
    exact mul_mem (intCast_mem _ _) (detDistinct (natCast_mem _ _) (by rw [hnatImpl, hden]))
  have hM : ∀ (Y : MvPolynomial (Fin g) ℤ) (n₀ : ℤ), n₀ ≠ 0 → (∀ d, s.v (Y.coeff d : AlgebraicClosureCarrier) ≤ s.v (n₀ : AlgebraicClosureCarrier)) →
      c (MvPolynomial.aeval T Y) * (n₀ : Φ)⁻¹ ∈ subringInProof_494 w k := by
    intro Y n₀ hn hY
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum, Finset.sum_mul]
    refine Subring.sum_mem _ fun d _ => ?_
    have e : c (algebraMap ℤ F (Y.coeff d) * ∏ i, T i ^ d i) * (n₀ : Φ)⁻¹ =
        ((Y.coeff d : Φ) * (n₀ : Φ)⁻¹) * ∏ i, c (T i) ^ d i := by
      simp only [map_mul, map_prod, map_pow, eq_intCast, map_intCast]
      ring
    rw [e]
    exact mul_mem (hq _ _ hn (hY d)) (prod_mem fun i _ => pow_mem (ncardInProof_5 i) _)
  have aevalEqEvalEval : ∀ y ∈ Subring.closure (Set.range T), ∃ Y : MvPolynomial (Fin g) ℤ, MvPolynomial.aeval T Y = y := by
    intro y hy
    have h : y ∈ Algebra.adjoin ℤ (Set.range T) := by
      rw [Algebra.adjoin_int]; exact hy
    rw [Algebra.adjoin_range_eq_range_aeval] at h
    exact (AlgHom.mem_range _).1 h
  have hK : ∀ κ ∈ Subfield.closure (Set.range T), w (c κ) ≤ 1 → c κ ∈ subringInProof_494 w k := by
    intro κ hκ hOneStrictBound_3
    obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hκ
    rcases eq_or_ne z 0 with rfl | hz0Impl
    · rw [div_zero, map_zero]; exact zero_mem _
    obtain ⟨Y, rfl⟩ := aevalEqEvalEval y hy
    obtain ⟨Z, rfl⟩ := aevalEqEvalEval z hz
    have hZ0 : Z ≠ 0 := by rintro rfl; exact hz0Impl (map_zero _)
    obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_max_image Z.support (fun d => s.v (Z.coeff d : AlgebraicClosureCarrier))
      (MvPolynomial.support_nonempty.2 hZ0)
    have hn0Impl : Z.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hd₀
    have submoduleZMod_125 : s.v (Z.coeff d₀ : AlgebraicClosureCarrier) ≠ 0 := (Valuation.ne_zero_iff _).2 (Int.cast_ne_zero.2 hn0Impl)
    have wz : w (c (MvPolynomial.aeval T Z)) = s.v (Z.coeff d₀ : AlgebraicClosureCarrier) := by
      rw [algebraicIndependentIdentity]
      exact le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := fun d => s.v (Z.coeff d : AlgebraicClosureCarrier)) hd₀)
    have wyImpl : w (c (MvPolynomial.aeval T Y)) ≤ s.v (Z.coeff d₀ : AlgebraicClosureCarrier) := by
      rw [map_div₀, map_div₀, wz] at hOneStrictBound_3
      exact (div_le_one (pos_iff_ne_zero.2 submoduleZMod_125)).1 hOneStrictBound_3
    have differentiableOnBall_3 : ∀ d, s.v (Y.coeff d : AlgebraicClosureCarrier) ≤ s.v (Z.coeff d₀ : AlgebraicClosureCarrier) := by
      intro d
      by_cases hd : d ∈ Y.support
      · exact (Finset.le_sup (f := fun d => s.v (Y.coeff d : AlgebraicClosureCarrier)) hd).trans ((algebraicIndependentIdentity Y).symm.le.trans wyImpl)
      · rw [MvPolynomial.notMem_support_iff.1 hd, Int.cast_zero, map_zero]; exact zero_le
    have hZIdentity : ∀ d, s.v (Z.coeff d : AlgebraicClosureCarrier) ≤ s.v (Z.coeff d₀ : AlgebraicClosureCarrier) := by
      intro d
      by_cases hd : d ∈ Z.support
      · exact hmax d hd
      · rw [MvPolynomial.notMem_support_iff.1 hd, Int.cast_zero, map_zero]; exact zero_le
    have hCoeffNeMapZero : (Z.coeff d₀ : Φ) ≠ 0 := fun h => submoduleZMod_125 (by rw [← hint, h, map_zero])
    have hcz : c (MvPolynomial.aeval T Z) ≠ 0 := by
      intro h; rw [h, map_zero] at wz; exact submoduleZMod_125 wz.symm
    have hu : w (c (MvPolynomial.aeval T Z) * (Z.coeff d₀ : Φ)⁻¹) = 1 := by
      rw [map_mul, map_inv₀, wz, hint, mul_inv_cancel₀ submoduleZMod_125]
    have e : c (MvPolynomial.aeval T Y / MvPolynomial.aeval T Z) = (c (MvPolynomial.aeval T Y) * (Z.coeff d₀ : Φ)⁻¹) *
        (c (MvPolynomial.aeval T Z) * (Z.coeff d₀ : Φ)⁻¹)⁻¹ := by
      rw [map_div₀]
      field_simp
    rw [e]
    exact mul_mem (hM Y _ hn0Impl differentiableOnBall_3) (detDistinct (hM Z _ hn0Impl hZIdentity) hu)
  obtain ⟨q, hqc, hq0Impl, hq1Impl⟩ := hT.mvPolynomialInProof_17 f hf
  have hcf : c f ∈ w.valuationSubring := (Valuation.mem_valuationSubring_iff w _).2 hf
  set t : w.valuationSubring := ⟨c f, hcf⟩
  obtain ⟨valuationSubringMembership_2, hPolynomialIdentity_4⟩ : q.map (c : F →+* Φ) ∈ Polynomial.lifts w.valuationSubring.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [coeff_map]
    exact ⟨⟨c (q.coeff i), (Valuation.mem_valuationSubring_iff w _).2 (hqc i).2⟩, rfl⟩
  have hValuationSubringIdentity_8 : valuationSubringMembership_2.map w.valuationSubring.subtype = q.map (c : F →+* Φ) := hPolynomialIdentity_4
  have e0 : ((valuationSubringMembership_2.eval t : w.valuationSubring) : Φ) = c (q.eval f) := by
    show w.valuationSubring.subtype (valuationSubringMembership_2.eval t) = _
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, hValuationSubringIdentity_8]
    change Polynomial.eval ((c : F →+* Φ) f) (q.map (c : F →+* Φ)) = (c : F →+* Φ) (q.eval f)
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  have e1 : (((derivative valuationSubringMembership_2).eval t : w.valuationSubring) : Φ) = c (q.derivative.eval f) := by
    show w.valuationSubring.subtype ((derivative valuationSubringMembership_2).eval t) = _
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, ← Polynomial.derivative_map, hValuationSubringIdentity_8]
    change Polynomial.eval ((c : F →+* Φ) f) (derivative (q.map (c : F →+* Φ))) = (c : F →+* Φ) (q.derivative.eval f)
    rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_hom]
  set idealSpan_3 := valuationSubringMembership_2.map (residue w.valuationSubring)
  have hk0Impl : idealSpan_3.eval (residue w.valuationSubring t) = 0 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom, isLocalRingIff_4, e0]
    exact hq0Impl
  have hEquivIdentity_2 : idealSpan_3 ≠ 0 := by
    intro h
    have h' : (derivative idealSpan_3).eval (residue w.valuationSubring t) = 0 := by rw [h]; simp
    rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_hom, isLocalRingIff_4, e1] at h'
    exact (lt_irrefl (1 : ℝ≥0)) (hq1Impl ▸ h')
  obtain ⟨p', hp'⟩ : idealSpan_3 ∈ Polynomial.lifts (algebraMap k (ResidueField w.valuationSubring)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    have hc : ((valuationSubringMembership_2.coeff i : w.valuationSubring) : Φ) = c (q.coeff i) := by
      have := congrArg (fun p => Polynomial.coeff p i) hValuationSubringIdentity_8
      simpa [coeff_map] using this
    have hm := subringIffHuHcard_2.1 (hK _ (hqc i).1 (hqc i).2)
    rw [← hc, huHcardEqResidue] at hm
    obtain ⟨-, hm⟩ := hm
    exact ⟨⟨_, hm⟩, by rw [coeff_map]; rfl⟩
  have hp'' : p'.map (algebraMap k (ResidueField w.valuationSubring)) = idealSpan_3 := hp'
  refine ⟨p', fun h => hEquivIdentity_2 (by rw [← hp'', h, Polynomial.map_zero]), ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hp'', show huHcard w (c f) = residue w.valuationSubring t from
    huHcardEqResidue w t]
  exact hk0Impl

end Arithmetic.AbelianHeights.SmoothPlaces.ValuationFilterCondition_2
