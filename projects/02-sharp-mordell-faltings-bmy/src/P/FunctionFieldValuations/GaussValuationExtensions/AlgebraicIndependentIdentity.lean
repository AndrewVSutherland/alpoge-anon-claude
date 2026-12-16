import P.FunctionFieldValuations.GaussValuationExtensions.CharZeroResidueField

noncomputable section
namespace Arithmetic.FunctionFieldValuations.ResidueFieldResidueTheory
open IsLocalRing Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} (V : OrderEmbOfFinCondition L W)

theorem aevalIdentity_108 {x : L} (hx : x ∈ V.V) (p : W[X]) :
    aeval x (p.map W.subtype) ∈ V.V ∧
      V.polynomialIdentity (aeval x (p.map W.subtype)) = aeval (V.polynomialIdentity x) (p.map (residue W)) := by
  have e : aeval x (p.map W.subtype) = ((p.eval₂ V.mvPolynomialIdentity_12 ⟨x, hx⟩ : V.V) : L) := by
    rw [aeval_def, eval₂_map]; exact (hom_eval₂ p V.mvPolynomialIdentity_12 V.V.subtype ⟨x, hx⟩).symm
  rw [e]
  refine ⟨SetLike.coe_mem _, ?_⟩
  rw [V.polynomialIdentityEqResidue_4, hom_eval₂, aeval_def, eval₂_map, V.polynomialIdentityEqResidue_3 hx]
  congr 1

theorem comapEqOne {ι : Type} (s : Finset ι) (q : ι → K[X]) (h : ∃ i ∈ s, q i ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ∃ p : ι → W[X], (∀ i ∈ s, (p i).map W.subtype = C c⁻¹ * q i) ∧
      ∃ i ∈ s, ∃ n, (p i).coeff n = 1 := by
  classical
  obtain ⟨i0, hi0Impl, hq0Impl⟩ := h
  obtain ⟨n0, hn0Impl⟩ : ∃ n, (q i0).coeff n ≠ 0 := by
    by_contra! H; exact hq0Impl (Polynomial.ext fun n => by simp [H n])
  let T := s ×ˢ (s.biUnion fun i => (q i).support)
  have hT : (i0, n0) ∈ T :=
    Finset.mem_product.2 ⟨hi0Impl, Finset.mem_biUnion.2 ⟨i0, hi0Impl, mem_support_iff.2 hn0Impl⟩⟩
  obtain ⟨⟨i1Impl, n1⟩, h1, hmax⟩ := T.exists_max_image (fun a => W.valuation ((q a.1).coeff a.2)) ⟨_, hT⟩
  have hb : ∀ i ∈ s, ∀ n, W.valuation ((q i).coeff n) ≤ W.valuation ((q i1Impl).coeff n1) := by
    intro i hi n
    by_cases hn : (q i).coeff n = 0
    · rw [hn, map_zero]; exact zero_le
    · exact hmax (i, n) (Finset.mem_product.2 ⟨hi, Finset.mem_biUnion.2 ⟨i, hi, mem_support_iff.2 hn⟩⟩)
  have c0 : (q i1Impl).coeff n1 ≠ 0 := fun e =>
    hn0Impl ((Valuation.zero_iff _).1 (le_antisymm ((hmax _ hT).trans (by rw [e, map_zero])) zero_le))
  have v0 : W.valuation ((q i1Impl).coeff n1) ≠ 0 := (Valuation.ne_zero_iff _).2 c0
  have hl : ∀ i ∈ s, C ((q i1Impl).coeff n1)⁻¹ * q i ∈ lifts W.subtype := fun i hi =>
    (lifts_iff_coeff_lifts _).2 fun n => ⟨⟨((q i1Impl).coeff n1)⁻¹ * (q i).coeff n, (W.valuation_le_one_iff _).1 (by
      rw [map_mul, map_inv₀, inv_mul_le_iff₀ (zero_lt_iff.2 v0), mul_one]; exact hb i hi n)⟩,
      by rw [coeff_C_mul]; rfl⟩
  refine ⟨(q i1Impl).coeff n1, c0, fun i => if hi : i ∈ s then ((mem_lifts _).1 (hl i hi)).choose else 0,
    fun i hi => ?_, i1Impl, (Finset.mem_product.1 h1).1, n1, ?_⟩
  · simp only [dif_pos hi]; exact ((mem_lifts _).1 (hl i hi)).choose_spec
  · have hi1 := (Finset.mem_product.1 h1).1
    have := congrArg (fun r => r.coeff n1) ((mem_lifts _).1 (hl i1Impl hi1)).choose_spec
    simp only [coeff_map, coeff_C_mul] at this
    simp only [dif_pos hi1]
    exact Subtype.ext (this.trans (inv_mul_cancel₀ c0))

theorem cNeSubtype (q : K[X]) (hq : q ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ∃ p : W[X], p.map W.subtype = C c⁻¹ * q ∧ ∃ n, p.coeff n = 1 := by
  obtain ⟨c, c0, p, hp, ⟨⟩, -, n, hn⟩ :=
    comapEqOne (W := W) {()} (fun _ => q) ⟨(), Finset.mem_singleton_self _, hq⟩
  exact ⟨c, c0, p (), hp () (Finset.mem_singleton_self _), n, hn⟩

theorem xMembership_49 {x : L} (hx : Transcendental (ResidueField W) (V.polynomialIdentity x)) : x ∈ V.V := by
  by_contra h; rw [V.polynomialIdentityEqZero_3 h] at hx; exact hx isAlgebraic_zero

theorem valuationEqOne {x : L} (hx : Transcendental (ResidueField W) (V.polynomialIdentity x)) (p : W[X]) {n : ℕ}
    (hn : p.coeff n = 1) : V.V.valuation (aeval x (p.map W.subtype)) = 1 := by
  rw [← V.polynomialIdentityIffValuation_2, (aevalIdentity_108 V (xMembership_49 V hx) p).2]
  refine fun e => hx ⟨p.map (residue W), fun h0 => ?_, e⟩
  have := congrArg (fun r => r.coeff n) h0
  simp [coeff_map, hn] at this

theorem transcendentalIff [IsAlgClosed (ResidueField W)] (x : L) :
    MatrixAlgCondition K V.V x ↔ Transcendental (ResidueField W) (V.polynomialIdentity x) := by
  constructor
  · rintro ⟨hx, h⟩
    refine AlgebraicFunctionFields.V.transcendentalInProof_6 fun c e => ?_
    obtain ⟨a, rfl⟩ := residue_surjective c
    have hm : x - algebraMap K L a ∈ V.V := sub_mem hx ((V.above a).2 a.2)
    have : V.polynomialIdentity (x - algebraMap K L a) = 0 := by
      rw [V.redIdentity hx ((V.above a).2 a.2), V.polynomialIdentityEqAlgebraMap, e, sub_self]
    rw [V.aevalAevalEqZero hm] at this
    exact absurd (h a) (not_le.2 this)
  · intro h
    have hxV := xMembership_49 V h
    refine ⟨hxV, fun a => ?_⟩
    by_cases ha : a ∈ W
    · lift a to W using ha
      have hNeInProof : V.polynomialIdentity (x - algebraMap K L a) ≠ 0 := by
        rw [V.redIdentity hxV ((V.above a).2 a.2), V.polynomialIdentityEqAlgebraMap, sub_ne_zero]
        exact fun e => h (e ▸ isAlgebraic_algebraMap _)
      exact (V.polynomialIdentityIffValuation_2.1 hNeInProof).ge
    · have hvImpl : 1 < V.V.valuation (algebraMap K L a) := by
        rw [← not_le, V.V.valuation_le_one_iff]; exact fun c => ha ((V.above a).1 c)
      have hxv : V.V.valuation x ≤ 1 := (V.V.valuation_le_one_iff _).2 hxV
      rw [Valuation.map_sub_swap, sub_eq_add_neg,
        Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg]; exact hxv.trans_lt hvImpl)]
      exact hvImpl.le

theorem cNeValuation [IsAlgClosed (ResidueField W)] {x : L} (hx : MatrixAlgCondition K V.V x) (q : K[X]) (hq : q ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ V.V.valuation (aeval x q) = V.V.valuation (algebraMap K L c) ∧
      ∀ n, W.valuation (q.coeff n) ≤ W.valuation c := by
  obtain ⟨c, c0, p, hp, n, hn⟩ := cNeSubtype (W := W) q hq
  have hq' : q = C c * p.map W.subtype := by
    rw [hp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ c0, C_1, one_mul]
  refine ⟨c, c0, ?_, fun m => ?_⟩
  · rw [hq', map_mul, aeval_C, map_mul, valuationEqOne V ((transcendentalIff V x).1 hx) p hn, mul_one]
  · have e : ((p.coeff m : W) : K) = c⁻¹ * q.coeff m := by
      have := congrArg (fun r => r.coeff m) hp
      simpa [coeff_map, coeff_C_mul] using this
    have h1 : W.valuation (c⁻¹ * q.coeff m) ≤ 1 :=
      (W.valuation_le_one_iff _).2 (by rw [← e]; exact (p.coeff m).2)
    rwa [map_mul, map_inv₀, inv_mul_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 c0)), mul_one] at h1

theorem transcendentalInProof_19 [IsAlgClosed (ResidueField W)] {x : L} (hx : MatrixAlgCondition K V.V x) : Transcendental K x := by
  rintro ⟨q, hq, e⟩
  obtain ⟨c, c0, h, -⟩ := cNeValuation V hx q hq
  rw [e, map_zero, eq_comm, Valuation.zero_iff, map_eq_zero] at h
  exact c0 h

theorem algebraicIndependentIdentity [IsAlgClosed (ResidueField W)] {x : L} (hx : MatrixAlgCondition K V.V x) (q : K[X]) :
    aeval x q ∈ V.V ↔ ∀ n, q.coeff n ∈ W := by
  constructor
  · intro h n
    by_contra hn
    have hq : q ≠ 0 := by rintro rfl; exact hn (by simp)
    obtain ⟨c, -, hvImpl, hb⟩ := cNeValuation V hx q hq
    have hc : c ∉ W := fun hc =>
      hn ((W.valuation_le_one_iff _).1 ((hb n).trans ((W.valuation_le_one_iff _).2 hc)))
    exact hc ((V.above c).1 ((V.V.valuation_le_one_iff _).1 (by rw [← hvImpl]; exact (V.V.valuation_le_one_iff _).2 h)))
  · intro h
    obtain ⟨p, rfl⟩ := (mem_lifts (f := W.subtype) q).1
      ((lifts_iff_coeff_lifts (f := W.subtype) q).2 fun n => Set.mem_range.2 ⟨⟨_, h n⟩, rfl⟩)
    exact (aevalIdentity_108 V hx.1 p).1

end Arithmetic.FunctionFieldValuations.ResidueFieldResidueTheory
