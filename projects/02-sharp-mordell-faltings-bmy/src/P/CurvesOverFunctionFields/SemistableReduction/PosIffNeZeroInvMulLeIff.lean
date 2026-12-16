import P.CurvesOverFunctionFields.SemistableReduction.AlgebraMapIff

noncomputable section

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {b : Valuation Ω ℝ≥0}
  {S : FintFieldAlgRedData L} {V : ValuationRedRedData F S} {β : S.endInProof}

theorem sNeMax {d e t : Ω} (hd : d ≠ 0) (ht : b t ≤ b e) :
    ∃ s : Ω, s ≠ 0 ∧ max (b (s * d)) (b (s * e)) = 1 ∧ b (s * t) ≤ 1 := by
  have hbdImpl : b d ≠ 0 := (Valuation.ne_zero_iff b).2 hd
  by_cases h : b d ≤ b e
  · have hbe : b e ≠ 0 := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 hbdImpl) h)
    have he : e ≠ 0 := (Valuation.ne_zero_iff b).1 hbe
    refine ⟨e⁻¹, inv_ne_zero he, ?_, ?_⟩
    · rw [map_mul, map_mul, map_inv₀, inv_mul_cancel₀ hbe]
      exact max_eq_right (by rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 hbe), mul_one]; exact h)
    · rw [map_mul, map_inv₀, inv_mul_le_iff₀ (pos_iff_ne_zero.2 hbe), mul_one]; exact ht
  · rw [not_le] at h
    refine ⟨d⁻¹, inv_ne_zero hd, ?_, ?_⟩
    · rw [map_mul, map_mul, map_inv₀, inv_mul_cancel₀ hbdImpl]
      exact max_eq_left (by rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 hbdImpl), mul_one]; exact h.le)
    · rw [map_mul, map_inv₀, inv_mul_le_iff₀ (pos_iff_ne_zero.2 hbdImpl), mul_one]; exact ht.trans h.le

theorem algebraMapEqMax_3 {w : Valuation F ℝ≥0} {z : F} (hz : ∀ c, w (algebraMap Ω F c) = b c ∧
    w (z - algebraMap Ω F c) = max 1 (b c)) {u e : Ω} (hu : u ≠ 0) :
    w (algebraMap Ω F u * z + algebraMap Ω F e) = max (b u) (b e) := by
  have hbu : b u ≠ 0 := (Valuation.ne_zero_iff b).2 hu
  have h1 : algebraMap Ω F u * z + algebraMap Ω F e = algebraMap Ω F u * (z - algebraMap Ω F (-(e / u))) := by
    rw [map_neg, sub_neg_eq_add, mul_add, ← map_mul, mul_div_cancel₀ _ hu]
  rw [h1, map_mul, (hz u).1, (hz _).2, mul_max_of_nonneg _ _ zero_le, mul_one, Valuation.map_neg,
    map_div₀, mul_div_cancel₀ _ hbu]

theorem algebraMapBound_31 (hC : CardInjectiveSupportMonomialPrimes) (hb : ValuationCharCharZeroOffDiagData L b) (hV : ValuationAlgebraMapInjRedData b V) {z : F}
    (hz : ∀ c, V.v β.1 (algebraMap Ω F c) = b c ∧ V.v β.1 (z - algebraMap Ω F c) = max 1 (b c))
    (hX : ¬V.CoeffEvalCondition z β) {u e : Ω} (hu : u ≠ 0) (maxInProof_112 : max (b u) (b e) = 1) :
    V.v β.1 (algebraMap Ω F u * z + algebraMap Ω F e)⁻¹ ≤ 1 ∧
      V.CoeffEvalCondition (algebraMap Ω F u * z + algebraMap Ω F e)⁻¹ β := by
  set w := algebraMap Ω F u * z + algebraMap Ω F e with hw
  have hw1 : V.v β.1 w = 1 := by rw [hw, algebraMapEqMax_3 hz hu, maxInProof_112]
  have hz1Impl : V.v β.1 z = 1 := by simpa using (hz 0).2
  by_cases hu1 : b u < 1
  · have he : b e = 1 := by
      rcases max_choice (b u) (b e) with h | h <;> rw [h] at maxInProof_112
      · exact absurd maxInProof_112 (ne_of_lt hu1)
      · exact maxInProof_112
    have ht : V.AevalNormCondition β (algebraMap Ω F u * z) :=
      inlInProof_25 hV (by rw [map_mul, hV.ext, hz1Impl, mul_one]; exact hu1)
    have hreg : V.v β.1 w ≤ 1 ∧ V.CoeffEvalCondition w β :=
      dimInProof_7 hC hV ⟨ht.1, leTransInProof_3 ht⟩ (algebraMapBound_6 hC hb hV he.le)
    refine (addDistinct hC hV hreg fun hvw => ?_).2.2
    have h2 := redIdentityUnfoldVAdd hC hV hvw ht
    rw [hw, add_sub_cancel_left, algebraMapIff_9 hC hb hV] at h2
    exact absurd he (ne_of_lt h2)
  · have hu' : b u = 1 := le_antisymm (maxInProof_112 ▸ le_max_left _ _) (not_lt.1 hu1)
    have hnr : ¬V.CoeffEvalCondition w β := by
      intro hr
      apply hX
      have hz' : z = algebraMap Ω F u⁻¹ * (w + algebraMap Ω F (-e)) := by
        rw [hw, map_neg, add_neg_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hu, map_one, one_mul]
      have hbe : b (-e) ≤ 1 := by rw [Valuation.map_neg]; exact maxInProof_112 ▸ le_max_right _ _
      rw [hz']
      exact (polynomialIdentity_5 hC hV (algebraMapBound_6 hC hb hV (by rw [map_inv₀, hu', inv_one]))
        (dimInProof_7 hC hV ⟨hw1.le, hr⟩ (algebraMapBound_6 hC hb hV hbe))).2
    have h := redInr hC hV hw1 hnr
    exact ⟨h.1, leTransInProof_3 h⟩

theorem hKHa : ArithmeticCondition_251 := by
  intro hC hK L Ω F _ _ _ _ _ _ b S V hb hV x B p β hp π₀ hπ₀ hzx hX π hπ
  have hK' := hK L Ω F b S V hb hV
  obtain ⟨ha, ha', hNeInProof⟩ := Finset.mem_offDiag.1 hπ₀
  have hd : π₀.2 - π₀.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hNeInProof)
  have hz := hK'.offDiagInProof_2 β.1
  have hValueEqZero_22 : ¬V.CoeffEvalCondition (V.z β.1) β := by
    unfold ValuationRedRedData.CoeffEvalCondition; rw [(hV.frame β.1).2]; exact hX
  have ht : b (π.2 - π.1) ≤ b (π₀.1 - p π) := by
    rw [Valuation.map_sub_swap b π₀.1]; exact hp.off π hπ π₀.1 ha
  obtain ⟨s, hs, hmax, hst⟩ := sNeMax (b := b) hd ht
  have hsdImpl : s * (π₀.2 - π₀.1) ≠ 0 := mul_ne_zero hs hd
  have hx : x = algebraMap Ω F (π₀.2 - π₀.1) * V.z β.1 + algebraMap Ω F π₀.1 := by
    rw [hzx, metricStrictBound, mul_div_cancel₀ _ ((_root_.map_ne_zero _).2 hd), sub_add_cancel]
  have hpr : algebraMapInProof_19 x p π = algebraMap Ω F (s * (π.2 - π.1)) *
      (algebraMap Ω F (s * (π₀.2 - π₀.1)) * V.z β.1 + algebraMap Ω F (s * (π₀.1 - p π)))⁻¹ := by
    have hs' : algebraMap Ω F s ≠ 0 := (_root_.map_ne_zero _).2 hs
    have h1 : algebraMap Ω F (s * (π₀.2 - π₀.1)) * V.z β.1 + algebraMap Ω F (s * (π₀.1 - p π)) =
        algebraMap Ω F s * (x - algebraMap Ω F (p π)) := by
      rw [hx]; simp only [map_mul, map_sub]; ring
    rw [h1, algebraMapInProof_19, map_mul, mul_inv, div_eq_mul_inv, ← mul_assoc, mul_assoc (algebraMap Ω F s),
      mul_comm _ (algebraMap Ω F s)⁻¹, ← mul_assoc, mul_inv_cancel₀ hs', one_mul]
  rw [ValuationRedRedData.CoeffEvalCondition, hpr]
  exact (polynomialIdentity_5 hC hV (algebraMapBound_6 hC hb hV hst) (algebraMapBound_31 hC hb hV hz hValueEqZero_22 hsdImpl hmax)).2

end Arithmetic.FunctionFieldCurves.NodalReduction
