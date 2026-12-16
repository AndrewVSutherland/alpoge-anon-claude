module
public import P.FaltingsHeightBounds.GaussValuationResidues.ValuationFinrankCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual.Lift
open scoped NNReal

variable {F : Type} [Field F] [Algebra AlgebraicClosureCarrier F]

private lemma existsLevelMapZpow {s : FieldPointAbsoluteValueStrictData} {v : Valuation F ℝ≥0} (hvImpl : ArithmeticCondition_4 s v) (x : F) :
    ∃ a : AlgebraicClosureCarrier, s.v a = v x ∧ (a = 0 ↔ x = 0) := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx], by simp [hx]⟩
  obtain ⟨K, π, hS, -, hValueNeZero, -, hK⟩ := hvImpl.level {x}
  obtain ⟨n, hn⟩ := hK x (hS (by simp)) hx
  exact ⟨π ^ n, by rw [map_zpow₀, hn], ⟨fun h => absurd h (zpow_ne_zero n hValueNeZero), fun h => absurd h hx⟩⟩

private lemma valuationLeOne_42 {s : FieldPointAbsoluteValueStrictData} {v : Valuation F ℝ≥0} (hvImpl : ArithmeticCondition_4 s v) {c e : AlgebraicClosureCarrier} (hc : s.v c ≤ 1)
    (he : s.v e ≤ 1) {x : F} (hx : v (x - algebraMap AlgebraicClosureCarrier F e) ≤ s.v c) : v x ≤ 1 := by
  have : x = (x - algebraMap AlgebraicClosureCarrier F e) + algebraMap AlgebraicClosureCarrier F e := by ring
  rw [this]
  exact (Valuation.map_add _ _ _).trans (max_le (hx.trans hc) (by rw [hvImpl.const]; exact he))

private lemma bEqOne {x y : ℝ≥0} (hx : x ≤ 1) (hy : y ≤ 1) (h : x * y = 1) : x = 1 := by
  refine le_antisymm hx ?_
  by_contra hlt
  push_neg at hlt
  have : x * y ≤ x := mul_le_of_le_one_right (by positivity) hy
  rw [h] at this
  exact absurd (this.trans_lt hlt) (lt_irrefl 1)

public theorem placeAlgebraMap_2 : ValuationCondition_30 := by
  classical
  intro distCone _ numInProof_5 F _ _ s v g T ψ f c r hT hψ hf hr hc hc1
  have hP := hT.place
  have hA0Impl : ∀ x : AlgebraicClosureCarrier, x ≠ 0 → algebraMap AlgebraicClosureCarrier F x ≠ 0 := fun x hx => (map_ne_zero (algebraMap AlgebraicClosureCarrier F)).2 hx
  obtain ⟨a, ha, ha0⟩ := existsLevelMapZpow hP ψ
  have hIdealEqHa : a ≠ 0 := fun h => hψ (ha0.1 h)
  obtain ⟨b, hb, hb0Impl⟩ := existsLevelMapZpow hP (f - 1)
  obtain ⟨u, hwu, hu⟩ : ∃ u, f - 1 = algebraMap AlgebraicClosureCarrier F b * u ∧ v u ≤ 1 := by
    by_cases h : b = 0
    · exact ⟨0, by simp [hb0Impl.1 h], by simp⟩
    refine ⟨(f - 1) / algebraMap AlgebraicClosureCarrier F b, by rw [mul_div_cancel₀ _ (hA0Impl b h)], ?_⟩
    rw [map_div₀, hP.const, hb]
    exact div_self_le_one _
  have hAnalyticAtEqContDiffAtImplicit : v (ψ / algebraMap AlgebraicClosureCarrier F a) ≤ 1 := by
    rw [map_div₀, hP.const, ha]; exact div_self_le_one _
  have hSubmoduleDepEqBy_3 : v (algebraMap AlgebraicClosureCarrier F a / ψ) ≤ 1 := by
    rw [map_div₀, hP.const, ha]; exact div_self_le_one _
  obtain ⟨v', t, hv', hfr, hS⟩ := numInProof_5 F s v g T {u, ψ / algebraMap AlgebraicClosureCarrier F a, algebraMap AlgebraicClosureCarrier F a / ψ} c hT
    (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption) hc hc1
  obtain ⟨auImpl, hDivSelfLeOne, hau⟩ := hS u (by simp)
  obtain ⟨a1, hAlgebraMap_9, ha1Impl⟩ := hS (ψ / algebraMap AlgebraicClosureCarrier F a) (by simp)
  obtain ⟨a2, hAlgebraMap_16, ha2Impl⟩ := hS (algebraMap AlgebraicClosureCarrier F a / ψ) (by simp)
  have h1 := valuationLeOne_42 hv' hc1.le hAlgebraMap_9 ha1Impl
  have h2 := valuationLeOne_42 hv' hc1.le hAlgebraMap_16 ha2Impl
  have hprodImpl : v' (ψ / algebraMap AlgebraicClosureCarrier F a) * v' (algebraMap AlgebraicClosureCarrier F a / ψ) = 1 := by
    rw [← map_mul, show ψ / algebraMap AlgebraicClosureCarrier F a * (algebraMap AlgebraicClosureCarrier F a / ψ) = 1 by
      field_simp [hA0Impl a hIdealEqHa, hψ], map_one]
  have hψ' : v' ψ = v ψ := by
    have h3 := bEqOne h1 h2 hprodImpl
    rw [map_div₀, hv'.const, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hIdealEqHa)] at h3
    rw [h3, ha]
  have hMulEqBy_246 : s.v (b * auImpl) ≤ r := by
    rw [map_mul, hb]
    exact (mul_le_of_le_one_right (by positivity) hDivSelfLeOne : v (f - 1) * s.v auImpl ≤ v (f - 1)).trans hf
  have hunit : s.v (1 + b * auImpl) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left, map_one]
    rw [map_one]; exact hMulEqBy_246.trans_lt hr
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (1 + b * auImpl) s.prime.pos
  have hk0Impl : k ≠ 0 := by
    rintro rfl
    rw [zero_pow s.prime.ne_zero] at hk
    rw [← hk, map_zero] at hunit
    exact zero_ne_one hunit
  have hK0 : (1 + b * auImpl) ≠ 0 := by rw [← hk]; exact pow_ne_zero _ hk0Impl
  refine ⟨v', _, k, hv', hfr, ?_, hψ', hk0Impl, ?_⟩
  · have key := (distCone AlgebraicClosureCarrier F g (fun i => (T i - algebraMap AlgebraicClosureCarrier F (t i)) / algebraMap AlgebraicClosureCarrier F c)).1 ψ T
      (Matrix.diagonal fun _ => algebraMap AlgebraicClosureCarrier F c) (by
        intro i
        simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        have hTi : T i = c • ((T i - algebraMap AlgebraicClosureCarrier F (t i)) / algebraMap AlgebraicClosureCarrier F c) + algebraMap AlgebraicClosureCarrier F (t i) := by
          rw [Algebra.smul_def]; field_simp [hA0Impl c hc]; ring
        conv_lhs => rw [hTi]
        rw [map_add, Derivation.map_algebraMap, add_zero, Derivation.map_smul, algebraMap_smul])
    rw [key, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · have hf' : f = 1 + algebraMap AlgebraicClosureCarrier F b * u := by linear_combination hwu
    have hKpImpl : algebraMap AlgebraicClosureCarrier F k ^ s.p = algebraMap AlgebraicClosureCarrier F (1 + b * auImpl) := by rw [← map_pow, hk]
    have hK : algebraMap AlgebraicClosureCarrier F (1 + b * auImpl) ≠ 0 := hA0Impl _ hK0
    have : f / algebraMap AlgebraicClosureCarrier F k ^ s.p - 1 =
        algebraMap AlgebraicClosureCarrier F b * (u - algebraMap AlgebraicClosureCarrier F auImpl) / algebraMap AlgebraicClosureCarrier F (1 + b * auImpl) := by
      rw [hKpImpl, hf']
      rw [map_add, map_one, map_mul] at hK ⊢
      field_simp
      ring
    rw [this, map_div₀, map_mul, hv'.const, hv'.const,   hunit, div_one, hb]
    exact mul_le_mul' hf hau

end Arithmetic.AbelianHeights.Dual.Lift
