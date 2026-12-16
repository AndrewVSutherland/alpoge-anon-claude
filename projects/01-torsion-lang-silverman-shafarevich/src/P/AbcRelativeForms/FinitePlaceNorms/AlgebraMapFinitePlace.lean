import P.AbcRelativeForms.FinitePlaceNorms.BelowFinitePlace

noncomputable section
namespace Arithmetic.RelativeForm
open NumberField Module Arithmetic.One Arithmetic.AllDegreesForm
open AbcStatement (ht logarithmicRadical)

namespace ArithmeticRelativeFormCondition_18

theorem submoduleLeOne {F : Type} [Field F] [NumberField F] (P : FinitePlace F) (n : ℕ) : P (n : F) ≤ 1 := by
  have hna : IsNonarchimedean (fun x : F => P x) := fun x y => FinitePlace.add_le P x y
  exact IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna

theorem expEqOne_8 {F : Type} [Field F] [NumberField F] (valuationAlgebraMap_6 : FInProof_3) (P : FinitePlace F) {z : F}
    (hz : z ≠ 0) (hN : 0 < (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ)) :
    P z * Real.exp (order P z * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal)) = 1 := by
  rw [(valuationAlgebraMap_6 F P).1 z hz, mul_comm (order P z : ℝ), ← Real.rpow_def_of_pos hN, Real.rpow_intCast, zpow_neg]
  exact inv_mul_cancel₀ (zpow_ne_zero _ hN.ne')


theorem logBound_52 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (valuationAlgebraMap_6 : FInProof_3) (hRP : NumberFieldFinitePlaceCondition_14) (d : ℕ) (x₀ y : F) (e : FinitePlace F → ℤ) (P : FinitePlace F) (π : k)
    (hπ : algebraMap k F π ≠ 0) (he : order P (algebraMap k F π) = e P)
    (hA : P y * P (algebraMap k F π) ≤
      (4 * d * 4 ^ d * max 1 (P (d.factorial : F))⁻¹) ^ d * min (P x₀) (P (1 - x₀)))
    (hB : ∀ q : ℕ, q.Prime → d < q → P q < 1 →
      P y * P (algebraMap k F π) ≤ min (P x₀) (P (1 - x₀)) ∧ (P x₀ = 1 → P y * P (algebraMap k F π) < 1)) :
    P y ≤ Real.exp (factorialLog d x₀ e P) * min (P x₀) (P (1 - x₀)) := by
  obtain ⟨q, hq, realInProof_31, -, hNatDegreeBound⟩ := hRP F P
  set N : ℝ := (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) with hXIdentity_2
  have hN : 0 < N := lt_of_lt_of_le (by exact_mod_cast hq.pos) hNatDegreeBound
  set E : ℝ := Real.exp (e P * Real.log N) with hBallIdentity_2
  have hEMembership : P (algebraMap k F π) * E = 1 := by
    rw [hBallIdentity_2, ← he]; exact expEqOne_8 valuationAlgebraMap_6 P hπ hN
  have hE : 0 < E := Real.exp_pos _
  have hy : P y = P y * P (algebraMap k F π) * E := by rw [mul_assoc, hEMembership, mul_one]
  by_cases h : P (d.factorial : F) = 1
  · have hDLtQ : d < q := by
      by_contra h'
      obtain ⟨m, hm⟩ := Nat.dvd_factorial hq.pos (not_lt.1 h')
      have hprodImpl : P (d.factorial : F) = P q * P m := by rw [hm]; push_cast; exact map_mul P _ _
      have := mul_le_of_le_one_right (apply_nonneg P (q : F)) (submoduleLeOne P m)
      linarith
    obtain ⟨h1, h2⟩ := hB q hq hDLtQ realInProof_31
    by_cases hc : P x₀ = 1 ∧ P (1 - x₀) = 1
    · have hlt := h2 hc.1
      have hstepImpl : P (y * algebraMap k F π) * N ≤ P 1 :=
        (valuationAlgebraMap_6 F P).2 _ 1 one_ne_zero (by rw [map_mul, map_one]; exact hlt)
      rw [map_mul, map_one] at hstepImpl
      have hPowLeJ_5 : Real.exp (factorialLog d x₀ e P) = E * N⁻¹ := by
        simp only [factorialLog, h, hc, and_self, ite_true]
        rw [← hXIdentity_2, hBallIdentity_2, ← Real.exp_log (inv_pos.2 hN), ← Real.exp_add, Real.log_inv]
        ring_nf
      rw [hPowLeJ_5, hc.1, hc.2, min_self, mul_one]
      calc P y = (P y * P (algebraMap k F π) * N) * (E * N⁻¹) := by
              rw [show P y * P (algebraMap k F π) * N * (E * N⁻¹) = P y * P (algebraMap k F π) * E * (N * N⁻¹)
                by ring, mul_inv_cancel₀ hN.ne', mul_one, ← hy]
        _ ≤ 1 * (E * N⁻¹) := mul_le_mul_of_nonneg_right hstepImpl (by positivity)
        _ = E * N⁻¹ := one_mul _
    · have hPowLeJ_5 : factorialLog d x₀ e P = e P * Real.log N := by
        simp only [factorialLog, h, hc, ite_true, ite_false]; ring
      rw [hPowLeJ_5, ← hBallIdentity_2, hy, mul_comm E]
      exact mul_le_mul_of_nonneg_right h1 hE.le
  · have hpos : 0 < P (d.factorial : F) :=
      FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 d.factorial_ne_zero)
    have hlt : P (d.factorial : F) < 1 := lt_of_le_of_ne (submoduleLeOne P _) h
    have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · exact absurd (by simp [h0]) h
      · exact h0
    have hmax : max 1 (P (d.factorial : F))⁻¹ = (P (d.factorial : F))⁻¹ :=
      max_eq_right ((one_le_inv₀ hpos).2 hlt.le)
    have hToRealEqENNReal : (0 : ℝ) < 4 * d * 4 ^ d := by positivity
    have hPowLeJ_5 : Real.exp (factorialLog d x₀ e P) = E * ((4 * d * 4 ^ d) * (P (d.factorial : F))⁻¹) ^ d := by
      simp only [factorialLog, h, ite_false]
      rw [Real.exp_sub, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hToRealEqENNReal,
        Real.exp_log hpos, ← hXIdentity_2, hBallIdentity_2]
      ring
    rw [hmax] at hA
    rw [hPowLeJ_5, hy, mul_comm E, mul_assoc _ E, mul_comm E, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hA hE.le

end ArithmeticRelativeFormCondition_18

open ArithmeticRelativeFormCondition_18 in
theorem algebraMapFinitePlace : ArithmeticRelativeFormCondition_18 := by
  intro logHeightInProof_8 valuationAlgebraMap_6 hRP orderInProof_40 hBallMembership_2 hTS hBallMembership k F _ _ _ _ _ d x₀ hd hx0 hx1
  choose w hw using (logHeightInProof_8 k F (algebraMap k F)).1
  choose π hπ using (logHeightInProof_8 k F (algebraMap k F)).2.2
  set e : FinitePlace F → ℤ := fun P => order P (algebraMap k F (π (w P)))
  have hU : FinitePlaceOrderCondition k e := fun P => ⟨w P, π (w P), hw P, hπ (w P), rfl⟩
  have hfin := hBallMembership k F d x₀ e hx0 hx1 hU
  refine ⟨hfin.toFinset, factorialLog d x₀ e, ?_, ?_, ?_⟩
  · intro P hP
    simpa using hP
  · have h1 := hTS k F d x₀ e hfin.toFinset hx0 hx1 hU
    have h2 := hBallMembership_2 k F d x₀ e hfin.toFinset hU
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun P => P (d.factorial : F) = 1)]
    have hsplit : (finrank ℚ F : ℝ) * (logarithmicRadical x₀ + cfInProof F + 10 * ((d : ℝ) + 1) ^ 3) =
        finrank ℚ F * (logarithmicRadical x₀ + cfInProof F) + finrank ℚ F * (10 * ((d : ℝ) + 1) ^ 3) := by ring
    rw [hsplit]
    exact add_le_add h1 h2
  · intro P w' u c e' coeEvalRingHom lmulCharpoly_4 hc hsym
    have hw' : w' = w P := (logHeightInProof_8 k F (algebraMap k F)).2.1 P w' (w P) coeEvalRingHom (hw P)
    subst hw'
    have hValueNeZero : π (w P) ≠ 0 := by
      intro h0
      have := hπ (w P)
      rw [h0] at this
      simp [order] at this
    obtain ⟨hA, hB⟩ := orderInProof_40 k F d x₀ P (w P) (π (w P)) u c e' hd hx0 hx1 (hw P) (hπ (w P)) lmulCharpoly_4 hc hsym
    exact logBound_52 valuationAlgebraMap_6 hRP d x₀ (valuationIdentity_5 x₀ u) e P (π (w P)) ((map_ne_zero _).2 hValueNeZero) rfl hA hB

end Arithmetic.RelativeForm
