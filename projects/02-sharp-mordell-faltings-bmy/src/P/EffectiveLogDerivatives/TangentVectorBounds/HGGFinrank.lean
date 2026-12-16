import P.EffectiveLogDerivatives.TangentVectorBounds.Chart2
import P.EffectiveLogDerivatives.TangentVectorBounds.SumBound
import P.EffectiveLogDerivatives.TangentVectorBounds.DsimpDIdentity
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

noncomputable section

namespace Arithmetic.TangentVectorBounds

open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.UltrafilterLogDerivatives.mvPolynomialMatrix
open Fintype (card)

open FinitePlaceLiftTheory in
theorem hGGFinrank : LiftCondition_229 := by
  intro absoluteValueInProof_13 G G' hGG' hLP ofSymmApply g ι F _ _ _ x hι hd hx
  have hG := hGG'.1
  have hd0Impl : 0 < finrank ℚ F := Module.finrank_pos
  have hg1 : 1 ≤ g := hd0Impl.trans_le hd
  obtain ⟨s, hsG, u, hT, hSp, -, hValuationIdentity_2⟩ := ofSymmApply g ι F x hι hd hx
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, (∑ l, ht (x l)) / ((g : ℝ) + 1) = Λ := ⟨_, rfl⟩
  rw [hΛ] at hValuationIdentity_2
  obtain ⟨n, hn, hV0⟩ := existsSubmoduleSnoc u g hι
  obtain ⟨V, hV⟩ : ∃ V : ι → F, ∀ l, V l = ∑ a : Fin s, (n : F) ^ (a : ℕ) * u a l := ⟨_, fun _ => rfl⟩
  refine ⟨V, fun p hp hp0 => ?_, fun l => ?_, fun aI idealValuationSubring_2 => ?_⟩
  ·
    have h := fun a => hT a p hp hp0
    unfold differentiableOnGtFderiv at h ⊢
    simp only [hV, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [show ∑ l, (n : F) ^ (a : ℕ) * u a l * aeval x (pderiv l p) =
        (n : F) ^ (a : ℕ) * ∑ l, u a l * aeval x (pderiv l p) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, h a, mul_zero]
  ·
    by_cases hc : ∃ a, u a l ≠ 0
    · exact Or.inl (by rw [hV]; exact hV0 l hc)
    · right
      rcases hSp 1 hg1 (fun _ => l) with hE | coeFinsetProd_2
      · have h1 : G g ≤ G^[1] g := by rw [Function.iterate_one]
        have h2 := Lift.le hGG' (hG.powBoundInProof_4 h1) (by norm_num)
        exact ((hLP (G g) F (x l)).2 hE).trans (by exact_mod_cast h2)
      · exfalso
        obtain ⟨a, ha⟩ := Function.ne_iff.1 (coeFinsetProd_2.ne_zero 0)
        exact hc ⟨a, by simpa using ha⟩
  obtain ⟨hPowEqMapPow, minAnalyticAt, hHGG_16, hHGG_24⟩ := absoluteValueInProof_13 F
  have hNeInProof : (finrank ℚ F : ℝ) ≠ 0 := by positivity
  have hValueNonneg_23 : 0 ≤ Λ := by
    rw [← hΛ]
    refine div_nonneg (Finset.sum_nonneg fun l _ => ?_) (by positivity)
    unfold ht
    positivity
  have hD : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  set B : ℝ := ((s : ℝ) + 1) * ((g : ℝ) * s + 1) ^ s with hB
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le (by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)])
    (one_le_pow₀ (by nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s), (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]))
  have hnB : ∀ a : Fin s, (n : ℝ) ^ (a : ℕ) ≤ ((g : ℝ) * s + 1) ^ s := fun a => by
    have hn' : (n : ℝ) ≤ (g : ℝ) * s + 1 := by exact_mod_cast (by omega : n ≤ g * s + 1)
    calc (n : ℝ) ^ (a : ℕ) ≤ ((g : ℝ) * s + 1) ^ (a : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hn' _
      _ ≤ ((g : ℝ) * s + 1) ^ s := pow_le_pow_right₀ (by nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s),
          (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]) a.2.le
  have hinf : ∀ v : InfinitePlace F, Real.log (v (V (aI v) / x (aI v))) ≤ Real.log B + Λ := fun v => by
    refine logBound_409 (by positivity) hB1 hValueNonneg_23 ?_
    have e : V (aI v) / x (aI v) = ∑ a : Fin s, (n : F) ^ (a : ℕ) * (u a (aI v) / x (aI v)) := by
      rw [hV, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    calc v (∑ a : Fin s, (n : F) ^ (a : ℕ) * (u a (aI v) / x (aI v)))
        ≤ ∑ a : Fin s, v ((n : F) ^ (a : ℕ) * (u a (aI v) / x (aI v))) := v.1.sum_le _ _
      _ ≤ ∑ _a : Fin s, ((g : ℝ) * s + 1) ^ s * Real.exp Λ := Finset.sum_le_sum fun a _ => by
          rw [map_mul, map_pow, InfinitePlace.map_natCast]
          exact mul_le_mul (hnB a) (hValuationIdentity_2.1 v a (aI v)) (by positivity) (by positivity)
      _ = s * (((g : ℝ) * s + 1) ^ s * Real.exp Λ) := by simp
      _ ≤ B * Real.exp Λ := by
          rw [hB, mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  simp only [infinitePlaceMult]
  refine le_trans (add_le_add (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg _))
    (sumBound_75 hD hHGG_24 fun w => ?_)) ?_
  ·
    obtain ⟨hn0Impl, hwr, hLogBound_45, hlt⟩ := hHGG_16 w
    haveI := Fact.mk (hPowEqMapPow w).2
    have hwq : w (((hPowEqMapPow w : ℕ) : ℚ) : F) < 1 := by
      rw [hwr, padicNorm.padicNorm_p_of_prime]
      push_cast
      exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast (hPowEqMapPow w).2.one_lt)) hn0Impl.ne'
    rw [Rat.cast_natCast] at hwq
    obtain ⟨ρ, hBoundedDegreeIdentity_4, hAevalGt_3⟩ := hValuationIdentity_2.2 (hPowEqMapPow w)
    obtain ⟨c, hc1, hc2Impl, hc3⟩ := hAevalGt_3 w hwq (idealValuationSubring_2 w)
    have hN1 : (1 : ℝ) ≤ Ideal.absNorm w.maximalIdeal.asIdeal := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h => w.maximalIdeal.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
    have idealAbsNorm_17 : (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ ((hPowEqMapPow w : ℕ) : ℝ) ^ minAnalyticAt w := by exact_mod_cast hLogBound_45
    have hnatImpl : ∀ a : Fin s, w ((n : F) ^ (a : ℕ)) ≤ 1 := fun a => by
      rw [map_pow]
      refine pow_le_one₀ (by positivity) ?_
      have := NumberFieldPrimesCondition_5.oneBound_23 hwr (x := (n : ℚ)) (by exact_mod_cast padicNorm.of_nat (p := (hPowEqMapPow w : ℕ)) n)
      rwa [Rat.cast_natCast] at this
    have hLamBound_4 : ∀ a, w ((ρ a : ℚ) : F) ≤ ((hPowEqMapPow w : ℕ) : ℝ) ^ minAnalyticAt w := fun a => by
      rw [hwr]
      exact pow_le_pow_left₀ (by exact_mod_cast padicNorm.nonneg _) (by exact_mod_cast hBoundedDegreeIdentity_4 a) _
    have e : V (idealValuationSubring_2 w) / x (idealValuationSubring_2 w) = ∑ a : Fin s, (n : F) ^ (a : ℕ) * (u a (idealValuationSubring_2 w) / x (idealValuationSubring_2 w) - c * ρ a) +
        c * ∑ a : Fin s, (n : F) ^ (a : ℕ) * (ρ a : F) := by
      rw [hV, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hy : w (V (idealValuationSubring_2 w) / x (idealValuationSubring_2 w)) ≤ max 1 (w c * ((hPowEqMapPow w : ℕ) : ℝ) ^ minAnalyticAt w) := by
      rw [e]
      refine (w.add_le _ _).trans (max_le_max ?_ ?_)
      · refine NumberFieldPrimesCondition_5.infinitePlaceLeLogHeight w _ _ zero_le_one fun a _ => ?_
        rw [map_mul]
        exact mul_le_one₀ (hnatImpl a) (by positivity) (hc3 a)
      · rw [map_mul]
        refine mul_le_mul_of_nonneg_left (NumberFieldPrimesCondition_5.infinitePlaceLeLogHeight w _ _ (by positivity) fun a _ => ?_) (by positivity)
        rw [map_mul]
        calc w ((n : F) ^ (a : ℕ)) * w ((ρ a : ℚ) : F) ≤ 1 * ((hPowEqMapPow w : ℕ) : ℝ) ^ minAnalyticAt w :=
              mul_le_mul (hnatImpl a) (hLamBound_4 a) (by positivity) zero_le_one
          _ = _ := one_mul _
    try beta_reduce
    rw [← Real.log_pow]
    exact finitePlaceLeLog _ (by positivity) hy (by positivity) hc1 hN1 idealAbsNorm_17 fun hp =>
      hlt c (hc2Impl (by by_contra h'; exact hp ⟨(), h'⟩))
  ·
    have isIntegralAdjoin_72 : g * ((s + 1) * (g * s + 1) ^ s) ≤ G' g := by
      have s1 : s ≤ G^[1] g := by rw [Function.iterate_one]; exact hsG
      have g1 : g ≤ G^[1] g := hG.bLePow 1 g
      have valuationLtIsAlgebraic : g * s ≤ G^[1 + 1] g := hG.mulLeMax g1 s1
      have valuationLtPow : 1 ≤ G^[1 + 1] g := le_trans hg1 (hG.bLePow _ g)
      have valuationEqOne_58 : g * s + 1 ≤ G^[1 + 1 + 1] g := hG.add_memInProof valuationLtIsAlgebraic valuationLtPow
      have s2 : s ≤ G^[1 + 1] g := hG.up s1 (by norm_num)
      have uniformBounds_9 : s + 1 ≤ G^[1 + 1 + 1] g := hG.add_memInProof s2 valuationLtPow
      have s3Impl : s ≤ G^[1 + 1 + 1] g := hG.up s1 (by norm_num)
      have finrankEqSubmodule : (g * s + 1) ^ s ≤ G^[1 + 1 + 1 + 1] g := hG.derivIdealSheafIterate_pow_le valuationEqOne_58 s3Impl
      have uniformBounds_37 : s + 1 ≤ G^[1 + 1 + 1 + 1] g := hG.up uniformBounds_9 (by norm_num)
      have pr : (s + 1) * (g * s + 1) ^ s ≤ G^[1 + 1 + 1 + 1 + 1] g := hG.mulLeMax uniformBounds_37 finrankEqSubmodule
      have decayLog : g ≤ G^[1 + 1 + 1 + 1 + 1] g := hG.bLePow _ g
      exact Lift.le hGG' (hG.mulLeMax decayLog pr) (by norm_num)
    have hbound : (g : ℝ) * B ≤ G' g := by rw [hB]; exact_mod_cast isIntegralAdjoin_72
    have hsmImpl : ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log B + Λ) = finrank ℚ F * (Real.log B + Λ) := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hLogEqBy_23 : (finrank ℚ F : ℝ) * Λ = (∑ l, logHeight₁ (x l)) / ((g : ℝ) + 1) := by
      rw [← hΛ, ← mul_div_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by unfold ht; field_simp
    have hLogBound_43 : Real.log B ≤ B := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have torsionPoints : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast hd
    have hdB : (finrank ℚ F : ℝ) * Real.log B ≤ g * B :=
      mul_le_mul torsionPoints hLogBound_43 (Real.log_nonneg hB1) (Nat.cast_nonneg _)
    rw [hsmImpl, mul_add, hLogEqBy_23]
    linarith

end Arithmetic.TangentVectorBounds
