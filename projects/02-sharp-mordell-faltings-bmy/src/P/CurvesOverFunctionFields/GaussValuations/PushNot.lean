import P.CurvesOverFunctionFields.GaussValuations.FoundationsLemmas

noncomputable section

namespace Arithmetic.Parshin.Val.CoeMultisetProdExistsMemEqInfTheory

open Polynomial
open scoped NNReal

variable {E : Type} [Field E]

theorem submoduleLeOne (w : Valuation E ℝ≥0) (n : ℕ) : w (n : E) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (w.map_add _ _).trans (max_le ih (by simp))

theorem factorialLeExp (w : Valuation E ℝ≥0) {i N : ℕ} (h0 : 0 < i) (hi : i ≤ N) :
    w (N.factorial : E) ≤ w (i : E) := by
  obtain ⟨m, hm⟩ := Nat.dvd_factorial h0 hi
  rw [hm, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (by positivity) (submoduleLeOne w m)

theorem taylorEqDerivative (r : E) (f : E[X]) : taylor r (derivative f) = derivative (taylor r f) := by
  rw [taylor_apply, taylor_apply, derivative_comp]
  simp

theorem prodIdentity_31 {β : Valuation E ℝ≥0} {c : E} {ρ : ℝ} (hS : ValuationCoeffTaylorData β c ρ) (s : Multiset E[X]) :
    algebraicIndependentIdentity (logHeightLeFinrank_2 β) s.prod c ρ = (s.map fun p => algebraicIndependentIdentity (logHeightLeFinrank_2 β) p c ρ).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using hS.const 1
  | cons p s ih => rw [Multiset.prod_cons, hS.mul, ih, Multiset.map_cons, Multiset.prod_cons]

end Arithmetic.Parshin.Val.CoeMultisetProdExistsMemEqInfTheory

namespace Arithmetic.Parshin.Val

open Polynomial CoeMultisetProdExistsMemEqInfTheory
open scoped NNReal

theorem pushNotInProof_28 : ValuationConditionOrderOneCenters_3 := by
  classical
  intro hP E _ _ _ w f N α α' hf hN hα hα' hNeInProof
  by_contra hcon
  push Not at hcon
  set f' := derivative f with hf'
  have hr0 : 0 < w (α - α') := (Valuation.pos_iff w).2 (sub_ne_zero.2 hNeInProof)
  have hx0 : 0 < w (N.factorial : E) :=
    (Valuation.pos_iff w).2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N))
  have oneLeExpExp : ∀ a, f'.IsRoot a → w (α - α') < w (N.factorial : E) * w (α - a) := hcon
  have hnα : ¬f'.IsRoot α := fun h => by
    have := oneLeExpExp α h
    simp at this
  have hd0Impl : f' ≠ 0 := fun h => hnα (by simp [h])
  set r : ℝ := ((w (α - α') : ℝ≥0) : ℝ) with hr
  set x : ℝ := ((w (N.factorial : E) : ℝ≥0) : ℝ) with hx
  have hValueNonneg_54 : 0 < r := by exact_mod_cast hr0
  have hValueNonneg_37 : 0 < x := by exact_mod_cast hx0
  have hx1 : x ≤ 1 := by exact_mod_cast submoduleLeOne w N.factorial
  obtain ⟨ρ, hρ, realInProof_79⟩ : ∃ ρ : ℝ, r < x * ρ ∧ ∀ a, f'.IsRoot a → ρ ≤ w (α - a) := by
    by_cases hS : f'.roots.toFinset.Nonempty
    · obtain ⟨a, ha, hminImpl⟩ := f'.roots.toFinset.exists_mem_eq_inf' hS (fun a => (w (α - a) : ℝ))
      refine ⟨f'.roots.toFinset.inf' hS (fun a => (w (α - a) : ℝ)), ?_, fun b hb => ?_⟩
      · rw [hminImpl]
        have := oneLeExpExp a ((mem_roots hd0Impl).1 (Multiset.mem_toFinset.1 ha))
        exact_mod_cast this
      · exact Finset.inf'_le _ (Multiset.mem_toFinset.2 ((mem_roots hd0Impl).2 hb))
    · refine ⟨r / x + 1, ?_, fun b hb => absurd ⟨b, Multiset.mem_toFinset.2 ((mem_roots hd0Impl).2 hb)⟩ hS⟩
      rw [mul_add, mul_div_cancel₀ _ hValueNonneg_37.ne', mul_one]
      linarith
  have kInProof : 0 < ρ := by
    by_contra h
    push Not at h
    nlinarith
  have hS := hP E w α ρ kInProof
  set a0 : ℝ := ((w (f'.eval α) : ℝ≥0) : ℝ) with ha0
  have hSubalgebraEqMulPos : 0 < a0 := by
    have : 0 < w (f'.eval α) := (Valuation.pos_iff w).2 hnα
    exact_mod_cast this
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := f') IsAlgClosed.card_roots_eq_natDegree
  have hg : algebraicIndependentIdentity (logHeightLeFinrank_2 w) f' α ρ = a0 := by
    rw [ha0]
    conv_lhs => rw [← hsplit]
    conv_rhs => rw [← hsplit]
    rw [hS.mul, hS.const, prodIdentity_31 hS, Multiset.map_map, eval_mul, eval_C, eval_multiset_prod,
      Multiset.map_map, map_mul, NNReal.coe_mul]
    congr 1
    rw [map_multiset_prod, NNReal.coe_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a ha => ?_
    simp only [Function.comp_apply]
    rw [hS.lin, max_eq_right (realInProof_79 a ((mem_roots hd0Impl).1 ha))]
    simp
  have hcoefImpl : ∀ j, (w ((taylor α f').coeff j) : ℝ) * ρ ^ j ≤ a0 := fun j => hg ▸ hS.coeff f' j
  set g := taylor α f with hgdef
  set T := α' - α with hT
  have hwTImpl : (w T : ℝ) = r := by rw [hr, hT, Valuation.map_sub_swap]
  have hgn : g.natDegree < g.natDegree + 2 := by omega
  have heval : g.eval T = 0 := by
    rw [hgdef, taylor_eval, hT, sub_add_cancel]
    exact hα'
  rw [eval_eq_sum_range' hgn, Finset.sum_range_succ', Finset.sum_range_succ'] at heval
  have hg0 : g.coeff 0 = 0 := by rw [hgdef, taylor_coeff_zero]; exact hα
  have hg1 : g.coeff 1 = f'.eval α := by rw [hgdef, taylor_coeff_one]
  rw [hg0, zero_mul, add_zero, pow_one, hg1] at heval
  have hsum : (∑ i ∈ Finset.range g.natDegree, g.coeff (i + 1 + 1) * T ^ (i + 1 + 1)) =
      -(f'.eval α * T) := eq_neg_of_add_eq_zero_left heval
  have hlt : w (∑ i ∈ Finset.range g.natDegree, g.coeff (i + 1 + 1) * T ^ (i + 1 + 1)) <
      w (f'.eval α * T) := by
    refine w.map_sum_lt ?_ fun i _ => ?_
    · exact ((Valuation.pos_iff w).2 (mul_ne_zero hnα (sub_ne_zero.2 hNeInProof.symm))).ne'
    rw [map_mul, map_mul, map_pow, ← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_mul,
      NNReal.coe_pow, hwTImpl]
    by_cases hi : i + 2 ≤ N
    ·
      have hrel : g.coeff (i + 2) * ((i + 2 : ℕ) : E) = (taylor α f').coeff (i + 1) := by
        rw [hf', taylorEqDerivative, coeff_derivative, ← hgdef]
        push_cast
        ring_nf
      set b : ℝ := ((w ((taylor α f').coeff (i + 1)) : ℝ≥0) : ℝ) with hb
      set c : ℝ := ((w (g.coeff (i + 2)) : ℝ≥0) : ℝ) with hc
      set wi : ℝ := ((w ((i + 2 : ℕ) : E) : ℝ≥0) : ℝ) with hwi
      have hbc : c * wi = b := by
        rw [hc, hwi, hb, ← NNReal.coe_mul, ← map_mul, hrel]
      have hTaylor : x ≤ wi := by exact_mod_cast factorialLeExp w (by omega) hi
      have hc0 : 0 ≤ c := NNReal.coe_nonneg _
      have hb0Impl : 0 ≤ b := NNReal.coe_nonneg _
      have hPowEqHcoef : b * ρ ^ (i + 1) ≤ a0 := hcoefImpl (i + 1)
      have hq0Impl : 0 ≤ r / ρ := div_nonneg hValueNonneg_54.le kInProof.le
      have evalDerivative_2 : r / ρ < x := by rw [div_lt_iff₀ kInProof]; linarith
      have hq1Impl : r / ρ ≤ 1 := (evalDerivative_2.trans_le hx1).le
      have hPowEqPowLeOfLeOne_3 : (r / ρ) ^ (i + 1) ≤ r / ρ := pow_le_of_le_one hq0Impl hq1Impl (by omega)
      have hbrImpl : b * r ^ (i + 1) = b * ρ ^ (i + 1) * (r / ρ) ^ (i + 1) := by
        rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_pos kInProof _).ne']
      have hPowEqBy_123 : b * r ^ (i + 1) < a0 * x := by
        rw [hbrImpl]
        calc b * ρ ^ (i + 1) * (r / ρ) ^ (i + 1) ≤ a0 * (r / ρ) ^ (i + 1) :=
              mul_le_mul_of_nonneg_right hPowEqHcoef (pow_nonneg hq0Impl _)
          _ ≤ a0 * (r / ρ) := mul_le_mul_of_nonneg_left hPowEqPowLeOfLeOne_3 hSubalgebraEqMulPos.le
          _ < a0 * x := mul_lt_mul_of_pos_left evalDerivative_2 hSubalgebraEqMulPos
      have hDivSelfIdentity : 0 < wi := hValueNonneg_37.trans_le hTaylor
      have key : c * r ^ (i + 1 + 1) * wi < a0 * r * wi := by
        calc c * r ^ (i + 1 + 1) * wi = b * r ^ (i + 1) * r := by rw [← hbc]; ring
          _ < a0 * x * r := mul_lt_mul_of_pos_right hPowEqBy_123 hValueNonneg_54
          _ ≤ a0 * r * wi := by
            have := mul_le_mul_of_nonneg_left hTaylor (mul_nonneg hSubalgebraEqMulPos.le hValueNonneg_54.le)
            linarith
      exact lt_of_mul_lt_mul_right key hDivSelfIdentity.le
    · have hz : g.coeff (i + 1 + 1) = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        rw [hgdef, natDegree_taylor]
        omega
      rw [hz, map_zero, NNReal.coe_zero, zero_mul]
      exact mul_pos hSubalgebraEqMulPos hValueNonneg_54
  rw [hsum, Valuation.map_neg] at hlt
  exact lt_irrefl _ hlt

end Arithmetic.Parshin.Val
