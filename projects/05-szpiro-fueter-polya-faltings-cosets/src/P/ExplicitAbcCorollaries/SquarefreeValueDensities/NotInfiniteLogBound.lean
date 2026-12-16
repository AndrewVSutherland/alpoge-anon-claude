module
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.CastRingHomSeparableCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries
open Polynomial Filter

private lemma logBound_649 (z₀ : ℕ) (K : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ z : ℕ, z₀ ≤ z ∧ 2 * K * Real.log z / z ≤ c := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h' := h.const_mul (2 * K)
  rw [mul_zero] at h'
  obtain ⟨z, hz, hz₀⟩ := ((h'.eventually (gt_mem_nhds hc)).and (eventually_ge_atTop z₀)).exists
  refine ⟨z, hz₀, le_of_eq_of_le ?_ hz.le⟩
  simp only [Function.comp_apply, pow_one, one_mul, add_zero]
  ring

private lemma powDivisibility_11 {l z : ℕ} (hl : l.Prime) (hNormStrictBound : l ≤ z) : l ^ 2 ∣ primorialInProof z := by
  unfold primorialInProof primorial
  exact pow_dvd_pow_of_dvd
    (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hNormStrictBound), hl⟩)) 2

private lemma primeLtEval {f : ℤ[X]} {z n : ℕ} (hS : n % primorialInProof z ∈ linearMapGt f z)
    (hsq : ¬ Squarefree (f.eval (n : ℤ))) :
    ∃ l : ℕ, l.Prime ∧ z < l ∧ (l : ℤ) ^ 2 ∣ f.eval (n : ℤ) := by
  rw [← Int.squarefree_natAbs, Nat.squarefree_iff_prime_squarefree] at hsq
  push Not at hsq
  obtain ⟨l, hl, hdvd⟩ := hsq
  have hNatAbsIdentity_4 : (l : ℤ) ^ 2 ∣ f.eval (n : ℤ) := by
    rw [sq, ← Int.natCast_mul]
    exact Int.natCast_dvd.2 hdvd
  refine ⟨l, hl, ?_, hNatAbsIdentity_4⟩
  by_contra hNormStrictBound
  push Not at hNormStrictBound
  apply (Finset.mem_filter.1 hS).2.2 l (Finset.mem_range.2 (Nat.lt_succ_of_le hNormStrictBound)) hl
  have hQ : (l : ℤ) ^ 2 ∣ ((primorialInProof z : ℕ) : ℤ) := by exact_mod_cast powDivisibility_11 hl hNormStrictBound
  have hdiff : ((primorialInProof z : ℕ) : ℤ) ∣ (n : ℤ) - ((n % primorialInProof z : ℕ) : ℤ) := by
    have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_add_mod n (primorialInProof z))
    push_cast at h
    exact ⟨((n / primorialInProof z : ℕ) : ℤ), by push_cast; linarith⟩
  have h2 := (hQ.trans hdiff).trans (sub_dvd_eval_sub _ _ f)
  simpa using dvd_sub hNatAbsIdentity_4 h2

private lemma powLeB_3 {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) {n : ℕ} (h0 : n = 0 → b = 0) :
    b / (n : ℝ) ^ x ≤ b := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [h0 hn]
  · exact div_le_self hb (Real.one_le_rpow (by exact_mod_cast hn) hx)

private lemma sumBound_211 {t A B D : ℕ → ℝ} (ht : ∀ n, 0 ≤ t n) (h : ∀ n, t n ≤ A n + B n + D n)
    (hA : Summable A) (hB : Summable B) (hD : Summable D) :
    ∑' n, t n ≤ ∑' n, A n + ∑' n, B n + ∑' n, D n := by
  have hs := (hA.add hB).add hD
  have hle := Summable.tsum_le_tsum h (hs.of_nonneg_of_le ht h) hs
  rwa [Summable.tsum_add (hA.add hB) hD, Summable.tsum_add hA hB] at hle

open scoped Classical in
theorem notInfiniteLogBound (hB : CastRingHomSeparableCondition_20) (hP : RangeSummableCondition) (hA : CastRingHomSeparableCondition_28)
    (hL : CoprimeCardCondition_2) (hT : SummablePrimeCondition) : CastRingHomSeparableCondition_19 := by
  intro f η hsep hdegImpl hloc hη hAlgebraMapEqMapPow_2 hUnivGtGood
  by_contra hfin
  rw [Set.not_infinite] at hfin
  have rEqZero : f ≠ 0 := fun h => by simp [h] at hdegImpl
  obtain ⟨c₀, hc₀, helimInProof⟩ := hA f hsep hdegImpl hloc
  obtain ⟨z₀, K, hK⟩ := hB f η hsep hdegImpl hη hAlgebraMapEqMapPow_2 hUnivGtGood
  obtain ⟨z, hLogBoundMax, hz⟩ := logBound_649 z₀ (max K 0) (half_pos hc₀)
  obtain ⟨ElimZeroCondition, hCz⟩ := hK z hLogBoundMax
  have hQ : 1 ≤ primorialInProof z := pow_pos (primorial_pos z) 2
  have extInProof_25 : ∀ a ∈ linearMapGt f z, a < primorialInProof z ∧ a.Coprime (primorialInProof z) := fun a ha =>
    ⟨Finset.mem_range.1 (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2.1⟩
  obtain ⟨C₁, hC₁⟩ := hL (primorialInProof z) (linearMapGt f z) hQ extInProof_25
  have hSmoothHypersurfacesEqIdx : c₀ ≤ ((linearMapGt f z).card : ℝ) / (primorialInProof z).totient :=
    (le_div_iff₀ (by exact_mod_cast Nat.totient_pos.2 hQ)).2 (helimInProof z)
  have hroots : {n : ℕ | f.eval (n : ℤ) = 0}.Finite :=
    ((Polynomial.finite_setOfPred_isRoot rEqZero).preimage Nat.cast_injective.injOn).subset fun n hn => hn
  obtain ⟨N, hN⟩ := (hfin.union hroots).bddAbove
  have hα : 0 ≤ max K 0 * Real.log z / z :=
    div_nonneg (mul_nonneg (le_max_right _ _) (Real.log_natCast_nonneg z)) (Nat.cast_nonneg z)
  obtain ⟨CP, scaleInProof_5⟩ := hP
    (fun n => if n.Prime ∧ f.eval (n : ℤ) ≠ 0 ∧ ∃ l : ℕ, l.Prime ∧ z < l ∧ (l : ℤ) ^ 2 ∣ f.eval (n : ℤ)
      then Real.log n else 0) (max K 0 * Real.log z / z) ElimZeroCondition (η / 2)
    (fun n => by split_ifs <;> simp [Real.log_natCast_nonneg]) hα (by linarith) (by linarith) (fun X => by
      have h := hCz X
      rw [Finset.sum_filter] at h
      refine h.trans ?_
      have hnn : 0 ≤ (X : ℝ) * Real.log z / z :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg z)) (Nat.cast_nonneg _)
      have hKX : K * X * Real.log z / z ≤ max K 0 * Real.log z / z * X :=
        calc K * X * Real.log z / z = K * (X * Real.log z / z) := by ring
          _ ≤ max K 0 * (X * Real.log z / z) := mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
          _ = max K 0 * Real.log z / z * X := by ring
      linarith)
  obtain ⟨TorsionValuationSubringCondition, evalEvalInProof_14⟩ := hT
  set M : ℝ := max (C₁ + TorsionValuationSubringCondition + ∑ n ∈ Finset.range (N + 1), ArithmeticFunction.vonMangoldt n + CP) 0 + 1 with hM
  have hMPos : 0 < M := by positivity
  set δ : ℝ := min 1 (c₀ / (4 * M))
  have hValuationEqZeroLtIff : 0 < δ := lt_min one_pos (by positivity)
  have hx1 : (1 : ℝ) < 1 + δ := by linarith
  have hx2 : 1 + δ ≤ 2 := by linarith [min_le_left 1 (c₀ / (4 * M))]
  have hx0 : (0 : ℝ) ≤ 1 + δ := by linarith
  have hsub : 1 + δ - 1 = δ := by ring
  obtain ⟨hDEqRange, hDle⟩ := scaleInProof_5 (1 + δ) hx1 hx2
  obtain ⟨hPolynomialIdentity_7, hAle⟩ := evalEvalInProof_14 (1 + δ) hx1
  have hlowImpl := hC₁ (1 + δ) hx1 hx2
  rw [hsub] at hlowImpl hDle
  have hBEqDep : Summable fun n : ℕ =>
      (if n ≤ N then ArithmeticFunction.vonMangoldt n else 0) / (n : ℝ) ^ (1 + δ) :=
    summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun n hn => by
      rw [ite_eq_right (fun h => hn (Finset.mem_range.2 (Nat.lt_succ_of_le h))), zero_div]
  have hBle : ∑' n : ℕ, (if n ≤ N then ArithmeticFunction.vonMangoldt n else 0) / (n : ℝ) ^ (1 + δ) ≤
      ∑ n ∈ Finset.range (N + 1), ArithmeticFunction.vonMangoldt n := by
    rw [tsum_eq_sum (s := Finset.range (N + 1)) fun n hn => by
      rw [ite_eq_right (fun h => hn (Finset.mem_range.2 (Nat.lt_succ_of_le h))), zero_div]]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))]
    exact powLeB_3 hx0 ArithmeticFunction.vonMangoldt_nonneg fun h => by simp [h]
  have hupImpl := sumBound_211
    (t := fun n : ℕ => (if n % primorialInProof z ∈ linearMapGt f z then ArithmeticFunction.vonMangoldt n else 0) /
      (n : ℝ) ^ (1 + δ))
    (fun n => div_nonneg (by split_ifs <;> simp [ArithmeticFunction.vonMangoldt_nonneg])
      (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    (fun n => by
      have hpos : 0 ≤ (n : ℝ) ^ (1 + δ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
      have h1 : 0 ≤ (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) / (n : ℝ) ^ (1 + δ) :=
        div_nonneg (by split_ifs <;> simp [ArithmeticFunction.vonMangoldt_nonneg]) hpos
      have h2 : 0 ≤ (if n ≤ N then ArithmeticFunction.vonMangoldt n else 0) / (n : ℝ) ^ (1 + δ) :=
        div_nonneg (by split_ifs <;> simp [ArithmeticFunction.vonMangoldt_nonneg]) hpos
      have h3 : 0 ≤ (if n.Prime ∧ f.eval (n : ℤ) ≠ 0 ∧ ∃ l : ℕ, l.Prime ∧ z < l ∧ (l : ℤ) ^ 2 ∣ f.eval (n : ℤ)
          then Real.log n else 0) / (n : ℝ) ^ (1 + δ) :=
        div_nonneg (by split_ifs <;> simp [Real.log_natCast_nonneg]) hpos
      by_cases hnS : n % primorialInProof z ∈ linearMapGt f z
      swap
      · rw [ite_eq_right hnS, zero_div]
        linarith
      rw [ite_eq_left hnS]
      by_cases hp : n.Prime
      swap
      · rw [ite_eq_right hp]
        linarith
      by_cases hnN : n ≤ N
      · rw [ite_eq_left hnN]
        linarith
      have hsq : ¬ Squarefree (f.eval (n : ℤ)) := fun h => hnN (hN (Or.inl ⟨hp, h⟩))
      have h0 : f.eval (n : ℤ) ≠ 0 := fun h => hnN (hN (Or.inr h))
      have hcondImpl : n.Prime ∧ f.eval (n : ℤ) ≠ 0 ∧ ∃ l : ℕ, l.Prime ∧ z < l ∧ (l : ℤ) ^ 2 ∣ f.eval (n : ℤ) :=
        ⟨hp, h0, primeLtEval hnS hsq⟩
      rw [ite_eq_left hcondImpl]
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp] at h1 h2 ⊢
      linarith)
    hPolynomialIdentity_7 hBEqDep hDEqRange
  have hMaxIdentity_4 : 2 * (max K 0 * Real.log z / z) = 2 * max K 0 * Real.log z / z := by ring
  have hα2 : 2 * (max K 0 * Real.log z / z) / δ ≤ c₀ / 2 / δ :=
    div_le_div_of_nonneg_right (by linarith) hValuationEqZeroLtIff.le
  have hCardIdentity_166 : c₀ / δ ≤ ((linearMapGt f z).card : ℝ) / (primorialInProof z).totient / δ :=
    div_le_div_of_nonneg_right hSmoothHypersurfacesEqIdx hValuationEqZeroLtIff.le
  have hbig : 2 * M ≤ c₀ / 2 / δ := by
    have h := div_le_div_of_nonneg_left (by linarith : 0 ≤ c₀ / 2) hValuationEqZeroLtIff (min_le_right 1 (c₀ / (4 * M)))
    have he : c₀ / 2 / (c₀ / (4 * M)) = 2 * M := by field_simp; ring
    linarith
  have hsplit : c₀ / δ = c₀ / 2 / δ + c₀ / 2 / δ := by ring
  have hMle : C₁ + TorsionValuationSubringCondition + ∑ n ∈ Finset.range (N + 1), ArithmeticFunction.vonMangoldt n + CP < M := by
    rw [hM]; linarith [le_max_left (C₁ + TorsionValuationSubringCondition + ∑ n ∈ Finset.range (N + 1), ArithmeticFunction.vonMangoldt n + CP) 0]
  linarith

end Arithmetic.PolynomialAbcCorollaries
