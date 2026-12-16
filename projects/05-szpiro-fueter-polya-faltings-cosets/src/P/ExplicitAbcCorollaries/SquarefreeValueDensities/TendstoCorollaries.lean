module
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.CorollariesCondition

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries
open Polynomial Filter Topology

private def arithmeticFunctionMoebius_5 (f : ℤ[X]) (k d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ) * rootCountMod f (d ^ k) / (d : ℝ) ^ k

private lemma nBound_34 (f : ℤ[X]) (n : ℕ) : rootCountMod f n ≤ n :=
  (Finset.card_filter_le _ _).trans (Finset.card_range n).le

private lemma corollariesIdentity_9 (f : ℤ[X]) (n : ℕ) : Corollaries.AlgebraMapCondition_6.rangeFilter_26 f n = rootCountMod f n := rfl

private lemma valueEqZero_1442 (f : ℤ[X]) (k : ℕ) : arithmeticFunctionMoebius_5 f k 0 = 0 := by
  simp [arithmeticFunctionMoebius_5]

private lemma oneIdentity_422 (f : ℤ[X]) (k : ℕ) : arithmeticFunctionMoebius_5 f k 1 = 1 := by
  simp [arithmeticFunctionMoebius_5, rootCountMod]

private lemma mulIdentity_1027 (hM : CoprimeCondition_2) (f : ℤ[X]) (k : ℕ) {m n : ℕ} (h : m.Coprime n) :
    arithmeticFunctionMoebius_5 f k (m * n) = arithmeticFunctionMoebius_5 f k m * arithmeticFunctionMoebius_5 f k n := by
  have hμ := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h
  have hρ : rootCountMod f ((m * n) ^ k) = rootCountMod f (m ^ k) * rootCountMod f (n ^ k) := by
    rw [mul_pow]; exact hM f _ _ (Nat.Coprime.pow k k h)
  rw [arithmeticFunctionMoebius_5, arithmeticFunctionMoebius_5, arithmeticFunctionMoebius_5, hμ, hρ]
  push_cast
  ring

private lemma sumEqPow_20 (f : ℤ[X]) (k : ℕ) {p : ℕ} (hp : p.Prime) :
    ∑' e : ℕ, arithmeticFunctionMoebius_5 f k (p ^ e) = 1 - (rootCountMod f (p ^ k) : ℝ) / (p : ℝ) ^ k := by
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, arithmeticFunctionMoebius_5, rootCountMod, ArithmeticFunction.moebius_apply_prime hp]
    ring
  · intro e he
    have he2Impl : 2 ≤ e := by simp at he; omega
    have he1 : e ≠ 1 := by omega
    rw [arithmeticFunctionMoebius_5, ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
    simp [he1]

private lemma fNeZero_6 {f : ℤ[X]} (hf : (f.map (Int.castRingHom ℚ)).Separable) : f ≠ 0 := by
  rintro rfl
  exact Polynomial.not_separable_zero (by simpa using hf)

private lemma valueEqZero_1062 (f : ℤ[X]) {k : ℕ} (hk : k ≠ 0) (hf : f ≠ 0) (h0 : f.natDegree = 0) {d : ℕ}
    (hd : (f.coeff 0).natAbs < d) : arithmeticFunctionMoebius_5 f k d = 0 := by
  have logHeightLeFinrank : ∀ x : ℤ, f.eval x = f.coeff 0 := fun x => by
    conv_lhs => rw [eq_C_of_natDegree_eq_zero h0]
    simp
  have hc : f.coeff 0 ≠ 0 := by
    intro hc
    exact hf (by rw [eq_C_of_natDegree_eq_zero h0, hc, map_zero])
  have hρ : rootCountMod f (d ^ k) = 0 := by
    simp only [rootCountMod, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    rw [logHeightLeFinrank, Int.natCast_dvd] at hx
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr hc) hx
    have h2 := Nat.le_self_pow hk d
    omega
  simp [arithmeticFunctionMoebius_5, hρ]

private lemma normLePow_52 (hR : CastRingHomSeparableCondition_12) (hO : PrimeFactorsCardCondition_2) {f : ℤ[X]}
    (hf : (f.map (Int.castRingHom ℚ)).Separable) (hdegImpl : 1 ≤ f.natDegree) {k : ℕ} (hk : 2 ≤ k) :
    ∃ K : ℝ, ∀ d : ℕ, ‖arithmeticFunctionMoebius_5 f k d‖ ≤ K * (d : ℝ) ^ ((1 / 2 : ℝ) - 2) := by
  obtain ⟨C, hC⟩ := hR f k hf hdegImpl (by omega)
  obtain ⟨C', hC'⟩ := hO f.natDegree (1 / 2) (by norm_num)
  have hHCIdentity : 1 ≤ C' := by simpa using hC' 1 le_rfl
  have hMaxEqLeMaxRight_5 : 0 ≤ C' := by linarith
  refine ⟨C * C', fun d => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [valueEqZero_1442, norm_zero]
    positivity
  by_cases hsq : Squarefree d
  · have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hρ : (rootCountMod f (d ^ k)  : ℝ) ≤ C * C' * (d : ℝ) ^ (1 / 2 : ℝ) := by
      calc (rootCountMod f (d ^ k) :   ℝ) ≤ C * (f.natDegree : ℝ) ^ d.primeFactors.card := by
            exact_mod_cast hC d hsq
        _ ≤ C * (C' * (d : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hC' d hd) (Nat.cast_nonneg _)
        _ = C * C' * (d : ℝ) ^ (1 / 2 : ℝ) := by ring
    have hpowImpl : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ k := pow_le_pow_right₀ (by exact_mod_cast hd) hk
    have hsplit : (d : ℝ) ^ ((1 / 2 : ℝ) - 2) = (d : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ 2 := by
      rw [Real.rpow_sub hd', Real.rpow_two]
    rw [hsplit, Real.norm_eq_abs, arithmeticFunctionMoebius_5, abs_div, abs_mul, Nat.abs_cast, abs_pow, Nat.abs_cast]
    calc |(ArithmeticFunction.moebius d : ℝ)| * rootCountMod f (d ^ k) / (d : ℝ) ^ k
        ≤ 1 * (C * C' * (d : ℝ) ^ (1 / 2 : ℝ)) / (d : ℝ) ^ k := by
          gcongr
      _ ≤ C * C' * ((d : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ 2) := by
          rw [one_mul, mul_div_assoc]
          gcongr
  · have hμ : ArithmeticFunction.moebius d = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
    simp only [arithmeticFunctionMoebius_5, hμ, Int.cast_zero, zero_mul, zero_div, norm_zero]
    positivity

private lemma summableGtNorm_5 (hR : CastRingHomSeparableCondition_12) (hO : PrimeFactorsCardCondition_2) {f : ℤ[X]}
    (hf : (f.map (Int.castRingHom ℚ)).Separable) {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun d => ‖arithmeticFunctionMoebius_5 f k d‖) := by
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hdegImpl
  · refine summable_of_ne_finset_zero (s := Finset.range ((f.coeff 0).natAbs + 1)) fun d hd => ?_
    rw [valueEqZero_1062 f (by omega) (fNeZero_6 hf) h0 (by simp at hd; omega), norm_zero]
  · obtain ⟨K, hK⟩ := normLePow_52 hR hO hf hdegImpl hk
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hK
      ((Real.summable_nat_rpow.mpr (by norm_num)).mul_left K)

private lemma corollariesEqPrimesBelow (f : ℤ[X]) (k z : ℕ) :
    Corollaries.AlgebraMapCondition_6.rangeFilter_32 f k z = ∏ p ∈ Nat.primesBelow (z + 1), ∑' e : ℕ, arithmeticFunctionMoebius_5 f k (p ^ e) := by
  unfold Corollaries.AlgebraMapCondition_6.rangeFilter_32 Nat.primesBelow
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [sumEqPow_20 f k (Finset.mem_filter.mp hp).2, Corollaries.AlgebraMapCondition_6.rangeFilter_18, corollariesIdentity_9]

private lemma corollariesNonneg (f : ℤ[X]) (k p : ℕ) :
    0 ≤ Corollaries.AlgebraMapCondition_6.rangeFilter_18 f k p ∧ Corollaries.AlgebraMapCondition_6.rangeFilter_18 f k p ≤ 1 := by
  rw [Corollaries.AlgebraMapCondition_6.rangeFilter_18, corollariesIdentity_9]
  have h : (rootCountMod f (p ^ k) : ℝ) ≤ (p : ℝ) ^ k := by exact_mod_cast nBound_34 f (p ^ k)
  constructor
  · rw [sub_nonneg]; exact div_le_one_of_le₀ h (by positivity)
  · have : 0 ≤ (rootCountMod f (p ^ k) : ℝ) / (p : ℝ) ^ k := by positivity
    linarith

private lemma antitoneCorollaries (f : ℤ[X]) (k : ℕ) : Antitone (Corollaries.AlgebraMapCondition_6.rangeFilter_32 f k) := by
  intro y z hyz
  unfold Corollaries.AlgebraMapCondition_6.rangeFilter_32
  have hsub : (Finset.range (y + 1)).filter Nat.Prime ⊆ (Finset.range (z + 1)).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.range_subset_range.mpr (by omega))
  rw [← Finset.prod_sdiff hsub]
  refine mul_le_of_le_one_left (Finset.prod_nonneg fun p _ => (corollariesNonneg f k p).1)
    (Finset.prod_le_one₀ (fun p _ => (corollariesNonneg f k p).1) fun p _ => (corollariesNonneg f k p).2)

theorem tendstoCorollaries (hM : CoprimeCondition_2) (hR : CastRingHomSeparableCondition_12) (hO : PrimeFactorsCardCondition_2) : CastRingHomSeparableCondition_42 := by
  intro f hf k hk
  have hfd : powerFreeDensity f k = ∑' d : ℕ, arithmeticFunctionMoebius_5 f k d := rfl
  have hlim : Tendsto (Corollaries.AlgebraMapCondition_6.rangeFilter_32 f k) atTop (𝓝 (powerFreeDensity f k)) := by
    rw [hfd]
    have h := (EulerProduct.eulerProduct (oneIdentity_422 f k) (fun h => mulIdentity_1027 hM f k h)
      (summableGtNorm_5 hR hO hf hk) (valueEqZero_1442 f k)).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, ← corollariesEqPrimesBelow] using h
  have hinf := tendsto_atTop_ciInf (antitoneCorollaries f k)
    ⟨0, by rintro _ ⟨z, rfl⟩; exact Finset.prod_nonneg fun p _ => (corollariesNonneg f k p).1⟩
  exact tendsto_nhds_unique hlim hinf

end Arithmetic.PolynomialAbcCorollaries
