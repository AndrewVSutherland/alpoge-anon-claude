module
public import P.DiophantineApplications.PolynomialValueRadicals.CastRingHomSeparableCondition

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

private lemma oneLeAbcStatement (m : ℕ) : 1 ≤ naturalRadical m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma naturalRadicalLeN {m : ℕ} (hm : m ≠ 0) : naturalRadical m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

private lemma naturalRadicalBound {m k : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) : naturalRadical (m * k) ≤ naturalRadical m * naturalRadical k := by
  unfold naturalRadical
  rw [Nat.primeFactors_mul hm hk, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos)

private lemma maxEqOne_3 {a : ℤ} (hab : IsCoprime a 0) :
    max |(a : ℝ)| |((0 : ℤ) : ℝ)| = 1 := by
  have ha : |a| = 1 := by
    rcases Int.isUnit_iff.1 (isCoprime_zero_right.1 hab) with h | h <;> simp [h]
  simp only [Int.cast_zero, abs_zero]
  rw [← Int.cast_abs, ha]
  simp

private lemma maxBound_138 {a b : ℤ} (hab : IsCoprime a b) :
    (1 : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := by
  by_cases hb : b = 0
  · subst hb
    exact (maxEqOne_3 hab).ge
  · refine le_max_of_le_right ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hb

private lemma existsDet (f : ℤ[X]) : ∃ H : ℕ, ∀ i, |f.coeff i| ≤ (H : ℤ) := by
  refine ⟨∑ j ∈ Finset.range (f.natDegree + 1), (f.coeff j).natAbs, fun i => ?_⟩
  by_cases hi : i ≤ f.natDegree
  · rw [← Int.natCast_natAbs]
    exact_mod_cast Finset.single_le_sum (f := fun j => (f.coeff j).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi), abs_zero]
    positivity

private lemma powLeR_4 {M x y K r : ℝ} (hM : 1 ≤ M) (hxy : x ≤ y) (hK : 0 ≤ K) (hr : 0 ≤ r)
    (h : M ^ y ≤ K * r) : 1 / (K + 1) * M ^ x ≤ r := by
  have h1 : M ^ x ≤ (K + 1) * r := by
    nlinarith [Real.rpow_le_rpow_of_exponent_le hM hxy]
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith)]
  linarith

private lemma evalIdentity_169 (f : ℤ[X]) (m : ℤ) : rangeNatDegree f m 1 = f.eval m := by
  simp only [rangeNatDegree, one_pow, mul_one, eval_eq_sum_range]

theorem addGt_41 {K : ℕ → ℕ → ℕ → ℕ} (h : CastRingHomSeparableCondition_3 K) :
    CastRingHomSeparableCondition_6 (fun e H n => K e H n + 1) := by
  intro f hf H n hH a b hab hF
  beta_reduce
  push_cast
  set ε : ℝ := 1 / ((n : ℝ) + 1)
  set d : ℝ := (f.natDegree : ℝ)
  set k : ℝ := (K f.natDegree H n : ℝ)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hIdealMembershipEqDiscr : (1 : ℝ) ≤ naturalRadical (rangeNatDegree f a b).natAbs := by exact_mod_cast oneLeAbcStatement _
  by_cases hb : b = 0
  · subst hb
    rw [maxEqOne_3 hab, Real.one_rpow]
    nlinarith
  set M : ℝ := max |(a : ℝ)| |(b : ℝ)|
  have hM0Impl : 0 < M := one_pos.trans_le (maxBound_138 hab)
  have hF' : (rangeNatDegree f a b).natAbs ≠ 0 := Int.natAbs_ne_zero.2 hF
  have hbnImpl : b.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hb
  have h1 := h f hf H n hH a b hab (mul_ne_zero hb hF)
  have h2 : (naturalRadical (b * rangeNatDegree f a b).natAbs : ℝ) ≤ M * naturalRadical (rangeNatDegree f a b).natAbs := by
    rw [Int.natAbs_mul]
    have e3Impl : ((naturalRadical (b.natAbs * (rangeNatDegree f a b).natAbs) : ℕ) : ℝ) ≤
        (b.natAbs : ℝ) * naturalRadical (rangeNatDegree f a b).natAbs := by
      exact_mod_cast (naturalRadicalBound hbnImpl hF').trans (Nat.mul_le_mul_right _ (naturalRadicalLeN hbnImpl))
    refine e3Impl.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact le_max_right _ _
  have h3 : M ^ (d - 1 - ε) = M ^ (d - 2 - ε) * M := by
    rw [show d - 1 - ε = (d - 2 - ε) + 1 by ring, Real.rpow_add hM0Impl, Real.rpow_one]
  have h4 : M ^ (d - 2 - ε) * M ≤ k * naturalRadical (rangeNatDegree f a b).natAbs * M := by
    rw [← h3, mul_assoc, mul_comm _ M]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hk)
  have h5 := le_of_mul_le_mul_right h4 hM0Impl
  nlinarith

theorem evalEvalIdentity {K : ℕ → ℕ → ℕ → ℕ} (h : CastRingHomSeparableCondition_3 K) :
    CastRingHomSeparableCondition_5 K := by
  intro f hf H n hH m hm hfm
  have logHeightLeFinrank : rangeNatDegree f m 1 = f.eval m := evalIdentity_169 f m
  have hmax : max |(m : ℝ)| |((1 : ℤ) : ℝ)| = |(m : ℝ)| := by
    rw [Int.cast_one, abs_one, max_eq_left]
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_le]
    exact Int.one_le_abs hm
  have key := h f hf H n hH m 1 isCoprime_one_right (by rw [logHeightLeFinrank, one_mul]; exact hfm)
  rwa [hmax, logHeightLeFinrank, one_mul] at key

theorem existsDetExistsNatOneDivLt_3 {K : ℕ → ℕ → ℕ → ℕ} (h : CastRingHomSeparableCondition_3 K) : CastRingHomSeparableCondition_2 := by
  intro f hf ε hε
  obtain ⟨H, hH⟩ := existsDet f
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨1 / ((K f.natDegree H n : ℝ) + 1), by positivity, fun a b hab hF => ?_⟩
  exact powLeR_4 (maxBound_138 hab) (by linarith) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (h f hf H n hH a b hab hF)

theorem existsDetExistsNatOneDivLt {K : ℕ → ℕ → ℕ → ℕ} (h : CastRingHomSeparableCondition_6 K) :
    CastRingHomSeparableCondition_10 := by
  intro f hf ε hε
  obtain ⟨H, hH⟩ := existsDet f
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨1 / ((K f.natDegree H n : ℝ) + 1), by positivity, fun a b hab hF => ?_⟩
  exact powLeR_4 (maxBound_138 hab) (by linarith) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (h f hf H n hH a b hab hF)

theorem existsDetExistsNatOneDivLt_2 {K : ℕ → ℕ → ℕ → ℕ} (h : CastRingHomSeparableCondition_5 K) :
    CastRingHomSeparableCondition_7 := by
  intro f hf ε hε
  obtain ⟨H, hH⟩ := existsDet f
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨1 / ((K f.natDegree H n : ℝ) + 1), by positivity, fun m hm hfm => ?_⟩
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm
  exact powLeR_4 hm1 (by linarith) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (h f hf H n hH m hm hfm)

end Corollaries
