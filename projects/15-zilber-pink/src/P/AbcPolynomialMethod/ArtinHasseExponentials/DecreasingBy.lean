module
public import P.AbcPolynomialMethod.ArtinHasseExponentials.Isomorphic

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.PowCompXCompTheory
open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

variable (p) in
def normLeN (m : ℕ) : ℚ_[p] := (rangeInProof_22 p (fun _ => (1 : ℚ_[p])) m).coeff m

variable (p) in
def decreasingByInProof : ℕ → ℚ_[p]
  | 0 => 1
  | n + 1 => (∑ i : Fin (n + 1), decreasingByInProof i * normLeN p (n + 1 - i)) / (n + 1)
decreasing_by exact i.2

theorem decreasingByEqOne_2 : decreasingByInProof p 0 = 1 := by simp [decreasingByInProof]

theorem valueEqZero_799 : normLeN p 0 = 0 := by rw [normLeN, rangeEqZero hp.out.ne_zero]

theorem oneIdentity_154 : normLeN p 1 = 1 := by
  rw [normLeN, rangeInProof_22, Finset.sum_range_one]
  simp

theorem coeffIdentity_162 {m J : ℕ} (h : m < p ^ J) :
    (rangeInProof_22 p (fun _ => (1 : ℚ_[p])) J).coeff m = normLeN p m := by
  obtain ⟨q, hq⟩ := powDvdRange (N := m + 1) hp.out.ne_zero (fun _ => (1 : ℚ_[p])) h
    (Nat.lt_pow_self hp.out.one_lt)
  rw [normLeN, ← sub_eq_zero, ← coeff_sub, hq, coeff_X_pow_mul']
  simp

theorem decreasingByEqRange (m : ℕ) : m * decreasingByInProof p m = ∑ i ∈ Finset.range (m + 1), decreasingByInProof p i * normLeN p (m - i) := by
  rcases m with _ | n
  · simp [valueEqZero_799]
  have hn : (n : ℚ_[p]) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  rw [Finset.sum_range_succ, Nat.sub_self, valueEqZero_799, mul_zero, add_zero, Finset.sum_range, decreasingByInProof]
  push_cast
  exact mul_div_cancel₀ _ hn

theorem decreasingByEqOne : decreasingByInProof p 1 = 1 := by
  simpa [Finset.sum_range_succ, decreasingByEqOne_2, valueEqZero_799, oneIdentity_154] using decreasingByEqRange (p := p) 1

theorem decreasingByGt {N J : ℕ} (h : N ≤ p ^ J) : DerivativeCondition N (aevalEqRange (decreasingByInProof p) N) (rangeInProof_22 p (fun _ => 1) J) :=
  derivativeCondition fun m hm => by
    rw [decreasingByEqRange, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact Finset.sum_congr rfl fun i _ => by rw [coeffIdentity_162 (by omega)]

theorem factorialGt_6 (N : ℕ) :
    DerivativeCondition N (aevalEqRange (fun i => (p : ℚ_[p]) ^ i / i.factorial) N) ((p : ℚ_[p][X]) * X) := by
  refine derivativeCondition fun m _ => ?_
  rcases m with _ | m
  · simp
  rw [Finset.sum_eq_single_of_mem (m, 1) (by simp)]
  · have hf : (m.factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    rw [coeff_natCast_mul, coeff_X_one, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · rintro ⟨i, j⟩ hij hNeInProof
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [coeff_natCast_mul, coeff_X, if_neg, mul_zero, mul_zero]
    rintro rfl
    exact hNeInProof (by simp only [Prod.mk.injEq, and_true]; omega)

theorem factorialIdentity_9 (n : ℕ) :
    ∃ e : ℤ_[p], (e : ℚ_[p]) = (p : ℚ_[p]) ^ n / (n + 1).factorial := by
  have hf : ((n + 1).factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast (n + 1).factorial_ne_zero
  have hp0 : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero n (by exact_mod_cast hp.out.ne_zero)
  have hvImpl : padicValNat p (n + 1).factorial < n + 1 :=
    padicValNat_factorial_lt_of_ne_zero p n.succ_ne_zero
  refine ⟨⟨(p : ℚ_[p]) ^ n / (n + 1).factorial, ?_⟩, rfl⟩
  rw [Padic.norm_le_one_iff_val_nonneg, div_eq_mul_inv, Padic.valuation_mul hp0 (inv_ne_zero hf),
    Padic.valuation_inv, Padic.valuation_pow, Padic.valuation_p, Padic.valuation_natCast]
  omega

theorem factorialEqAlgebraMap (N : ℕ) : ∃ E : ℤ_[p][X],
    aevalEqRange (fun i => (p : ℚ_[p]) ^ i / i.factorial) (N + 1) =
      1 + p * E.map (algebraMap ℤ_[p] ℚ_[p]) := by
  choose e he using factorialIdentity_9 (p := p)
  refine ⟨∑ i ∈ Finset.range N, C (e i) * X ^ (i + 1), ?_⟩
  rw [aevalEqRange, Finset.sum_range_succ', Polynomial.map_sum, Finset.mul_sum, add_comm]
  congr 1
  · simp
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, PadicInt.algebraMap_apply, he,
    ← C_eq_natCast, ← mul_assoc, ← C_mul, ← mul_div_assoc, ← pow_succ']

theorem powDvdDecreasingBy (N : ℕ) : X ^ (N + 1) ∣ aevalEqRange (decreasingByInProof p) (N + 1) ^ p -
    expand ℚ_[p] p (aevalEqRange (decreasingByInProof p) (N + 1)) * aevalEqRange (fun i => (p : ℚ_[p]) ^ i / i.factorial) (N + 1) := by
  have h0 : N + 1 ≤ p ^ N := Nat.lt_pow_self hp.out.one_lt
  have h1 : N + 1 ≤ p ^ (N + 1) := (Nat.lt_pow_self hp.out.one_lt).le
  have hS : (p : ℚ_[p][X]) * (rangeInProof_22 p (fun _ => (1 : ℚ_[p])) N).comp (C 1 * X ^ p) +
      (p : ℚ_[p][X]) * X = (p : ℚ_[p][X]) * rangeInProof_22 p (fun _ => (1 : ℚ_[p])) (N + 1) := by
    simp only [rangeInProof_22, Finset.sum_range_succ', sum_comp, map_one, one_mul, pow_comp, X_comp,
      ← pow_mul, ← pow_succ', pow_zero, pow_one, mul_add]
  have hR := ((decreasingByGt h0).comp 1 hp.out.ne_zero).mul (factorialGt_6 (p := p) (N + 1))
  rw [hS, map_one, one_mul, ← expand_eq_comp_X_pow] at hR
  refine ((decreasingByGt h1).pow p).isomorphicImpl hR ?_ ?_
  · simp only [coeff_zero_eq_eval_zero, eval_pow, eval_mul, expand_eval, zero_pow hp.out.ne_zero]
    simp [← coeff_zero_eq_eval_zero, coeffIdentity_52 _ (by omega : 0 < N + 1), decreasingByEqOne_2]
  · simp [rangeEqZero hp.out.ne_zero]

theorem powEqExpand_2 (B : ℤ_[p][X]) :
    ∃ D : ℤ_[p][X], B ^ p = expand ℤ_[p] p B + p * D := by
  obtain ⟨D, hD⟩ : C (p : ℤ_[p]) ∣ B ^ p - expand ℤ_[p] p B := by
    refine (C_dvd_iff_dvd_coeff _ _).2 fun i => ?_
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
      RingHom.mem_ker, ← coeff_map, Polynomial.map_sub, Polynomial.map_pow, map_expand,
      ZMod.expand_card, sub_self, coeff_zero]
  refine ⟨D, ?_⟩
  rw [← C_eq_natCast, ← hD]
  ring

theorem decreasingByIdentity_3 (n : ℕ) (b : ℕ → ℤ_[p]) (hb : ∀ i < n + 1, (b i : ℚ_[p]) = decreasingByInProof p i) :
    ∃ c : ℤ_[p], (c : ℚ_[p]) = decreasingByInProof p (n + 1) := by
  obtain ⟨E, hE⟩ := factorialEqAlgebraMap (p := p) (n + 1)
  obtain ⟨D, hD⟩ := powEqExpand_2 (aevalEqRange b (n + 1))
  set a := decreasingByInProof p (n + 1)
  set B : ℚ_[p][X] := aevalEqRange (decreasingByInProof p) (n + 1) with hB
  have hMatrixBound_2 : (aevalEqRange b (n + 1)).map (algebraMap ℤ_[p] ℚ_[p]) = B := by
    rw [polynomialMapSumGt]
    exact Finset.sum_congr rfl fun i hi => by
      beta_reduce
      rw [PadicInt.algebraMap_apply, hb i (Finset.mem_range.1 hi)]
  have hF : B ^ p = expand ℚ_[p] p B + p * D.map (algebraMap ℤ_[p] ℚ_[p]) := by
    simpa only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_natCast, map_expand, hMatrixBound_2] using
      congrArg (Polynomial.map (algebraMap ℤ_[p] ℚ_[p])) hD
  have hT : X ^ (n + 2) ∣
      (B + C a * X ^ (n + 1)) ^ p - (B ^ p + (p : ℚ_[p][X]) * (C a * X ^ (n + 1))) := by
    obtain ⟨k, hk⟩ := powAddExpansion B (C a * X ^ (n + 1)) p
    obtain ⟨B', hB'⟩ : X ∣ B ^ (p - 1) - 1 := by
      rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_sub, eval_pow, ← coeff_zero_eq_eval_zero, hB,
        coeffIdentity_52 _ n.succ_pos, decreasingByEqOne_2]
      simp
    refine ⟨(p : ℚ_[p][X]) * C a * B' + k * C a ^ 2 * X ^ n, ?_⟩
    rw [hk]
    linear_combination ((p : ℚ_[p][X]) * C a * X ^ (n + 1)) * hB'
  have hX : X ^ (n + 2) ∣ expand ℚ_[p] p (C a * X ^ (n + 1)) := by
    rw [map_mul, expand_C, map_pow, expand_X, ← pow_mul]
    exact (pow_dvd_pow X (by nlinarith [hp.out.two_le])).mul_left _
  have hA := powDvdDecreasingBy (p := p) (n + 1)
  rw [hE, addEqPow_9, map_add, ← hB] at hA
  have hP : X ^ (n + 2) ∣ (p : ℚ_[p][X]) * (C a * X ^ (n + 1) -
      (expand ℤ_[p] p (aevalEqRange b (n + 1)) * E - D).map (algebraMap ℤ_[p] ℚ_[p])) := by
    convert (dvd_sub hA hT).add (hX.mul_right (1 + (p : ℚ_[p][X]) * E.map (algebraMap _ _)))
      using 1
    rw [Polynomial.map_sub, Polynomial.map_mul, map_expand, hMatrixBound_2, hF]
    ring
  have hc := X_pow_dvd_iff.1 hP (n + 1) (by omega)
  rw [coeff_natCast_mul, coeff_sub, coeff_map, coeff_C_mul, coeff_X_pow_self, mul_one,
    mul_eq_zero] at hc
  exact ⟨_, (sub_eq_zero.1 (hc.resolve_left (by exact_mod_cast hp.out.ne_zero))).symm⟩

theorem decreasingByIdentity_2 (n : ℕ) : ∃ c : ℤ_[p], (c : ℚ_[p]) = decreasingByInProof p n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · exact ⟨1, by rw [decreasingByEqOne_2, PadicInt.coe_one]⟩
    choose! b hb using ih
    exact decreasingByIdentity_3 n b hb

variable (p) in
theorem powIdentity_137 : ∃ b : ℕ → ℤ_[p], b 0 = 1 ∧ b 1 = 1 ∧
    ∀ J : ℕ, DerivativeCondition (p ^ J) (aevalEqRange b (p ^ J)) (rangeInProof_22 p (fun _ => 1) J) := by
  choose b hb using decreasingByIdentity_2 (p := p)
  refine ⟨b, Subtype.ext ((hb 0).trans decreasingByEqOne_2), Subtype.ext ((hb 1).trans decreasingByEqOne), fun J => ?_⟩
  refine DerivativeCondition.keyMvPolynomial (algebraMap ℤ_[p] ℚ_[p]) Subtype.val_injective ?_
  simpa only [polynomialMapSumGt, rangeIdentity_39, map_one, PadicInt.algebraMap_apply, hb] using
    decreasingByGt (le_refl (p ^ J))

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.PowCompXCompTheory
