import P.EffectiveLogDerivatives.TangentVectorBounds.Chart2

noncomputable section

namespace Arithmetic.TangentVectorBounds

open Arithmetic.V Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.UltrafilterLogDerivatives.mvPolynomialMatrix Arithmetic.V.EffectiveLogDerivatives
open Fintype (card)

namespace NumberFieldFinrankCondition_45

lemma padicNormLeOne_7 {q : ℕ} [Fact q.Prime] (x : ℚ) (h : ¬q ∣ x.den) : padicNorm q x ≤ 1 := by
  rw [← Rat.num_div_den x, padicNorm.div, (padicNorm.nat_eq_one_iff _).2 h, div_one]
  exact padicNorm.of_int _

lemma isAlgebraicGt {q : ℕ} (hq : q.Prime) (x : ℚ) :
    ∃ r : ℚ, padicNorm q (x - r) ≤ 1 ∧ ∀ q' : ℕ, q'.Prime → q' ≠ q → padicNorm q' r ≤ 1 := by
  haveI := Fact.mk hq
  obtain ⟨e, he⟩ : ∃ e, e = x.den.factorization q := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = x.den / q ^ e := ⟨_, rfl⟩
  have hqb : Nat.Coprime q b := by rw [hb, he]; exact Nat.coprime_ordCompl hq x.den_ne_zero
  have hPrimeNatAbs : ¬q ∣ b := (Nat.Prime.coprime_iff_not_dvd hq).1 hqb
  have hcop : Nat.Coprime b (q ^ e) := (Nat.Coprime.pow_left e hqb).symm
  have hmul : q ^ e * b = x.den := by rw [hb, he]; exact Nat.ordProj_mul_ordCompl_eq_self _ _
  have hrootsInProof_8 := Nat.gcd_eq_gcd_ab b (q ^ e)
  rw [hcop.gcd_eq_one, Nat.cast_one] at hrootsInProof_8
  obtain ⟨Q, hQ⟩ : ∃ Q : ℚ, Q = ((q ^ e : ℕ) : ℚ) := ⟨_, rfl⟩
  have hAevalGtElim : Q ≠ 0 := by rw [hQ]; exact Nat.cast_ne_zero.2 (pow_ne_zero _ hq.ne_zero)
  have hb0Impl : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun h => hPrimeNatAbs (h ▸ dvd_zero q)
  have hMvPolynomial_7 : (b : ℚ) * (Nat.gcdA b (q ^ e) : ℚ) + Q * (Nat.gcdB b (q ^ e) : ℚ) = 1 := by
    rw [hQ]; exact_mod_cast hrootsInProof_8.symm
  refine ⟨(x.num : ℚ) * (Nat.gcdA b (q ^ e) : ℚ) / Q, ?_, fun q' hq' hNeInProof => ?_⟩
  · have hx : x - (x.num : ℚ) * (Nat.gcdA b (q ^ e) : ℚ) / Q = (x.num : ℚ) * (Nat.gcdB b (q ^ e) : ℚ) / b := by
      have hden : (x.den : ℚ) = Q * b := by rw [hQ, ← Nat.cast_mul, hmul]
      have hx0 : x = (x.num : ℚ) / (Q * b) := by rw [← hden]; exact (Rat.num_div_den x).symm
      obtain ⟨n, hn⟩ : ∃ n : ℤ, n = x.num := ⟨_, rfl⟩
      rw [← hn] at hx0 ⊢
      rw [hx0, div_sub_div _ _ (mul_ne_zero hAevalGtElim hb0Impl) hAevalGtElim, div_eq_div_iff (mul_ne_zero (mul_ne_zero hAevalGtElim hb0Impl) hAevalGtElim) hb0Impl]
      linear_combination (-(n : ℚ) * Q * b) * hMvPolynomial_7
    rw [hx, padicNorm.div, (padicNorm.nat_eq_one_iff _).2 hPrimeNatAbs, div_one]
    have := padicNorm.of_int (p := q) (x.num * Nat.gcdB b (q ^ e))
    push_cast at this
    exact this
  · haveI := Fact.mk hq'
    have hnd : ¬q' ∣ q ^ e := fun h => hNeInProof ((Nat.prime_dvd_prime_iff_eq hq' hq).1 (hq'.dvd_of_dvd_pow h))
    rw [hQ, padicNorm.div, (padicNorm.nat_eq_one_iff _).2 hnd, div_one]
    have := padicNorm.of_int (p := q') (x.num * Nat.gcdA b (q ^ e))
    push_cast at this
    exact this

lemma padicNormLeOne_2 {Φ τ : Type} [Fintype Φ] [Fintype τ] (Λ : ℝ) (f : Φ → ℚ) (m : Φ → τ → ℚ)
    (ρ : Nat.Primes → τ → ℚ) (hm : ∀ φ a, |(m φ a : ℝ)| ≤ Real.exp Λ)
    (primesInProof_24 : ∀ (q : Nat.Primes) φ a, padicNorm q (m φ a - padicValRat q (f φ) * ρ q a) ≤ 1)
    (h : Φ → ℚ) (hloc : ∀ w, ∃ c : τ → ℚ, ∀ φ, elimPadicNorm w (h φ + ∑ a, c a * m φ a) ≤ bound Λ w) :
    ∃ r : τ → ℚ, (∀ φ, |((h φ + ∑ a, r a * m φ a : ℚ) : ℝ)| ≤ Real.exp (Λ + card τ)) ∧
      ∀ q : Nat.Primes, ∃ d : τ → ℚ, (∀ a, padicNorm q (d a) ≤ 1) ∧
        ∀ φ, padicNorm q (h φ + ∑ a, r a * m φ a - padicValRat q (f φ) * ∑ a, d a * ρ q a) ≤ 1 := by
  classical
  choose padicIntDistinct algebraMapInProof_149 using hloc
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ∏ φ, (h φ).den := ⟨_, rfl⟩
  have inlInr : 0 < N := hN ▸ Finset.prod_pos fun φ _ => (h φ).pos
  obtain ⟨S, hSd⟩ : ∃ S : Finset Nat.Primes, S = (Finset.range (N + 1)).subtype Nat.Prime := ⟨_, rfl⟩
  have hS : ∀ q : Nat.Primes, q ∉ S → ∀ φ, padicNorm q (h φ) ≤ 1 := by
    intro q hq φ
    haveI := Fact.mk q.2
    refine padicNormLeOne_7 _ fun hd => hq ?_
    rw [hSd]
    have h1 : (q : ℕ) ∣ N := hN ▸ hd.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ φ))
    have := Nat.le_of_dvd inlInr h1
    exact Finset.mem_subtype.2 (Finset.mem_range.2 (by omega))
  choose part hp1 hp2 using fun (q : Nat.Primes) (x : ℚ) => isAlgebraicGt q.2 x
  obtain ⟨r, hr⟩ : ∃ r : τ → ℚ, r = fun a => (∑ q ∈ S, part q (padicIntDistinct (some q) a)) +
      round (padicIntDistinct none a - ∑ q ∈ S, part q (padicIntDistinct (some q) a)) := ⟨_, rfl⟩
  have hri : ∀ a, |r a - padicIntDistinct none a| ≤ 1 := by
    intro a
    have h1 := abs_sub_round (padicIntDistinct none a - ∑ q ∈ S, part q (padicIntDistinct (some q) a))
    have e : r a - padicIntDistinct none a = -((padicIntDistinct none a - ∑ q ∈ S, part q (padicIntDistinct (some q) a)) -
        round (padicIntDistinct none a - ∑ q ∈ S, part q (padicIntDistinct (some q) a))) := by rw [hr]; ring
    rw [e, abs_neg]
    linarith
  refine ⟨r, fun φ => ?_, fun q => ?_⟩
  · have h0 := algebraMapInProof_149 none φ
    simp only [elimPadicNorm, bound, Option.elim_none] at h0
    have e : h φ + ∑ a, r a * m φ a = (h φ + ∑ a, padicIntDistinct none a * m φ a) + ∑ a, (r a - padicIntDistinct none a) * m φ a := by
      rw [add_assoc, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by ring
    have hsum : |(((∑ a, (r a - padicIntDistinct none a) * m φ a : ℚ)) : ℝ)| ≤ card τ * Real.exp Λ := by
      rw [Rat.cast_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ a, |(((r a - padicIntDistinct none a) * m φ a : ℚ) : ℝ)| ≤ ∑ _a : τ, Real.exp Λ := Finset.sum_le_sum fun a _ => by
            rw [Rat.cast_mul, abs_mul]
            have h1 : |((r a - padicIntDistinct none a : ℚ) : ℝ)| ≤ 1 := by exact_mod_cast hri a
            calc _ ≤ 1 * Real.exp Λ := mul_le_mul h1 (hm φ a) (abs_nonneg _) zero_le_one
              _ = _ := one_mul _
        _ = card τ * Real.exp Λ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hexpImpl : Real.exp Λ + card τ * Real.exp Λ ≤ Real.exp (Λ + card τ) := by
      rw [Real.exp_add]
      have := Real.add_one_le_exp (card τ : ℝ)
      nlinarith [Real.exp_pos Λ]
    rw [e, Rat.cast_add]
    have a0 := abs_le.1 h0
    have a1 := abs_le.1 hsum
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · haveI := Fact.mk q.2
    obtain ⟨c0, hc0⟩ : ∃ c0 : τ → ℚ, c0 = fun a => if q ∈ S then padicIntDistinct (some q) a else 0 := ⟨_, rfl⟩
    have hd : ∀ a, padicNorm q (r a - c0 a) ≤ 1 := by
      intro a
      have e : r a - c0 a = (∑ q' ∈ S, (part q' (padicIntDistinct (some q') a) - if q' = q then padicIntDistinct (some q') a else 0)) +
          (round (padicIntDistinct none a - ∑ q ∈ S, part q (padicIntDistinct (some q) a)) : ℚ) := by
        rw [hr, hc0, Finset.sum_sub_distrib, Finset.sum_ite_eq']
        ring
      rw [e]
      refine padicNorm.nonarchimedean.trans (max_le (padicNorm.sum_le' (fun q' _ => ?_) zero_le_one)
        (padicNorm.of_int _))
      by_cases hq' : q' = q
      · subst hq'
        rw [if_pos rfl, ← padicNorm.neg, neg_sub]
        exact hp1 q' _
      · rw [if_neg hq', sub_zero]
        exact hp2 q' _ q q.2 fun h => hq' (Subtype.ext h.symm)
    refine ⟨fun a => r a - c0 a, hd, fun φ => ?_⟩
    have e : h φ + ∑ a, r a * m φ a - padicValRat q (f φ) * ∑ a, (r a - c0 a) * ρ q a =
        (h φ + ∑ a, c0 a * m φ a) + ∑ a, (r a - c0 a) * (m φ a - padicValRat q (f φ) * ρ q a) := by
      have h1 : ∀ a, r a * m φ a = c0 a * m φ a + (r a - c0 a) * (m φ a - padicValRat q (f φ) * ρ q a) +
          padicValRat q (f φ) * ((r a - c0 a) * ρ q a) := fun a => by ring
      rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [e]
    refine padicNorm.nonarchimedean.trans (max_le ?_ (padicNorm.sum_le' (fun a _ => ?_) zero_le_one))
    · by_cases hqS : q ∈ S
      · have h1 := algebraMapInProof_149 (some q) φ
        simp only [elimPadicNorm, bound, Option.elim_some] at h1
        rw [hc0]
        simp only [if_pos hqS]
        exact_mod_cast h1
      · rw [hc0]
        simp only [if_neg hqS, zero_mul, Finset.sum_const_zero, add_zero]
        exact hS q hqS φ
    · rw [padicNorm.mul]
      calc padicNorm q (r a - c0 a) * padicNorm q (m φ a - padicValRat q (f φ) * ρ q a) ≤ 1 * 1 :=
            mul_le_mul (hd a) (primesInProof_24 q φ a) (padicNorm.nonneg _) zero_le_one
        _ = 1 := one_mul 1

end NumberFieldFinrankCondition_45

theorem elimInProof_99 : NumberFieldFinrankCondition_45 := by
  intro Φ κ τ _ _ _ E Λ f m h hP hloc
  obtain ⟨hm, hq⟩ := hP
  choose ρ hEqInProof_46 hρ primesInProof_24 using hq
  choose r hr using fun k => NumberFieldFinrankCondition_45.padicNormLeOne_2 Λ f m ρ hm primesInProof_24 (fun φ => h φ k) (hloc k)
  choose d hd hvalImpl using fun k q => (hr k).2 q
  refine ⟨r, fun φ x => ?_, fun q => ⟨Sum.elim (fun k => ∑ a, d k q a * ρ q a) (ρ q), fun hCoeffEqPolynomial => ?_,
    fun x => ?_, fun φ x => ?_⟩⟩
  · rcases x with k | a
    · exact (hr k).1 φ
    · exact (hm φ a).trans (Real.exp_le_exp.2 (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  · funext x
    rcases x with k | a
    · simp [hEqInProof_46 q hCoeffEqPolynomial]
    · simp [hEqInProof_46 q hCoeffEqPolynomial]
  · rcases x with k | a
    · haveI := Fact.mk q.2
      show padicNorm q (∑ a, d k q a * ρ q a) ≤ ((q : ℕ) : ℚ)
      refine padicNorm.sum_le' (fun a _ => ?_) (Nat.cast_nonneg _)
      rw [padicNorm.mul]
      calc padicNorm q (d k q a) * padicNorm q (ρ q a) ≤ 1 * ((q : ℕ) : ℚ) :=
            mul_le_mul (hd k q a) (hρ q a) (padicNorm.nonneg _) zero_le_one
        _ = _ := one_mul _
    · exact hρ q a
  · rcases x with k | a
    · exact hvalImpl k q φ
    · exact primesInProof_24 q φ a

end Arithmetic.TangentVectorBounds
