module
public import P.DiophantineApplications.PolynomialValueRadicals.CastRingHomSeparableCondition
public import P.DiophantineApplications.PolynomialValueRadicals.NumDen
public import P.DiophantineApplications.PolynomialValueRadicals.AbcStatementLeB
public import P.DiophantineApplications.PolynomialValueRadicals.HeightOneSpectrumAsIdeal
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

def corollariesInProof_10 (D C : ℕ → ℕ → ℕ → ℕ) (K : ℕ → ℕ) (e H n : ℕ) : ℕ :=
  (K (D e H n) + 1) * 3 ^ (C e H n)

private lemma natDegreeIdentity_6 (f : ℤ[X]) (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    (rangeNatDegree f a b : ℚ) = (b : ℚ) ^ f.natDegree * (f.map (Int.castRingHom ℚ)).eval ((a : ℚ) / b) := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  rw [eval_eq_sum_range, natDegree_map_eq_of_injective (RingHom.injective_int _), Finset.mul_sum, rangeNatDegree]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_map, eq_intCast, div_pow]
  conv_rhs => rw [← Nat.sub_add_cancel hi, pow_add]
  field_simp

private lemma logIdentity_78 {a b : ℤ} (hab : IsCoprime a b) (hb : b ≠ 0) :
    ht ((a : ℚ) / b) = log (max |(a : ℝ)| |(b : ℝ)|) := by
  set x : ℚ := (a : ℚ) / b with hx
  have hbq : (b : ℚ) ≠ 0 := Int.cast_ne_zero.2 hb
  have e : a * (x.den : ℤ) = x.num * b := by
    have h : (a : ℚ) * x.den = x.num * b := by
      rw [← Rat.mul_den_eq_num x, hx]
      field_simp
    exact_mod_cast h
  have hr : IsCoprime x.num (x.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 x.reduced
  have ha1Impl : a ∣ x.num := hab.dvd_of_dvd_mul_right ⟨(x.den : ℤ), by linear_combination -e⟩
  have ha2Impl : x.num ∣ a := hr.dvd_of_dvd_mul_right ⟨b, by linear_combination e⟩
  have hb1 : b ∣ (x.den : ℤ) := hab.symm.dvd_of_dvd_mul_left ⟨x.num, by linear_combination e⟩
  have hb2 : (x.den : ℤ) ∣ b := hr.symm.dvd_of_dvd_mul_left ⟨a, by linear_combination -e⟩
  have hnum : x.num.natAbs = a.natAbs := Int.natAbs_eq_of_dvd_dvd ha2Impl ha1Impl
  have hden : x.den = b.natAbs := by
    have := Int.natAbs_eq_of_dvd_dvd hb2 hb1
    simpa using this
  rw [ht, Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max, Nat.cast_max, hnum, hden,
    Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]

private lemma valuationLeOne_7 (v : HeightOneSpectrum (𝓞 ℚ)) (m : ℤ) : v.valuation ℚ (m : ℚ) ≤ 1 := by
  rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ) m]
  exact v.valuation_le_one _

private lemma valuationIffAsIdeal_2 (v : HeightOneSpectrum (𝓞 ℚ)) (m : ℤ) :
    v.valuation ℚ (m : ℚ) < 1 ↔ (m : 𝓞 ℚ) ∈ v.asIdeal := by
  rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ) m]
  exact v.valuation_lt_one_iff_mem _

private lemma naturalRadicalMemAsIdeal {v : HeightOneSpectrum (𝓞 ℚ)} {m : ℤ} (hm : m ≠ 0) (h : (m : 𝓞 ℚ) ∈ v.asIdeal) :
    ((naturalRadical m.natAbs : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := by
  have h1 : ((m.natAbs : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := by
    obtain ⟨c, hc⟩ := Int.dvd_natAbs.2 (dvd_refl m)
    have e : ((m.natAbs : ℕ) : 𝓞 ℚ) = (m : 𝓞 ℚ) * (c : 𝓞 ℚ) := by
      rw [← Int.cast_natCast, hc, Int.cast_mul]
    rw [e]
    exact v.asIdeal.mul_mem_right _ h
  obtain ⟨k, hk⟩ := Nat.dvd_prod_primeFactors_pow_self (Int.natAbs_ne_zero.2 hm)
  have h2 : ((naturalRadical m.natAbs : ℕ) : 𝓞 ℚ) ^ m.natAbs ∈ v.asIdeal := by
    rw [← Nat.cast_pow]
    unfold naturalRadical
    rw [hk, Nat.cast_mul]
    exact v.asIdeal.mul_mem_right _ h1
  exact v.isPrime.mem_of_pow_mem _ h2

private lemma maxLeExp_2 {f : ℤ[X]} {ε A : ℝ} (hQ : AevalNatDegreeCondition ℚ (f.map (Int.castRingHom ℚ)) ε A)
    {a b : ℤ} (hab : IsCoprime a b) (hbF : b * rangeNatDegree f a b ≠ 0) :
    max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - ε) ≤ exp A * (naturalRadical (b * rangeNatDegree f a b).natAbs : ℝ) := by
  set g : ℚ[X] := f.map (Int.castRingHom ℚ) with hg
  have hdegImpl : g.natDegree = f.natDegree := natDegree_map_eq_of_injective (RingHom.injective_int _) f
  have hb : b ≠ 0 := left_ne_zero_of_mul hbF
  have hF : rangeNatDegree f a b ≠ 0 := right_ne_zero_of_mul hbF
  set x : ℚ := (a : ℚ) / b with hx
  have logHeightLeFinrank := natDegreeIdentity_6 f a hb
  have hgx : aeval x g ≠ 0 := by
    rw [coe_aeval_eq_eval]
    intro h
    apply hF
    have h0 : (rangeNatDegree f a b : ℚ) = 0 := by rw [logHeightLeFinrank, ← hx, ← hg, h, mul_zero]
    exact_mod_cast h0
  set N : ℕ := naturalRadical (b * rangeNatDegree f a b).natAbs with hN
  have inlInr : N ≠ 0 := (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos).ne'
  have hmem : ∀ v : HeightOneSpectrum (𝓞 ℚ), 1 < v.valuation ℚ x ∨ v.valuation ℚ (aeval x g) < 1 →
      (N : 𝓞 ℚ) ∈ v.asIdeal ∨ False := by
    intro v hvImpl
    left
    refine naturalRadicalMemAsIdeal hbF ?_
    rw [Int.cast_mul]
    by_cases hvb : v.valuation ℚ (b : ℚ) < 1
    · exact v.asIdeal.mul_mem_right _ ((valuationIffAsIdeal_2 v b).1 hvb)
    have hvb1 : v.valuation ℚ (b : ℚ) = 1 := le_antisymm (valuationLeOne_7 v b) (not_lt.1 hvb)
    refine v.asIdeal.mul_mem_left _ ((valuationIffAsIdeal_2 v _).1 ?_)
    rcases hvImpl with hvImpl | hvImpl
    · rw [hx, map_div₀, hvb1, div_one] at hvImpl
      exact absurd (valuationLeOne_7 v a) (not_le.2 hvImpl)
    · rw [logHeightLeFinrank, map_mul, map_pow, hvb1, one_pow, one_mul, ← hx, ← hg, ← coe_aeval_eq_eval]
      exact hvImpl
  have htc : heightOneSpectrumValuation g x ≤ log N := by
    have h1 := heightOneSpectrumBound_2 (heightOneSpectrumMemAsIdeal_2 (F := ℚ) inlInr)
      (by simp : {v : HeightOneSpectrum (𝓞 ℚ) | False}.Finite) hmem
    have h2 := heightOneSpectrumAsIdeal ℚ N inlInr
    simp only [Module.finrank_self, Nat.cast_one, div_one] at h2
    simp only [finsum_false, finsum_zero, add_zero] at h1
    rw [heightOneSpectrumValuation, Module.finrank_self, Nat.cast_one, div_one]
    exact h1.trans h2
  have key := hQ x hgx
  rw [hdegImpl, hx, logIdentity_78 hab hb, ← hx] at key
  have hH : 0 < max |(a : ℝ)| |(b : ℝ)| :=
    lt_of_lt_of_le (abs_pos.2 (Int.cast_ne_zero.2 hb)) (le_max_right _ _)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero inlInr
  calc max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - ε)
      = exp (((f.natDegree : ℝ) - 1 - ε) * log (max |(a : ℝ)| |(b : ℝ)|)) := by
        rw [rpow_def_of_pos hH, mul_comm (log _)]
    _ ≤ exp (A + log N) := exp_le_exp.2 (by linarith)
    _ = exp A * N := by rw [exp_add, exp_log hNpos]

private lemma expLePow_26 (K C : ℕ) : exp (log ((K : ℝ) + 1) + C) ≤ ((K : ℝ) + 1) * 3 ^ C := by
  have hK : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  rw [exp_add, exp_log hK]
  refine mul_le_mul_of_nonneg_left ?_ hK.le
  rw [← exp_one_rpow, rpow_natCast]
  exact pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le C

theorem logNatDegree {D C : ℕ → ℕ → ℕ → ℕ} {K : ℕ → ℕ} (hM : CastRingHomSeparableCondition_22 D C)
    (hK : ∀ m : ℕ, NaturalInequalityAt (1 / ((m : ℝ) + 1)) (K m)) : CastRingHomSeparableCondition_3 (corollariesInProof_10 D C K) := by
  intro f hf H n hH a b hab hbF
  have hA := logInProof_118 (by positivity) (hK (D f.natDegree H n))
  have hQ := hM f hf H n hH ℚ _ hA
  refine (maxLeExp_2 hQ hab hbF).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  simpa only [corollariesInProof_10, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
    using expLePow_26 (K (D f.natDegree H n)) (C f.natDegree H n)

private lemma primrecGtPow_8 : Primrec fun c : ℕ => 3 ^ c := by
  refine (Primrec.nat_iterate (h := fun _ x => 3 * x) Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.const 3) Primrec.snd).to₂).of_eq fun c => ?_
  simp only [id]
  induction c with
  | zero => simp
  | succ c ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_comm]

theorem computableGt_111 {D C : ℕ → ℕ → ℕ → ℕ} {K : ℕ → ℕ}
    (hD : Computable fun p : ℕ × ℕ × ℕ => D p.1 p.2.1 p.2.2)
    (hC : Computable fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2) (hK : Computable K) :
    Computable fun p : ℕ × ℕ × ℕ => corollariesInProof_10 D C K p.1 p.2.1 p.2.2 :=
  (Primrec.nat_mul.to_comp.comp (Computable.succ.comp (hK.comp hD)) (primrecGtPow_8.to_comp.comp hC) :)

end Corollaries
