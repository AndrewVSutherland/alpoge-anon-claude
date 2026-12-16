import P.ArithmeticHyperbolicity.SpecializationHeights.ArithmeticCondition
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Resultant.Basic

noncomputable section

open Height Polynomial Filter Asymptotics

namespace Arithmetic.BombieriLang.DegreeOfDegreeOfMulLeTheory

theorem evalDistinct_37 (p : Polynomial ℚ) :
    ∃ (P : ℕ → ℤ) (c : ℤ), c ≠ 0 ∧ ∀ n : ℕ, (P n : ℚ) = c * p.eval (n : ℚ) := by
  obtain ⟨c, hc, hP⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  refine ⟨fun n => (IsLocalization.integerNormalization (nonZeroDivisors ℤ) p).eval (n : ℤ), c,
    nonZeroDivisors.ne_zero hc, fun n => ?_⟩
  have := congrArg (Polynomial.eval ((n : ℤ) : ℚ)) hP
  simpa [zsmul_eq_mul] using this

theorem kDvdR (f g : Polynomial ℚ) (hfg : IsCoprime f g) :
    ∃ (a b : ℕ → ℤ) (B R : ℤ), B ≠ 0 ∧ R ≠ 0 ∧ ∀ n : ℕ,
      (a n : ℚ) = B * f.eval (n : ℚ) ∧ (b n : ℚ) = B * g.eval (n : ℚ) ∧
        ∀ k : ℤ, k ∣ a n → k ∣ b n → k ∣ R := by
  obtain ⟨u, v, huv⟩ := hfg
  obtain ⟨filterInProof, cf, hcf, hPf⟩ := evalDistinct_37 f
  obtain ⟨LtPowSelfCondition, cg, hcg, boundedDegree_141⟩ := evalDistinct_37 g
  obtain ⟨ComapIdentityIsGaloisCondition, isUnitComap, hcu, hAsIdealIff⟩ := evalDistinct_37 u
  obtain ⟨elimInProof_6, comapIffValuation, hcvImpl, hPv⟩ := evalDistinct_37 v
  refine ⟨fun n => cg * filterInProof n, fun n => cf * LtPowSelfCondition n, cf * cg, cf * cg * isUnitComap * comapIffValuation,
    mul_ne_zero hcf hcg, mul_ne_zero (mul_ne_zero (mul_ne_zero hcf hcg) hcu) hcvImpl,
    fun n => ⟨?_, ?_, ?_⟩⟩
  · push_cast
    rw [hPf n]
    ring
  · push_cast
    rw [boundedDegree_141 n]
    ring
  · intro k hka hkbImpl
    have key : comapIffValuation * ComapIdentityIsGaloisCondition n * (cg * filterInProof n) + isUnitComap * elimInProof_6 n * (cf * LtPowSelfCondition n) = cf * cg * isUnitComap * comapIffValuation := by
      have h1 := congrArg (Polynomial.eval (n : ℚ)) huv
      simp only [eval_add, eval_mul, eval_one] at h1
      have : ((comapIffValuation * ComapIdentityIsGaloisCondition n * (cg * filterInProof n) + isUnitComap * elimInProof_6 n * (cf * LtPowSelfCondition n) : ℤ) : ℚ) =
          ((cf * cg * isUnitComap * comapIffValuation : ℤ) : ℚ) := by
        push_cast
        rw [hAsIdealIff n, hPv n, hPf n, boundedDegree_141 n]
        linear_combination ((cf : ℚ) * cg * isUnitComap * comapIffValuation) * h1
      exact_mod_cast this
    rw [← key]
    exact dvd_add (dvd_mul_of_dvd_right hka _) (dvd_mul_of_dvd_right hkbImpl _)

theorem maxLeMulHeight (a b R : ℤ) (hb : b ≠ 0) (hR : R ≠ 0)
    (hdvd : ∀ k : ℤ, k ∣ a → k ∣ b → k ∣ R) :
    max |(a : ℝ)| |(b : ℝ)| ≤ |(R : ℝ)| * mulHeight₁ ((a : ℚ) / b) := by
  set q : ℚ := (a : ℚ) / b with hq
  have hqb : (q.num : ℚ) * b = a * q.den := by
    have h1 : q * b = a := by
      rw [hq]
      field_simp
    rw [← Rat.mul_den_eq_num q]
    linear_combination (q.den : ℚ) * h1
  have hNumEqDen_2 : q.num * b = a * q.den := by exact_mod_cast hqb
  have hden : (q.den : ℤ) ∣ b := by
    refine Int.dvd_of_dvd_mul_right_of_gcd_one (b := q.num) ⟨a, by rw [hNumEqDen_2]; ring⟩ ?_
    rw [Int.gcd_comm]
    exact q.reduced
  obtain ⟨k, hk⟩ := hden
  have hak : a = q.num * k := by
    have hd0Impl : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.den_nz
    apply mul_left_cancel₀ hd0Impl
    linear_combination (-1 : ℤ) * hNumEqDen_2 + q.num * hk
  have hValueEqZero_15 : k ∣ R := hdvd k ⟨q.num, by rw [hak]; ring⟩ ⟨q.den, by rw [hk]; ring⟩
  have hLeOfDvdIdentity_5 : |k| ≤ |R| := Int.le_of_dvd (abs_pos.mpr hR) ((abs_dvd_abs _ _).mpr hValueEqZero_15)
  have hk' : |(k : ℝ)| ≤ |(R : ℝ)| := by exact_mod_cast hLeOfDvdIdentity_5
  have ha' : |(a : ℝ)| = |(q.num : ℝ)| * |(k : ℝ)| := by
    rw [hak]
    push_cast
    exact abs_mul _ _
  have hb' : |(b : ℝ)| = (q.den : ℝ) * |(k : ℝ)| := by
    rw [hk]
    push_cast
    rw [abs_mul, Nat.abs_cast]
  rw [Rat.mulHeight₁_eq_max, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
  apply max_le
  · rw [ha', mul_comm]
    exact mul_le_mul hk' (le_max_left _ _) (abs_nonneg _) (abs_nonneg _)
  · rw [hb', mul_comm]
    exact mul_le_mul hk' (le_max_right _ _) (Nat.cast_nonneg _) (abs_nonneg _)

theorem natDegreePos_9 (h : Polynomial ℚ) (hh : h ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (n : ℝ) ^ h.natDegree ≤ K * |((h.eval (n : ℚ) : ℚ) : ℝ)| := by
  set H := h.map (algebraMap ℚ ℝ) with hH
  have hAlgebraMapNeZero : (h.leadingCoeff : ℝ) ≠ 0 := by
    exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hh
  obtain ⟨c, hc, hw⟩ := (Polynomial.isEquivalent_atTop_lead (P := H)).symm.isBigO.exists_pos
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually hw.bound)
  refine ⟨c / |(h.leadingCoeff : ℝ)|, div_pos hc (abs_pos.mpr hAlgebraMapNeZero), N, fun n hn => ?_⟩
  have hbound := hN n hn
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast, hH,
    Polynomial.eval_natCast_map] at hbound
  rw [div_mul_eq_mul_div, le_div_iff₀ (abs_pos.mpr hAlgebraMapNeZero), mul_comm]
  simpa using hbound

theorem evalNeMax (f g : Polynomial ℚ) (hfg : IsCoprime f g) :
    ∃ (C' : ℝ) (N₀ : ℕ), ∀ n : ℕ, N₀ ≤ n → g.eval (n : ℚ) ≠ 0 →
      ((max f.natDegree g.natDegree : ℕ) : ℝ) * Real.log n ≤
        logHeight₁ (f.eval (n : ℚ) / g.eval (n : ℚ)) + C' := by
  obtain ⟨a, b, B, R, hB, hR, hab⟩ := kDvdR f g hfg
  set d := max f.natDegree g.natDegree with hd
  have hInrIdentity : ∃ h : Polynomial ℚ, h.natDegree = d ∧ ∀ n : ℕ,
      |(B : ℝ)| * |((h.eval (n : ℚ) : ℚ) : ℝ)| ≤ max |(a n : ℝ)| |(b n : ℝ)| := by
    rcases le_total g.natDegree f.natDegree with hle | hle
    · refine ⟨f, (max_eq_left hle).symm, fun n => le_trans (le_of_eq ?_) (le_max_left _ _)⟩
      rw [← abs_mul]
      congr 1
      exact_mod_cast (hab n).1.symm
    · refine ⟨g, (max_eq_right hle).symm, fun n => le_trans (le_of_eq ?_) (le_max_right _ _)⟩
      rw [← abs_mul]
      congr 1
      exact_mod_cast (hab n).2.1.symm
  obtain ⟨h, hNatDegreeEqPolynomial, hValuation⟩ := hInrIdentity
  rcases Nat.eq_zero_or_pos d with hd0Impl | hDPos
  · refine ⟨0, 0, fun n _ _ => ?_⟩
    rw [hd0Impl]
    simpa using zero_le_logHeight₁ _
  have listHeightLog : h ≠ 0 := by
    rintro rfl
    simp at hNatDegreeEqPolynomial
    omega
  obtain ⟨K, hK, N, hN⟩ := natDegreePos_9 h listHeightLog
  refine ⟨Real.log (K * |(R : ℝ)| / |(B : ℝ)|), max N 1, fun n hn hg => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnN : N ≤ n := le_of_max_le_left hn
  have hQExpansionIdentity : (B : ℚ) ≠ 0 := by exact_mod_cast hB
  have hbnImpl : b n ≠ 0 := by
    intro h0
    have hb0Impl := (hab n).2.1
    rw [h0, Int.cast_zero] at hb0Impl
    exact hg ((mul_eq_zero.1 hb0Impl.symm).resolve_left hQExpansionIdentity)
  have hq : f.eval (n : ℚ) / g.eval (n : ℚ) = (a n : ℚ) / (b n : ℚ) := by
    rw [(hab n).1, (hab n).2.1, mul_div_mul_left _ _ hQExpansionIdentity]
  have hA := maxLeMulHeight (a n) (b n) R hbnImpl hR (hab n).2.2
  rw [hq, logHeight₁_eq_log_mulHeight₁]
  have hB' : 0 < |(B : ℝ)| := abs_pos.mpr (by exact_mod_cast hB)
  have hR' : 0 < |(R : ℝ)| := abs_pos.mpr (by exact_mod_cast hR)
  have hH : 0 < mulHeight₁ ((a n : ℚ) / b n) := mulHeight₁_pos _
  have hpowImpl : (n : ℝ) ^ d ≤ K * |(R : ℝ)| / |(B : ℝ)| * mulHeight₁ ((a n : ℚ) / b n) := by
    have h1 := hN n hnN
    rw [hNatDegreeEqPolynomial] at h1
    calc (n : ℝ) ^ d ≤ K * |((h.eval (n : ℚ) : ℚ) : ℝ)| := h1
      _ ≤ K * (|(R : ℝ)| * mulHeight₁ ((a n : ℚ) / b n) / |(B : ℝ)|) := by
        gcongr
        rw [le_div_iff₀ hB', mul_comm]
        exact (hValuation n).trans hA
      _ = K * |(R : ℝ)| / |(B : ℝ)| * mulHeight₁ ((a n : ℚ) / b n) := by ring
  have hnpos : (0 : ℝ) < (n : ℝ) ^ d := by
    have : (0 : ℝ) < n := by exact_mod_cast hn1
    positivity
  calc (d : ℝ) * Real.log n = Real.log ((n : ℝ) ^ d) := (Real.log_pow (n : ℝ) d).symm
    _ ≤ Real.log (K * |(R : ℝ)| / |(B : ℝ)| * mulHeight₁ ((a n : ℚ) / b n)) :=
      Real.log_le_log hnpos hpowImpl
    _ = Real.log (mulHeight₁ ((a n : ℚ) / b n)) + Real.log (K * |(R : ℝ)| / |(B : ℝ)|) := by
      rw [Real.log_mul (by positivity) hH.ne', add_comm]

end Arithmetic.BombieriLang.DegreeOfDegreeOfMulLeTheory
