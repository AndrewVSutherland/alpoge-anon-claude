import P.NumberFieldAbc.HasseDerivatives.ExistsLift

section

noncomputable section
namespace Arithmetic.Variants.Toolkit.SymbolBound
namespace ArithmeticVariantsCondition_12
open Polynomial Arithmetic.One

variable {L : Type} [Field L] [CharZero L]

theorem coeffEqZero_25 {m : ℕ} {P : (PowerSeries L)[X]} (hP : P.Monic)
    (hm : P.natDegree = m)
    (hs : ∀ s ∈ rangeCoeff_2 m P, PowerSeries.coeff 0 s = 0 → s = 0) (k : ℕ)
    (hk : PowerSeries.coeff 0 (P.coeff k) = 0) : P.coeff k = 0 := by
  rcases lt_trichotomy k m with h | rfl | h
  · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    apply hs _ _ hk
    simp only [rangeCoeff_2, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl ⟨k, h, rfl⟩)
  · rw [← hm, hP.coeff_natDegree] at hk
    simp at hk
  · exact coeff_eq_zero_of_natDegree_lt (hm ▸ h)

theorem monicEqN {n : ℕ} {g : (PowerSeries L)[X]} (hg : g.Monic)
    (hd : g.natDegree = n + 1) :
    (derivativeInProof n g).Monic ∧ (derivativeInProof n g).natDegree = n := by
  have hle : (derivativeInProof n g).natDegree ≤ n := by
    unfold derivativeInProof
    refine (natDegree_smul_le _ _).trans ((natDegree_derivative_le g).trans ?_)
    omega
  have hc : (derivativeInProof n g).coeff n = 1 := by
    have h1 : g.coeff (n + 1) = 1 := by rw [← hd]; exact hg.coeff_natDegree
    simp only [derivativeInProof, coeff_smul, coeff_derivative, h1, one_mul]
    rw [show ((n : PowerSeries L) + 1) =
        algebraMap ℚ (PowerSeries L) (n + 1) by simp, Algebra.smul_def,
      ← map_mul, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero n), map_one]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one n hle hc, le_antisymm hle ?_⟩
  exact le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero)

theorem monicEqN_2 (n k : ℕ) (g : (PowerSeries L)[X]) :
    (aevalDerivative n k g).Monic ∧ (aevalDerivative n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [aevalDerivative, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem sMemRangeCoeff {n : ℕ} {g : (PowerSeries L)[X]} {s : PowerSeries L} :
    (s ∈ rangeCoeff_2 n (derivativeInProof n g) → s ∈ rangeCoeff_2 (n + 1) g) ∧
    (∀ k ≤ n, s ∈ rangeCoeff_2 n (aevalDerivative n k g) → s ∈ rangeCoeff_2 (n + 1) g) ∧
    (∀ k ≤ n, s = g.coeff k → s ∈ rangeCoeff_2 (n + 1) g) := by
  simp only [rangeCoeff_2, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨fun h => Or.inl (Or.inr h), fun k hk h => Or.inr ⟨k, by omega, h⟩,
    fun k hk h => Or.inl (Or.inl ⟨k, by omega, h.symm⟩)⟩

omit [CharZero L] in
theorem hasseDerivEqOne {n : ℕ} {g : (PowerSeries L)[X]} (hg : g.Monic) (hd : g.natDegree = n + 1) :
    hasseDeriv (n + 1) g = 1 := by
  have h0 : (hasseDeriv (n + 1) g).natDegree = 0 := by
    have := natDegree_hasseDeriv_le g (n + 1)
    omega
  have h1 : g.coeff (n + 1) = 1 := by rw [← hd]; exact hg.coeff_natDegree
  rw [eq_C_of_natDegree_eq_zero h0, hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one,
      one_mul, h1, C_1]

omit [CharZero L] in
theorem hasseDerivEqCoeff (k : ℕ) (g : (PowerSeries L)[X]) : (hasseDeriv k g).eval 0 =
    g.coeff k := by
  rw [← coeff_zero_eq_eval_zero, hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul]

omit [CharZero L] in
theorem powerSeriesIdentity (p : (PowerSeries L)[X]) (a : PowerSeries L) :
    PowerSeries.coeff 0 (p.eval a) = (p.map PowerSeries.constantCoeff).eval
        (PowerSeries.coeff 0 a) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      eval_map,
    eval₂_hom]

omit [CharZero L] in
theorem derivativeEqRange {N : ℕ} {G : L[X]} (hG : G.natDegree ≤ N) :
    (derivative G).eval 1 = ∑ k ∈ Finset.range (N + 1), (k : L) * G.coeff k := by
  have hlt : (derivative G).natDegree < N + 1 := by
    have := natDegree_derivative_le G
    omega
  rw [eval_eq_sum_range' hlt, Finset.sum_range_succ' (fun k => (k : L) * G.coeff k),
      Finset.sum_range_succ,
    coeff_derivative, coeff_eq_zero_of_natDegree_lt (show G.natDegree < N + 1 by omega)]
  simp only [one_pow, mul_one, zero_mul, add_zero, Nat.cast_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_derivative]
  push_cast
  ring

omit [CharZero L] in
theorem powerSeriesIdentity_13 {s : PowerSeries L} (hs : s = 0 ∨ PowerSeries.coeff 0 s ≠ 0) :
    PowerSeries.coeff 0 s * powerSeriesCoeff s = PowerSeries.coeff 1 s := by
  rcases hs with rfl | hs
  · simp [powerSeriesCoeff]
  · rw [powerSeriesCoeff]
    field_simp

theorem logBound_5 {n d : ℕ} {M : ℝ} (hnd : n + 1 ≤ d) (hM : 1 ≤ M) :
    2 + (n + 2 : ℝ) * 4 ^ (n + 1) * M ≤ 4 * d * 4 ^ d * M := by
  have h4 : (4 : ℝ) ^ (n + 1) ≤ 4 ^ d := pow_le_pow_right₀ (by norm_num) hnd
  have hToListEqSublist : (n : ℝ) + 1 ≤ d := by exact_mod_cast hnd
  have hd1Impl : (1 : ℝ) ≤ d := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hCardEqBy_9 : (4 : ℝ) ≤ 4 ^ d := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega : 1 ≤ d)
  have hP : (4 : ℝ) ≤ 4 ^ d * M := by nlinarith
  have h1 : (n + 2 : ℝ) * 4 ^ (n + 1) ≤ (d + 1) * 4 ^ d :=
    mul_le_mul (by linarith) h4 (by positivity) (by positivity)
  have h2 : (n + 2 : ℝ) * 4 ^ (n + 1) * M ≤ (d + 1) * (4 ^ d * M) := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hd1Impl) (by positivity : (0 : ℝ) ≤ 4 ^ d * M)]

end ArithmeticVariantsCondition_12

open Polynomial Arithmetic.One ArithmeticVariantsCondition_12 in
theorem maxFactorial_4 : ArithmeticVariantsCondition_12 := by
  intro hCB hUInclusion hIdealIdentity hNCImpl scaleInProof_5 hFLeM_2 L _ _ _ w d n hnd ih g hg hdegImpl hsym x hx hx0
  set M := max 1 (w (d.factorial : L))⁻¹ with hMdefImpl
  set c := 4 * (d : ℝ) * 4 ^ d * M with hCEqAdd
  set B := c ^ n with hBdefImpl
  have hM : 1 ≤ M := le_max_left _ _
  have hd1Impl : (1 : ℝ) ≤ 4 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    linarith
  have hc : 1 ≤ c :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd1Impl
        (one_le_pow₀ (by norm_num))) hM
  have hB : 1 ≤ B := one_le_pow₀ hc
  have hDerivativeEqBy_2 : PowerSeriesCoeffCondition_2 w n (derivativeInProof n g) := by
    intro s hs
    exact hsym s (sMemRangeCoeff.1 hs)
  have hAevalDerivativeEqBy : ∀ k ≤ n, PowerSeriesCoeffCondition_2 w n (aevalDerivative n k g) := by
    intro k hk s hs
    exact hsym s (sMemRangeCoeff.2.1 k hk hs)
  have hCoeffIdentity_23 : ∀ k ≤ n, w (powerSeriesCoeff (g.coeff k)) ≤ 1 :=
      fun k hk => (hsym _ (sMemRangeCoeff.2.2 k hk rfl)).2
  obtain ⟨hMaxBound_2, hDd⟩ := monicEqN hg hdegImpl
  have hxu : PowerSeries.coeff 0 x ≠ 0 :=
    hUInclusion L g x hg (coeffEqZero_25 hg hdegImpl fun s hs => (hsym s hs).1) hx hx0
  obtain ⟨a, ha, hy, hyx, hyb, hc0, hcvImpl⟩ := scaleInProof_5 L w n g x hg hdegImpl (fun s hs => (hsym s hs).1) hx
  have hLogNonneg : powerSeriesCoeff (0 : PowerSeries L) = 0 := by simp [powerSeriesCoeff]
  have logInProof_152 : powerSeriesCoeff (1 : PowerSeries L) = 0 := by simp [powerSeriesCoeff]
  have hALeB : w (powerSeriesCoeff a) ≤ B := by
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [hLogNonneg, map_zero]
      linarith
    · exact ih _ hMaxBound_2 hDd hDerivativeEqBy_2 a (ha.resolve_left ha0) ha0
  have hau : a = 0 ∨ PowerSeries.coeff 0 a ≠ 0 := by
    rcases eq_or_ne a 0 with h | ha0
    · exact Or.inl h
    · exact Or.inr (hUInclusion L _ a hMaxBound_2 (coeffEqZero_25 hMaxBound_2 hDd fun s hs => (hDerivativeEqBy_2 s hs).1)
        (ha.resolve_left ha0) ha0)
  have hTotalDegreeLePow : ∀ k < n + 1 + 1, w (powerSeriesCoeff ((hasseDeriv k g).eval a)) ≤ B := by
    intro k hk
    by_cases hz : (hasseDeriv k g).eval a = 0
    · rw [hz, hLogNonneg, map_zero]
      linarith
    by_cases hknImpl : k ≤ n
    · rcases eq_or_ne a 0 with rfl | ha0
      · rw [hasseDerivEqCoeff]
        exact (hCoeffIdentity_23 k hknImpl).trans hB
      · obtain ⟨hCm, carrierInProof_16⟩ := monicEqN_2 n k g
        exact ih _ hCm carrierInProof_16 (hAevalDerivativeEqBy k hknImpl) _ (hcvImpl ha0 k hknImpl) hz
    · obtain rfl : k = n + 1 := by omega
      rw [hasseDerivEqOne hg hdegImpl, eval_one, logInProof_152, map_zero]
      linarith
  rcases hy with hy0 | hyuImpl
  · obtain rfl : x = a := sub_eq_zero.1 hy0
    calc w (powerSeriesCoeff x) ≤ B := hALeB
      _ ≤ c * B := le_mul_of_one_le_left (by linarith) hc
      _ = c ^ (n + 1) := by rw [pow_succ, mul_comm]
  have hNeInProof : PowerSeries.coeff 0 a ≠ PowerSeries.coeff 0 x := by
    intro h
    apply hyuImpl
    rw [map_sub, h, sub_self]
  have hg0 : (g.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 x) = 0 := by
    rw [← powerSeriesIdentity, hx, map_zero]
  have valuationAlgebraMap_5 : ∀ b, (derivative (g.map PowerSeries.constantCoeff)).eval b = 0 →
      w (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) ≤ w (PowerSeries.coeff 0 x - b) := by
    intro b hb
    rw [← map_sub]
    exact hyb b hb
  obtain ⟨hG1Impl, differentiableAtInProof_33, hgd, hCoeffMemSubring, hEBound_2⟩ := hNCImpl L w _ _ _ hg0 hNeInProof valuationAlgebraMap_5
  have hRenameIdentity : ((g.map PowerSeries.constantCoeff).comp (C (PowerSeries.coeff 0 a) +
      C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X)).natDegree ≤ n + 1 := by
    refine natDegree_comp_le.trans ?_
    have h1 : (C (PowerSeries.coeff 0 a) + C
        (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X).natDegree ≤ 1 := by
      compute_degree
    have h2 := (natDegree_map_le (f := PowerSeries.constantCoeff) (p := g)).trans hdegImpl.le
    nlinarith
  generalize (g.map PowerSeries.constantCoeff).comp (C (PowerSeries.coeff 0 a) +
      C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X) = G at hG1Impl differentiableAtInProof_33 hCoeffMemSubring hEBound_2 hRenameIdentity
  have hz : ∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 (x - a) ^ k =
      G.coeff k := by
    intro k
    rw [hEBound_2 k, powerSeriesIdentity, ← hasseDeriv_map, map_sub]
  obtain ⟨-, hT2Impl⟩ := hIdealIdentity L g a (x - a) (by rw [show a + (x - a) = x by ring]; exact hx) hyuImpl hc0
  rw [hdegImpl] at hT2Impl
  simp only [hz] at hT2Impl
  rw [← derivativeEqRange hRenameIdentity] at hT2Impl
  have hDne : (derivative G).eval 1 ≠ 0 := by
    rw [differentiableAtInProof_33]
    exact mul_ne_zero (sub_ne_zero.2 hNeInProof.symm) hgd
  have hBaseMembership : ∀ k, w (G.coeff k) ≤ 4 ^ (n + 1) * M * w ((derivative G).eval 1) := by
    intro k
    refine (hCB L w G (n + 1) k hRenameIdentity hG1Impl hCoeffMemSubring).1.trans ?_
    gcongr
    exact hFLeM_2 L w (n + 1) d hnd
  have hjy : w (powerSeriesCoeff (x - a)) ≤ (n + 2) * 4 ^ (n + 1) * M * B := by
    have hDerivativeEqPos : 0 < w ((derivative G).eval 1) := w.pos hDne
    have h1 : w ((derivative G).eval 1) * w (powerSeriesCoeff (x - a)) ≤
        ∑ k ∈ Finset.range (n + 1 + 1), 4 ^ (n + 1) * M * w ((derivative G).eval 1) * B := by
      rw [← map_mul, eq_neg_of_add_eq_zero_left hT2Impl, AbsoluteValue.map_neg]
      refine (AbsoluteValue.sum_le w _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [map_mul]
      exact mul_le_mul (hBaseMembership k) (hTotalDegreeLePow k (Finset.mem_range.1 hk)) (w.nonneg _) (by positivity)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    refine le_of_mul_le_mul_left (h1.trans_eq ?_) hDerivativeEqPos
    push_cast
    ring
  have hsum : PowerSeries.coeff 0 x * powerSeriesCoeff x =
      PowerSeries.coeff 0 a * powerSeriesCoeff a + PowerSeries.coeff 0 (x - a) * powerSeriesCoeff (x - a) := by
    rw [powerSeriesIdentity_13 (Or.inr hxu), powerSeriesIdentity_13 hau,
        powerSeriesIdentity_13 (Or.inr hyuImpl),
      ← map_add]
    congr 1
    ring
  have ha0 : w (PowerSeries.coeff 0 a) ≤ 2 * w (PowerSeries.coeff 0 x) := by
    have h : PowerSeries.coeff 0 a = PowerSeries.coeff 0 x + -PowerSeries.coeff 0 (x - a) := by
      rw [map_sub]
      ring
    rw [h]
    refine (w.add_le _ _).trans ?_
    rw [AbsoluteValue.map_neg]
    linarith
  have hwx : 0 < w (PowerSeries.coeff 0 x) := w.pos hxu
  have hfin : w (PowerSeries.coeff 0 x) * w (powerSeriesCoeff x) ≤
      w (PowerSeries.coeff 0 x) * ((2 + (n + 2) * 4 ^ (n + 1) * M) * B) := by
    rw [← map_mul, hsum]
    refine (w.add_le _ _).trans ?_
    rw [map_mul, map_mul]
    have e1 := mul_le_mul ha0 hALeB (w.nonneg _) (by positivity)
    have e2 := mul_le_mul hyx hjy (w.nonneg _) (w.nonneg _)
    calc _ ≤ 2 * w (PowerSeries.coeff 0 x) * B +
          w (PowerSeries.coeff 0 x) * ((n + 2) * 4 ^ (n + 1) * M * B) := add_le_add e1 e2
      _ = _ := by ring
  calc w (powerSeriesCoeff x) ≤ (2 + (n + 2) * 4 ^ (n + 1) * M) * B := le_of_mul_le_mul_left hfin hwx
    _ ≤ c * B := mul_le_mul_of_nonneg_right (logBound_5 hnd hM) (by linarith)
    _ = c ^ (n + 1) := by rw [pow_succ, mul_comm]

end Arithmetic.Variants.Toolkit.SymbolBound

end

end

section

noncomputable section
namespace Arithmetic.Variants.Toolkit.SymbolBound

private lemma algebraMapLeOne_3 {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w)
    (n : ℤ) :
    w (n : L) ≤ 1 :=
  hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)

private lemma oneBound_77 {L : Type} [Field L] {w : AbsoluteValue L ℝ} {q n : ℕ} (hq : q.Prime)
    (hw : IsNonarchimedean w) (hwq : w (q : L) = (q : ℝ)⁻¹) (hn : ¬ q ∣ n) : 1 ≤ w (n : L) := by
  have hcop : Nat.Coprime n q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hn).symm
  have hrootsInProof_8 := Nat.gcd_eq_gcd_ab n q
  rw [hcop.gcd_eq_one] at hrootsInProof_8
  have hL : (1 : L) = (n : L) * (Nat.gcdA n q : L) + (q : L) * (Nat.gcdB n q : L) := by
    have h := congrArg (Int.cast : ℤ → L) hrootsInProof_8
    push_cast at h
    exact h
  have hInvLtOneOfOneLtIdentity : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.one_lt)
  by_contra hle
  have hlt := not_le.mp hle
  have h1 : w ((n : L) * (Nat.gcdA n q : L)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (algebraMapLeOne_3 hw _)) hlt
  have h2 : w ((q : L) * (Nat.gcdB n q : L)) < 1 := by
    rw [map_mul, hwq]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (algebraMapLeOne_3 hw _)) hInvLtOneOfOneLtIdentity
  have := hw ((n : L) * (Nat.gcdA n q : L)) ((q : L) * (Nat.gcdB n q : L))
  rw [← hL, map_one] at this
  exact absurd (lt_of_le_of_lt this (max_lt h1 h2)) (lt_irrefl 1)

private lemma oneBound_23 {L : Type} [Field L] [CharZero L] {w : AbsoluteValue L ℝ} {q : ℕ}
    (hq : q.Prime)
    (hw : IsNonarchimedean w) (hwq : w (q : L) = (q : ℝ)⁻¹) {r : ℚ} (hr : ¬ q ∣ r.den) :
        w (r : L) ≤ 1 := by
  rw [Rat.cast_def, map_div₀]
  have hden := oneBound_77 (L := L) hq hw hwq hr
  rw [div_le_one (by linarith)]
  exact (algebraMapLeOne_3 hw r.num).trans hden

private lemma denDivisibility_4 {q : ℕ} (hq : q.Prime) {a b : ℚ} (ha : ¬ q ∣ a.den)
    (hb : ¬ q ∣ b.den) :
    ¬ q ∣ (a + b).den :=
  fun h => (hq.dvd_mul.mp (h.trans (Rat.add_den_dvd a b))).elim ha hb

private lemma denDivisibility_5 {q : ℕ} (hq : q.Prime) {a b : ℚ} (ha : ¬ q ∣ a.den)
    (hb : ¬ q ∣ b.den) :
    ¬ q ∣ (a * b).den :=
  fun h => (hq.dvd_mul.mp (h.trans (Rat.mul_den_dvd a b))).elim ha hb

private lemma denDivisibility_3 {q : ℕ} (hq : q.Prime) {e f : ℚ} (k : ℕ) (he : ¬ q ∣ e.den)
    (hf : ¬ q ∣ f.den) : ¬ q ∣ (e + k * f).den := by
  refine denDivisibility_4 hq he (denDivisibility_5 hq ?_ hf)
  simpa using hq.one_lt.ne'

private lemma sumEqRange_2 {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w)
    {s : Finset ℕ}
    (hs : s.Nonempty) (t : ℕ → L) {C : ℝ} (ht : ∀ i ∈ s, w (t i) < C) : w (∑ i ∈ s, t i) < C := by
  obtain ⟨b, hb, hle⟩ := hw.finset_image_add_of_nonempty t hs
  exact lt_of_le_of_lt hle (ht b hb)

theorem rangeHGdef : CharZeroAbsoluteValueCondition_2 := by
  intro L _ _ w q N ρ j z padicAlgCl_2 e f hq hw hwq hρ hf hz0Impl hG hPowerSeriesBound hzkImpl heq
  set G := ∑ i ∈ Finset.range (N + 1), (i : L) * z i with hGdef
  have hNeInProof : (Finset.range (N + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (Finset.range (N + 1)) (fun k => w (z k)) hNeInProof
  have hGcdB : z k₀ ≠ 0 := by
    intro h0
    apply hG
    refine Finset.sum_eq_zero fun i hi => ?_
    have hle : w (z i) ≤ 0 := by simpa [h0] using hmax i hi
    have hzi : z i = 0 := by
      by_contra hzi
      exact absurd (w.pos hzi) (not_lt.mpr hle)
    rw [hzi, mul_zero]
  have hNatDegreeEqLtSuccIff : k₀ ≤ N := Finset.mem_range_succ_iff.mp hk₀
  obtain ⟨he₀, hv₀, -⟩ := hzkImpl k₀ hNatDegreeEqLtSuccIff hGcdB
  have hMatrixIdentity_2 : 0 < w G := w.pos hG
  set μ : ℚ := e k₀ + k₀ * f with hμ
  set t : ℕ → L := fun i => z i * (padicAlgCl_2 i - ρ * e i) + ρ *
      (z i * (((e i + i * f : ℚ) : L) - (μ : L))) with ht
  have hsum : ∑ i ∈ Finset.range (N + 1), t i
      = ∑ i ∈ Finset.range (N + 1), z i * padicAlgCl_2 i + ρ * f * G - ρ * μ * ∑ i ∈ Finset.range (N + 1),
          z i := by
    rw [hGdef, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ht]
    push_cast
    ring
  rw [hz0Impl, mul_zero, sub_zero] at hsum
  have hkeyImpl : G * (j - ρ * f) = -∑ i ∈ Finset.range (N + 1), t i := by
    rw [hsum]
    linear_combination heq
  have hlt : w (G * (j - ρ * f)) < w G := by
    rw [hkeyImpl, w.map_neg]
    refine sumEqRange_2 hw ⟨0, by simp⟩ t fun i hi => ?_
    have hiN : i ≤ N := Finset.mem_range_succ_iff.mp hi
    by_cases hzi : z i = 0
    · simpa [ht, hzi] using hMatrixIdentity_2
    obtain ⟨heiImpl, hviImpl, hAlgOfSizeIdentity_3⟩ := hzkImpl i hiN hzi
    have hzpos : 0 < w (z i) := w.pos hzi
    have h1 : w (z i * (padicAlgCl_2 i - ρ * e i)) < w G := by
      rw [map_mul]
      exact lt_of_lt_of_le (mul_lt_of_lt_one_right hzpos hAlgOfSizeIdentity_3) (hPowerSeriesBound i hiN)
    have h2 : w (ρ * (z i * (((e i + i * f : ℚ) : L) - (μ : L)))) < w G := by
      by_cases hvImpl : e i + i * f = μ
      · simpa [hvImpl] using hMatrixIdentity_2
      have hOneLtIdentity_3 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
      have hExpEqBy_6 : w (z i) < w (z k₀) := by
        refine lt_of_le_of_ne (hmax i hi) fun hweqImpl => hvImpl ?_
        rw [hviImpl, hv₀] at hweqImpl
        have hr := le_antisymm ((Real.rpow_le_rpow_left_iff hOneLtIdentity_3).mp hweqImpl.le)
          ((Real.rpow_le_rpow_left_iff hOneLtIdentity_3).mp hweqImpl.ge)
        exact_mod_cast neg_injective hr
      have hdiff : w (((e i + i * f : ℚ) : L) - (μ : L)) ≤ 1 := by
        rw [← Rat.cast_sub]
        refine oneBound_23 hq hw hwq ?_
        rw [sub_eq_add_neg]
        refine denDivisibility_4 hq (denDivisibility_3 hq i heiImpl hf) ?_
        rw [Rat.neg_den]
        exact denDivisibility_3 hq k₀ he₀ hf
      rw [map_mul, map_mul]
      calc w ρ * (w (z i) * w (((e i + i * f : ℚ) : L) - (μ : L))) ≤ 1 * (w (z i) * 1) := by
            gcongr
        _ < w (z k₀) := by rw [one_mul, mul_one]; exact hExpEqBy_6
        _ ≤ w G := hPowerSeriesBound k₀ hNatDegreeEqLtSuccIff
    exact lt_of_le_of_lt (hw _ _) (max_lt h1 h2)
  rw [map_mul] at hlt
  exact (mul_lt_iff_lt_one_right hMatrixIdentity_2).mp hlt

end Arithmetic.Variants.Toolkit.SymbolBound

end

end
