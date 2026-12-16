module
public import P.DiophantineApplications.CrossRatioHeights.ArithmeticCondition5

@[expose] public section

noncomputable section

namespace Arithmetic.MvPolynomialIsHomogeneousCondition_7

open AbcStatement Arithmetic.PreperiodicPoints IsDedekindDomain NumberField Real Module Height

namespace ArithmeticCondition_138

def arithmeticCondition_155 {K : Type} [CommRing K] (t : Fin 4 → K) : K :=
  (t 0 - t 1) * (t 2 - t 3) * ((t 0 - t 2) * (t 3 - t 1)) * ((t 0 - t 3) * (t 1 - t 2))

theorem arithmeticConditionEqPow (hQ : ArithmeticConditionCondition_6) {K : Type} [CommRing K] {a b x y : K} {t : Fin 4 → K}
    (hc : y ^ 2 = x ^ 3 + a * x + b) (ht : ArithmeticCondition_36 a x y t) :
    arithmeticCondition_155 t ^ 2 = -4096 * (4 * a ^ 3 + 27 * b ^ 2) := by
  obtain ⟨hw, -, -, hsq⟩ := hQ K a b x y t hc ht _ _ rfl rfl
  rw [← hsq, hw, arithmeticCondition_155]
  ring

theorem optionEquivLeftEqZero_2 {K : Type} [CommRing K] {a x y : K} {t : Fin 4 → K} (ht : ArithmeticCondition_36 a x y t)
    (i : Fin 4) : t i ^ 4 = 6 * x * t i ^ 2 + 8 * y * t i + (4 * a + 3 * x ^ 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := ht
  match i with
  | 0 => linear_combination t 0 ^ 3 * h1 - t 0 ^ 2 * h2 + t 0 * h3 - h4
  | 1 => linear_combination t 1 ^ 3 * h1 - t 1 ^ 2 * h2 + t 1 * h3 - h4
  | 2 => linear_combination t 2 ^ 3 * h1 - t 2 ^ 2 * h2 + t 2 * h3 - h4
  | 3 => linear_combination t 3 ^ 3 * h1 - t 3 ^ 2 * h2 + t 3 * h3 - h4

theorem isIntegralInProof_27 {F : Type} [Field F] {a x y : ℤ} {t : Fin 4 → F} (ht : ArithmeticCondition_36 (a : F) x y t) (i : Fin 4) :
    IsIntegral ℤ (t i) := by
  refine ⟨(Polynomial.X : Polynomial ℤ) ^ 4 - (Polynomial.C (6 * x : ℤ) * Polynomial.X ^ 2 +
    Polynomial.C (8 * y : ℤ) * Polynomial.X + Polynomial.C (4 * a + 3 * x ^ 2 : ℤ)),
    Polynomial.monic_X_pow_sub ?_, ?_⟩
  · exact lt_of_le_of_lt (by compute_degree) (by decide)
  · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_X, algebraMap_int_eq, Int.coe_castRingHom]
    push_cast
    linear_combination optionEquivLeftEqZero_2 ht i

variable {F : Type} [Field F] [NumberField F]

theorem valuationLeOne_4 (v : HeightOneSpectrum (𝓞 F)) {z : F} (hz : IsIntegral ℤ z) :
    v.valuation F z ≤ 1 :=
  v.valuation_le_one (K := F) (⟨z, hz⟩ : 𝓞 F)

theorem heightLeFinrank_2 (m : ℕ) : logHeight₁ (m : F) ≤ finrank ℚ F * log m := by
  have h := logHeight₁_sum_le (K := F) (Finset.range m) (fun _ => (1 : F))
  simpa [totalWeight_eq_finrank] using h

theorem logHeightLeFinrank_6 (n : ℤ) {R : ℝ} (hR : 1 ≤ R) (hn : |(n : ℝ)| ≤ R) :
    logHeight₁ (n : F) ≤ finrank ℚ F * log R := by
  have hnatImpl : logHeight₁ (n : F) ≤ finrank ℚ F * log n.natAbs := by
    rcases Int.natAbs_eq n with h | h
    · rw [h]
      simpa using heightLeFinrank_2 (F := F) n.natAbs
    · rw [h]
      simpa using heightLeFinrank_2 (F := F) n.natAbs
  have differentiableOnEqExp : log n.natAbs ≤ log R := by
    rcases Nat.eq_zero_or_pos n.natAbs with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg hR
    · refine Real.log_le_log (by exact_mod_cast h0) ?_
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact hn
  exact hnatImpl.trans (mul_le_mul_of_nonneg_left differentiableOnEqExp (Nat.cast_nonneg _))

theorem logHeightLeFinrank_23 {t c₂ c₁ c₀ : F} (h : t ^ 4 = c₂ * t ^ 2 + c₁ * t + c₀) :
    logHeight₁ t ≤ 2 * finrank ℚ F * log 2 + logHeight₁ c₂ + logHeight₁ c₁ + logHeight₁ c₀ := by
  have h4 : logHeight₁ (t ^ 4) = 4 * logHeight₁ t := by
    rw [logHeight₁_pow]
    norm_num
  have h2 : logHeight₁ (t ^ 2) = 2 * logHeight₁ t := by
    rw [logHeight₁_pow]
    norm_num
  have e1 := logHeight₁_add_le (c₂ * t ^ 2 + c₁ * t) c₀
  have e2 := logHeight₁_add_le (c₂ * t ^ 2) (c₁ * t)
  have e3Impl := logHeight₁_mul_le c₂ (t ^ 2)
  have e4 := logHeight₁_mul_le c₁ t
  rw [totalWeight_eq_finrank] at e1 e2
  rw [h] at h4
  linarith

theorem arithmeticCondition_152 {a b x y : ℤ} (hc : y ^ 2 = x ^ 3 + a * x + b) {M : ℝ} (h2 : 2 ≤ M)
    (hx : |(x : ℝ)| ≤ M) (ha : |(a : ℝ)| ≤ M) (hb : |(b : ℝ)| ≤ M) :
    |((6 * x : ℤ) : ℝ)| ≤ M ^ 8 ∧ |((8 * y : ℤ) : ℝ)| ≤ M ^ 8 ∧
      |((4 * a + 3 * x ^ 2 : ℤ) : ℝ)| ≤ M ^ 8 := by
  have hM0Impl : 0 ≤ M := by linarith
  have hsq : 1 ≤ M ^ 2 := by nlinarith
  have hM1 : M ≤ M ^ 3 := by nlinarith
  have hM2 : M ^ 2 ≤ M ^ 3 := by nlinarith
  have h32 : 32 * M ^ 3 ≤ M ^ 8 := by
    have : (2 : ℝ) ^ 5 ≤ M ^ 5 := pow_le_pow_left₀ (by norm_num) h2 5
    nlinarith [pow_nonneg hM0Impl 3]
  have hyZ : |y| ≤ y ^ 2 := by
    rcases eq_or_ne y 0 with h | h
    · simp [h]
    · have h1 : 1 ≤ |y| := Int.one_le_abs h
      nlinarith [sq_abs y]
  have hy : |(y : ℝ)| ≤ (y : ℝ) ^ 2 := by exact_mod_cast hyZ
  have hcR : (y : ℝ) ^ 2 = (x : ℝ) ^ 3 + a * x + b := by exact_mod_cast hc
  have hx3 : |(x : ℝ) ^ 3| ≤ M ^ 3 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 3
  have hax : |(a : ℝ) * x| ≤ M ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul ha hx (abs_nonneg _) hM0Impl
  have hx2 : (x : ℝ) ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hsum : |(x : ℝ) ^ 3 + a * x + b| ≤ M ^ 3 + M ^ 2 + M :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hx3 hax)) hb)
  have toExtInProof_19 : |(y : ℝ)| ≤ 3 * M ^ 3 := by
    rw [hcR] at hy
    linarith [le_abs_self ((x : ℝ) ^ 3 + a * x + b)]
  refine ⟨?_, ?_, ?_⟩
  · push_cast
    rw [abs_mul]
    norm_num
    linarith
  · push_cast
    rw [abs_mul]
    norm_num
    linarith
  · push_cast
    have := abs_add_le (4 * (a : ℝ)) (3 * (x : ℝ) ^ 2)
    rw [abs_mul, abs_mul] at this
    norm_num at this
    linarith

theorem logHeightLeFinrank_54 {a b x y : ℤ} (hc : y ^ 2 = x ^ 3 + a * x + b) {t : Fin 4 → F}
    (ht : ArithmeticCondition_36 (a : F) x y t) (i : Fin 4) :
    logHeight₁ (t i) ≤
      26 * finrank ℚ F * log (max (max |(x : ℝ)| 2) (max |(a : ℝ)| |(b : ℝ)|)) := by
  set M := max (max |(x : ℝ)| 2) (max |(a : ℝ)| |(b : ℝ)|)
  have h2 : 2 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hx : |(x : ℝ)| ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have ha : |(a : ℝ)| ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hb : |(b : ℝ)| ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨c₂, c₁, c₀⟩ := arithmeticCondition_152 hc h2 hx ha hb
  have hM : 1 ≤ M ^ 8 := one_le_pow₀ (by linarith)
  have oneLeExpExp : t i ^ 4 = ((6 * x : ℤ) : F) * t i ^ 2 + ((8 * y : ℤ) : F) * t i +
      ((4 * a + 3 * x ^ 2 : ℤ) : F) := by
    push_cast
    linear_combination optionEquivLeftEqZero_2 ht i
  have e := logHeightLeFinrank_23 oneLeExpExp
  have e₂ := logHeightLeFinrank_6 (F := F) _ hM c₂
  have e₁ := logHeightLeFinrank_6 (F := F) _ hM c₁
  have e₀ := logHeightLeFinrank_6 (F := F) _ hM c₀
  rw [Real.log_pow] at e₂ e₁ e₀
  have differentiableOnEqExp : log 2 ≤ log M := Real.log_le_log (by norm_num) h2
  have hd := mul_le_mul_of_nonneg_left differentiableOnEqExp (Nat.cast_nonneg (α := ℝ) (finrank ℚ F))
  push_cast at e e₂ e₁ e₀
  linarith

theorem logHeightLeB_2 {t : Fin 4 → F} {B : ℝ} (hB : 0 ≤ B)
    (ht : ∀ i, logHeight₁ (t i) ≤ B) (i : Fin 5) (k : Fin 2) :
    logHeight₁ (arithmeticInProof_84 t i k) ≤ B := by
  fin_cases i <;> fin_cases k <;> simp [arithmeticInProof_84, hB, ht]

theorem logHeightLeFinrank_50 {p q : Fin 2 → F} {B : ℝ} (hp : ∀ k, logHeight₁ (p k) ≤ B)
    (hq : ∀ k, logHeight₁ (q k) ≤ B) : logHeight₁ (mLeLog p q) ≤ finrank ℚ F * log 2 + 4 * B := by
  have e := logHeight₁_sub_le (p 0 * q 1) (p 1 * q 0)
  rw [totalWeight_eq_finrank] at e
  unfold mLeLog
  linarith [logHeight₁_mul_le (p 0) (q 1), logHeight₁_mul_le (p 1) (q 0), hp 0, hp 1, hq 0, hq 1]

theorem logHeightLeMul_4 {k : ℕ} (z : Fin k → Fin 2 → F) {E : ℝ}
    (hE : ∀ i j, logHeight₁ (mLeLog (z i) (z j)) ≤ E) (q : Fin 4 ↪ Fin k) :
    logHeight₁ (formInProof_7 z q) ≤ 4 * E := by
  unfold formInProof_7 formInProof_3
  rw [div_eq_mul_inv]
  have e := logHeight₁_mul_le (mLeLog (z (q 0)) (z (q 3)) * mLeLog (z (q 1)) (z (q 2)))
    (mLeLog (z (q 0)) (z (q 1)) * mLeLog (z (q 3)) (z (q 2)))⁻¹
  rw [logHeight₁_inv] at e
  linarith [logHeight₁_mul_le (mLeLog (z (q 0)) (z (q 3))) (mLeLog (z (q 1)) (z (q 2))),
    logHeight₁_mul_le (mLeLog (z (q 0)) (z (q 1))) (mLeLog (z (q 3)) (z (q 2))),
    hE (q 0) (q 3), hE (q 1) (q 2), hE (q 0) (q 1), hE (q 3) (q 2)]

theorem logHeightLeCard_8 {a b x y : ℤ} (hc : y ^ 2 = x ^ 3 + a * x + b) {t : Fin 4 → F}
    (ht : ArithmeticCondition_36 (a : F) x y t) :
    logHeightInProof_3 (arithmeticInProof_84 t) ≤ (Fintype.card (Fin 4 ↪ Fin 5) * 420 : ℝ) * finrank ℚ F *
      log (max (max |(x : ℝ)| 2) (max |(a : ℝ)| |(b : ℝ)|)) := by
  set L := log (max (max |(x : ℝ)| 2) (max |(a : ℝ)| |(b : ℝ)|))
  have hL : log 2 ≤ L :=
    Real.log_le_log (by norm_num) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hB : 0 ≤ 26 * finrank ℚ F * L :=
    mul_nonneg (mul_nonneg (by norm_num) hd) (le_trans (Real.log_nonneg (by norm_num)) hL)
  have hcoord := logHeightLeB_2 hB (logHeightLeFinrank_54 hc ht)
  have algebraMapInProof_150 := mul_le_mul_of_nonneg_left hL hd
  unfold logHeightInProof_3
  calc ∑ q : Fin 4 ↪ Fin 5, logHeight₁ (formInProof_7 (arithmeticInProof_84 t) q)
      ≤ ∑ _q : Fin 4 ↪ Fin 5, 4 * (finrank ℚ F * log 2 + 4 * (26 * finrank ℚ F * L)) :=
        Finset.sum_le_sum fun q _ => logHeightLeMul_4 _
          (fun i j => logHeightLeFinrank_50 (hcoord i) (hcoord j)) q
    _ = Fintype.card (Fin 4 ↪ Fin 5) * (4 * (finrank ℚ F * log 2 + 4 * (26 * finrank ℚ F * L))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ Fintype.card (Fin 4 ↪ Fin 5) * (420 * finrank ℚ F * L) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ = _ := by ring

theorem bEqOne {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : a * b = 1) : a = 1 ∧ b = 1 :=
  ⟨le_antisymm ha (h.symm.le.trans (mul_le_of_le_one_right' hb)),
    le_antisymm hb (h.symm.le.trans (mul_le_of_le_one_left' ha))⟩

theorem valuationIdentity_143 (v : HeightOneSpectrum (𝓞 F)) (n : ℤ) :
    v.valuation F ((n.natAbs : ℕ) : F) = v.valuation F (n : F) := by
  rw [Nat.cast_natAbs]
  rcases abs_choice n with h | h <;> rw [h]
  rw [Int.cast_neg, Valuation.map_neg]

theorem valuationEqOne_158 (hQ : ArithmeticConditionCondition_6) {a b x y : ℤ}
    (hc : y ^ 2 = x ^ 3 + a * x + b) {t : Fin 4 → F} (ht : ArithmeticCondition_36 (a : F) x y t)
    (v : HeightOneSpectrum (𝓞 F))
    (hvImpl : ¬ v.valuation F (((2 * (4 * a ^ 3 + 27 * b ^ 2)).natAbs : ℕ) : F) < 1)
    (q : Fin 4 ↪ Fin 5) : v.valuation F (formInProof_7 (arithmeticInProof_84 t) q) = 1 := by
  have hint : ∀ i, v.valuation F (t i) ≤ 1 := fun i =>
    valuationLeOne_4 v (isIntegralInProof_27 ht i)
  have hd : ∀ i j, v.valuation F (t i - t j) ≤ 1 := fun i j =>
    (Valuation.map_sub _ _ _).trans (max_le (hint i) (hint j))
  have hZImpl : ∀ n : ℤ, v.valuation F (n : F) ≤ 1 := fun n =>
    valuationLeOne_4 v (by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := n))
  rw [valuationIdentity_143, not_lt] at hvImpl
  push_cast at hvImpl
  rw [map_mul] at hvImpl
  have hDle : v.valuation F (4 * (a : F) ^ 3 + 27 * (b : F) ^ 2) ≤ 1 := by
    have := hZImpl (4 * a ^ 3 + 27 * b ^ 2)
    push_cast at this
    exact this
  have hEquivEqBy : v.valuation F (2 : F) ≤ 1 := by simpa using hZImpl 2
  obtain ⟨h2, hD1⟩ := bEqOne hEquivEqBy hDle (le_antisymm (mul_le_one' hEquivEqBy hDle) hvImpl)
  have hcF : (y : F) ^ 2 = (x : F) ^ 3 + (a : F) * x + b := by exact_mod_cast congrArg (fun n : ℤ => (n : F)) hc
  have hsq := arithmeticConditionEqPow hQ hcF ht
  have hsplit : v.valuation F (arithmeticCondition_155 t) = v.valuation F (t 0 - t 1) * v.valuation F (t 2 - t 3) *
      (v.valuation F (t 0 - t 2) * v.valuation F (t 3 - t 1)) *
      (v.valuation F (t 0 - t 3) * v.valuation F (t 1 - t 2)) := by
    simp only [arithmeticCondition_155, map_mul]
  have hA := mul_le_one' (hd 0 1) (hd 2 3)
  have hB := mul_le_one' (hd 0 2) (hd 3 1)
  have hC := mul_le_one' (hd 0 3) (hd 1 2)
  have hle : v.valuation F (arithmeticCondition_155 t) ≤ 1 := by
    rw [hsplit]
    exact mul_le_one' (mul_le_one' hA hB) hC
  have hP : v.valuation F (arithmeticCondition_155 t) * v.valuation F (arithmeticCondition_155 t) = 1 := by
    rw [← map_mul, ← sq, hsq, map_mul, Valuation.map_neg, hD1,
      show (4096 : F) = 2 ^ 12 by norm_num, map_pow, h2]
    simp
  obtain ⟨hP1, -⟩ := bEqOne hle hle hP
  rw [hsplit] at hP1
  obtain ⟨hAB, h₃⟩ := bEqOne (mul_le_one' hA hB) hC hP1
  obtain ⟨h₁, h₂⟩ := bEqOne hA hB hAB
  obtain ⟨h01Impl, h23⟩ := bEqOne (hd 0 1) (hd 2 3) h₁
  obtain ⟨hAddSubgroupBound, h31⟩ := bEqOne (hd 0 2) (hd 3 1) h₂
  obtain ⟨hAddNeZero_2, h12⟩ := bEqOne (hd 0 3) (hd 1 2) h₃
  have hb : ∀ i j : Fin 5, i ≠ j →
      v.valuation F (mLeLog (arithmeticInProof_84 t i) (arithmeticInProof_84 t j)) = 1 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [mLeLog, arithmeticInProof_84] at hij ⊢ <;>
      first | assumption | rwa [Valuation.map_sub_swap]
  unfold formInProof_7 formInProof_3
  rw [map_div₀, map_mul, map_mul, hb _ _ (q.injective.ne (by decide)),
    hb _ _ (q.injective.ne (by decide)), hb _ _ (q.injective.ne (by decide)),
    hb _ _ (q.injective.ne (by decide))]
  simp

theorem heightOneSpectrumBound_10 (hQ : ArithmeticConditionCondition_6) {a b x y : ℤ} (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hc : y ^ 2 = x ^ 3 + a * x + b) {t : Fin 4 → F} (ht : ArithmeticCondition_36 (a : F) x y t) :
    heightOneSpectrumValuation_5 (arithmeticInProof_84 t) ≤ ∑ᶠ (v : HeightOneSpectrum (𝓞 F))
      (_ : v.valuation F (((2 * (4 * a ^ 3 + 27 * b ^ 2)).natAbs : ℕ) : F) < 1),
        log (Ideal.absNorm v.asIdeal) := by
  classical
  set n := (2 * (4 * a ^ 3 + 27 * b ^ 2)).natAbs
  have hn : ((n : ℕ) : F) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (mul_ne_zero two_ne_zero hD))
  have hfin : {v : HeightOneSpectrum (𝓞 F) | v.valuation F (n : F) < 1}.Finite := by
    refine (HeightOneSpectrum.Support.finite (𝓞 F) ((n : F))⁻¹).subset fun v hvImpl => ?_
    change 1 < v.valuation F (n : F)⁻¹
    rw [map_inv₀, one_lt_inv₀ ((Valuation.pos_iff _).2 hn)]
    exact hvImpl
  have hunit : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.valuation F (n : F) < 1 →
      ¬ ∃ q, v.valuation F (formInProof_7 (arithmeticInProof_84 t) q) ≠ 1 := fun v hvImpl ⟨q, hq⟩ =>
    hq (valuationEqOne_158 hQ hc ht v hvImpl q)
  unfold heightOneSpectrumValuation_5
  simp only [finsum_eq_if]
  refine finsum_le_finsum ?_ ?_ fun v => ?_
  · refine hfin.subset fun v hvImpl => ?_
    by_contra h
    exact hvImpl (ite_eq_right (hunit v h))
  · refine hfin.subset fun v hvImpl => ?_
    by_contra h
    exact hvImpl (ite_eq_right h)
  · dsimp only
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact absurd h₁ (hunit v h₂)
    · exact Real.log_natCast_nonneg _
    · exact le_rfl

theorem injectiveInProof_173 (hQ : ArithmeticConditionCondition_6) {a b x y : ℤ} (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hc : y ^ 2 = x ^ 3 + a * x + b) {t : Fin 4 → F} (ht : ArithmeticCondition_36 (a : F) x y t) :
    Function.Injective t := by
  have hcF : (y : F) ^ 2 = (x : F) ^ 3 + (a : F) * x + b := by
    exact_mod_cast congrArg (fun n : ℤ => (n : F)) hc
  have hDF : 4 * (a : F) ^ 3 + 27 * (b : F) ^ 2 ≠ 0 := by exact_mod_cast hD
  have hP : arithmeticCondition_155 t ≠ 0 := by
    intro h
    have := arithmeticConditionEqPow hQ hcF ht
    rw [h] at this
    exact hDF (by linear_combination this / 4096)
  simp only [arithmeticCondition_155, ne_eq, mul_eq_zero, not_or, sub_eq_zero] at hP
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> simp_all

end ArithmeticCondition_138

open ArithmeticCondition_138 in
theorem cardInjective_2 : ArithmeticCondition_138 := by
  intro hQ
  refine ⟨(Fintype.card (Fin 4 ↪ Fin 5) * 420 : ℝ), fun F _ _ a b x y t hD hc ht => ?_⟩
  exact ⟨injectiveInProof_173 hQ hD hc ht, heightOneSpectrumBound_10 hQ hD hc ht, logHeightLeCard_8 hc ht⟩

end Arithmetic.MvPolynomialIsHomogeneousCondition_7
