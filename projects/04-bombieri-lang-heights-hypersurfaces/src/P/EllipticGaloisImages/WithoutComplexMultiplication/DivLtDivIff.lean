module
public import P.EllipticGaloisImages.WithoutComplexMultiplication.LogarithmicRadicalLeLog
public import P.EllipticGaloisImages.WithoutComplexMultiplication.SubLeLog

@[expose] public section

namespace NumberFieldWeierstrassCurveCondition

open NumberField IsDedekindDomain Real Module AbcStatement

variable {F : Type} [Field F] [NumberField F]

theorem logDiscr_21 {d : ℕ} {ε A : ℝ} (h : RelativeInequalityAt d ε A) (hd : finrank ℚ F = d) :
    NumberFieldFinrankCondition_22 F (1 + ε) (A * (1 + log |(discr F : ℝ)|)) :=
  fun x hx0 hx1 => h F hd x hx0 hx1

theorem logBound_323 {κ c : ℝ} (habc : NumberFieldFinrankCondition_22 F κ c) (hκ : 0 ≤ κ) {j : F} (hj0 : j ≠ 0)
    (hj1 : j ≠ 1728) {n M : ℕ} (h6Impl : 6 ∣ n) (hn : n ≠ 0) (hM : 0 < M) {η : ℝ}
    (hE : logIdeal_6 (heightOneSpectrum_14 n j) + logIdeal_6 (heightOneSpectrum_12 n M j) ≤ η * (ht j + 1))
    (hθ : κ * (5 / 6 + 1 / M + η) < 1) :
    ht j ≤ (κ * (log n + η + 2 * log 1728) + c + log 1728) / (1 - κ * (5 / 6 + 1 / M + η)) := by
  set x : F := j / 1728 with hxdef
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx0 : x ≠ 0 := div_ne_zero hj0 h1728
  have hx1 : x ≠ 1 := by
    intro h
    apply hj1
    rw [hxdef, div_eq_one_iff_eq h1728] at h
    exact h
  have h1 := habc x hx0 hx1
  have h2 := logarithmicRadicalLeLog hj0 hj1 h6Impl hn hM
  have h3 : ht j ≤ ht x + log 1728 := by
    have := logBound_54 j (n := 1728) (by norm_num)
    simpa using this
  have hIcoMembership : 0 < 1 - κ * (5 / 6 + 1 / M + η) := by linarith
  rw [le_div_iff₀ hIcoMembership]
  nlinarith [mul_le_mul_of_nonneg_left h2 hκ, mul_le_mul_of_nonneg_left hE hκ]

noncomputable def divLtDivIff (κ : ℝ) : ℕ := ⌈36 * κ / (6 - 5 * κ)⌉₊ + 1

theorem addPos_17 {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ < 6 / 5) :
    0 < divLtDivIff κ ∧
      κ * (5 / 6 + 1 / divLtDivIff κ + 2 / divLtDivIff κ) ≤ 1 - (6 - 5 * κ) / 12 := by
  have hpos : 0 < 6 - 5 * κ := by linarith
  have hM : 36 * κ / (6 - 5 * κ) < (divLtDivIff κ : ℝ) := by
    unfold divLtDivIff
    push_cast
    linarith [Nat.le_ceil (36 * κ / (6 - 5 * κ))]
  have hMPos : (0 : ℝ) < divLtDivIff κ :=
    lt_of_le_of_lt (div_nonneg (by linarith) hpos.le) hM
  refine ⟨by exact_mod_cast hMPos, ?_⟩
  have hlt : 36 * κ < divLtDivIff κ * (6 - 5 * κ) := by rwa [div_lt_iff₀ hpos] at hM
  have key : 3 * κ / divLtDivIff κ < (6 - 5 * κ) / 12 := by
    rw [div_lt_div_iff₀ hMPos (by norm_num)]
    nlinarith
  have e : κ * (5 / 6 + 1 / (divLtDivIff κ : ℝ) + 2 / divLtDivIff κ) =
      5 * κ / 6 + 3 * κ / divLtDivIff κ := by ring
  rw [e]
  linarith

end NumberFieldWeierstrassCurveCondition
