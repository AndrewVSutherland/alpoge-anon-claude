module
public import P.SzpiroConjecture.ExplicitConstants.LogCondition

@[expose] public section

namespace Corollaries

open WeierstrassCurve

private lemma uBound_2 {c₄ c₆ : ℤ}
    (h : ∀ v : ℕ, 0 < v → (v : ℤ) ^ 4 ∣ c₄ → (v : ℤ) ^ 6 ∣ c₆ → v ≤ 6) {u : ℕ} (hu : 0 < u)
    (h₄ : (u : ℤ) ^ 4 ∣ 27 * c₄) (h₆ : (u : ℤ) ^ 6 ∣ 54 * c₆) : u ≤ 36 := by
  have hIsCoprimeEqBy_5 : ∀ v : ℕ, ¬ 3 ∣ v → ∀ n : ℕ, IsCoprime ((v : ℤ) ^ n) 27 := by
    intro v hvImpl n
    have : IsCoprime (v : ℤ) 3 := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      exact_mod_cast (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hvImpl))
    simpa using (this.pow_right (n := 3)).pow_left (m := n)
  have hIsCoprimeEqBy_6 : ∀ v : ℕ, ¬ 2 ∣ v → ∀ n : ℕ, IsCoprime ((v : ℤ) ^ n) 2 := by
    intro v hvImpl n
    have : IsCoprime (v : ℤ) 2 := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      exact_mod_cast (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hvImpl))
    exact this.pow_left
  by_cases h2 : 2 ∣ u <;> by_cases h3 : 3 ∣ u
  · obtain ⟨v, rfl⟩ : 6 ∣ u := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h2 h3
    have hvImpl : 0 < v := by omega
    have a₄ : (v : ℤ) ^ 4 ∣ c₄ := by
      have : (27 : ℤ) * (48 * v ^ 4) ∣ 27 * c₄ := by
        push_cast at h₄; convert h₄ using 1; ring
      exact (Dvd.intro_left _ rfl).trans ((mul_dvd_mul_iff_left (by norm_num)).1 this)
    have a₆ : (v : ℤ) ^ 6 ∣ c₆ := by
      have : (54 : ℤ) * (864 * v ^ 6) ∣ 54 * c₆ := by
        push_cast at h₆; convert h₆ using 1; ring
      exact (Dvd.intro_left _ rfl).trans ((mul_dvd_mul_iff_left (by norm_num)).1 this)
    have := h v hvImpl a₄ a₆
    omega
  · obtain ⟨v, rfl⟩ := h2
    have hvImpl : 0 < v := by omega
    have h3Impl : ¬ 3 ∣ v := fun h ↦ h3 (h.mul_left 2)
    have a₄ : (v : ℤ) ^ 4 ∣ c₄ := by
      have : (v : ℤ) ^ 4 ∣ c₄ * 27 := by
        rw [mul_comm]; exact (Dvd.intro_left _ rfl).trans (by push_cast at h₄; rwa [mul_pow] at h₄)
      exact (hIsCoprimeEqBy_5 v h3Impl 4).dvd_of_dvd_mul_right this
    have a₆ : (v : ℤ) ^ 6 ∣ c₆ := by
      have : (2 : ℤ) * (32 * v ^ 6) ∣ 2 * (27 * c₆) := by
        push_cast at h₆; convert h₆ using 1 <;> ring
      have := (Dvd.intro_left _ rfl).trans ((mul_dvd_mul_iff_left (by norm_num)).1 this)
      exact (hIsCoprimeEqBy_5 v h3Impl 6).dvd_of_dvd_mul_left this
    have := h v hvImpl a₄ a₆
    omega
  · obtain ⟨v, rfl⟩ := h3
    have hvImpl : 0 < v := by omega
    have h2' : ¬ 2 ∣ v := fun h ↦ h2 (h.mul_left 3)
    have a₄ : (v : ℤ) ^ 4 ∣ c₄ := by
      have : (27 : ℤ) * (3 * v ^ 4) ∣ 27 * c₄ := by
        push_cast at h₄; convert h₄ using 1; ring
      exact (Dvd.intro_left _ rfl).trans ((mul_dvd_mul_iff_left (by norm_num)).1 this)
    have a₆ : (v : ℤ) ^ 6 ∣ c₆ := by
      have : (27 : ℤ) * (27 * v ^ 6) ∣ 27 * (2 * c₆) := by
        push_cast at h₆; convert h₆ using 1 <;> ring
      have := (Dvd.intro_left _ rfl).trans ((mul_dvd_mul_iff_left (by norm_num)).1 this)
      exact (hIsCoprimeEqBy_6 v h2' 6).dvd_of_dvd_mul_left this
    have := h v hvImpl a₄ a₆
    omega
  · have a₄ : (u : ℤ) ^ 4 ∣ c₄ := (hIsCoprimeEqBy_5 u h3 4).dvd_of_dvd_mul_left h₄
    have a₆ : (u : ℤ) ^ 6 ∣ c₆ := by
      have : (u : ℤ) ^ 6 ∣ 2 * (27 * c₆) := by rw [← mul_assoc]; exact h₆
      exact (hIsCoprimeEqBy_5 u h3 6).dvd_of_dvd_mul_left ((hIsCoprimeEqBy_6 u h2 6).dvd_of_dvd_mul_left this)
    have := h u hu a₄ a₆
    omega

private lemma powEqPrimeCondition {c₄ c₆ : ℤ}
    (h : ∀ v : ℕ, 0 < v → (v : ℤ) ^ 4 ∣ c₄ → (v : ℤ) ^ 6 ∣ c₆ → v ≤ 6) :
    ∃ u : ℕ, 0 < u ∧ u ≤ 36 ∧ ∃ A B : ℤ, -27 * c₄ = (u : ℤ) ^ 4 * A ∧
      -54 * c₆ = (u : ℤ) ^ 6 * B ∧ IsScalingMinimal A B := by
  classical
  let P : ℕ → Prop := fun u ↦ (u : ℤ) ^ 4 ∣ -27 * c₄ ∧ (u : ℤ) ^ 6 ∣ -54 * c₆
  have hb : ∀ u, 0 < u → P u → u ≤ 36 := fun u hu hP ↦
    uBound_2 h hu (by simpa [neg_mul] using hP.1) (by simpa [neg_mul] using hP.2)
  have hP1 : P 1 := by simp [P]
  have extInProof : 1 ≤ Nat.findGreatest P 36 := Nat.le_findGreatest (by norm_num) hP1
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := Nat.findGreatest_spec (by norm_num : 1 ≤ 36) hP1
  refine ⟨_, extInProof, Nat.findGreatest_le 36, A, B, hA, hB, ?_⟩
  rintro p hp ⟨⟨a, ha⟩, ⟨b, hb'⟩⟩
  set U := Nat.findGreatest P 36
  have hPp : P (p * U) :=
    ⟨⟨a, by rw [hA, ha]; push_cast; ring⟩, ⟨b, by rw [hB, hb']; push_cast; ring⟩⟩
  have hlt : U < p * U := by nlinarith [hp.two_le]
  exact Nat.findGreatest_is_greatest hlt (hb _ (by nlinarith [hp.two_le]) hPp) hPp

private lemma weierstrassCurveIdentity_2 (W : WeierstrassCurve ℚ) {u : ℚ} (hu : u ≠ 0)
    {A B : ℤ} (hA : -27 * W.c₄ = u ^ 4 * A) (hB : -54 * W.c₆ = u ^ 6 * B) :
    ∃ C : VariableChange ℚ, C • W = shortWeierstrass A B := by
  have h6Impl : u / 6 ≠ 0 := div_ne_zero hu (by norm_num)
  refine ⟨⟨Units.mk0 (u / 6) h6Impl, -W.b₂ / 12, -W.a₁ / 2, -(W.a₃ + -W.b₂ / 12 * W.a₁) / 2⟩, ?_⟩
  have hc₄ : W.c₄ = -(u ^ 4 * A) / 27 := by linear_combination (-1 / 27 : ℚ) * hA
  have hValueNeZero_19 : W.c₆ = -(u ^ 6 * B) / 54 := by linear_combination (-1 / 54 : ℚ) * hB
  have e₄ : W.a₄ - -W.a₁ / 2 * W.a₃ + 2 * (-W.b₂ / 12) * W.a₂ -
      (-(W.a₃ + -W.b₂ / 12 * W.a₁) / 2 + -W.b₂ / 12 * (-W.a₁ / 2)) * W.a₁ +
      3 * (-W.b₂ / 12) ^ 2 - 2 * (-W.a₁ / 2) * (-(W.a₃ + -W.b₂ / 12 * W.a₁) / 2) = -W.c₄ / 48 := by
    simp only [c₄, b₂, b₄]; ring
  have e₆ : W.a₆ + -W.b₂ / 12 * W.a₄ + (-W.b₂ / 12) ^ 2 * W.a₂ + (-W.b₂ / 12) ^ 3 -
      -(W.a₃ + -W.b₂ / 12 * W.a₁) / 2 * W.a₃ - (-(W.a₃ + -W.b₂ / 12 * W.a₁) / 2) ^ 2 -
      -W.b₂ / 12 * (-(W.a₃ + -W.b₂ / 12 * W.a₁) / 2) * W.a₁ = -W.c₆ / 864 := by
    simp only [c₆, b₂, b₄, b₆]; ring
  ext
  · simp only [variableChange_a₁, shortWeierstrass]; ring
  · simp only [variableChange_a₂, shortWeierstrass, b₂]; ring
  · simp only [variableChange_a₃, shortWeierstrass]; ring
  · simp only [variableChange_a₄, shortWeierstrass, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [e₄, hc₄]; field_simp; ring
  · simp only [variableChange_a₆, shortWeierstrass, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [e₆, hValueNeZero_19]; field_simp; ring
theorem logCondition_10 : LogCondition_29 := by
  intro hM hV W hΔ hminImpl
  obtain ⟨u, hu0, hIsUnitIdentity_5, A, B, hA, hB, hred⟩ := powEqPrimeCondition (hM W hΔ hminImpl)
  have hdisc : negCubicDiscr A B * (u : ℤ) ^ 12 = -136048896 * W.Δ := by
    unfold negCubicDiscr
    linear_combination
      (-4 * ((u : ℤ) ^ 8 * A ^ 2 + (u : ℤ) ^ 4 * A * (-27 * W.c₄) + (-27 * W.c₄) ^ 2)) * hA +
      (-27 * ((u : ℤ) ^ 6 * B + -54 * W.c₆)) * hB + 78732 * W.c_relation
  have hsdImpl : negCubicDiscr A B ≠ 0 := by
    intro h
    rw [h, zero_mul] at hdisc
    exact hΔ (by linarith)
  refine ⟨A, B, hsdImpl, hred, ?_, ?_⟩
  · have hZImpl : |W.Δ| ≤ |negCubicDiscr A B| * 36 ^ 12 := by
      have h₁ : |negCubicDiscr A B| * (u : ℤ) ^ 12 = 136048896 * |W.Δ| := by
        rw [← abs_of_nonneg (by positivity : (0 : ℤ) ≤ (u : ℤ) ^ 12), ← abs_mul, hdisc, abs_mul]
        norm_num
      have h₂ : (u : ℤ) ^ 12 ≤ 36 ^ 12 :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hIsUnitIdentity_5) 12
      nlinarith [abs_nonneg W.Δ, abs_nonneg (negCubicDiscr A B)]
    have hR : |(W.Δ : ℝ)| ≤ |(negCubicDiscr A B : ℝ)| * 36 ^ 12 := by exact_mod_cast hZImpl
    have hLamEqBy_14 : (negCubicDiscr A B : ℝ) ≠ 0 := by exact_mod_cast hsdImpl
    calc Real.log |(W.Δ : ℝ)| ≤ Real.log (|(negCubicDiscr A B : ℝ)| * 36 ^ 12) :=
          Real.log_le_log (abs_pos.2 (by exact_mod_cast hΔ)) hR
      _ = Real.log |(negCubicDiscr A B : ℝ)| + 12 * Real.log 36 := by
          rw [Real.log_mul (abs_ne_zero.2 hLamEqBy_14) (by positivity), Real.log_pow]
          push_cast; ring
  · have hu : (u : ℚ) ≠ 0 := by positivity
    have hA' : -27 * (W.baseChange ℚ).c₄ = (u : ℚ) ^ 4 * A := by
      simp only [baseChange, map_c₄, algebraMap_int_eq, eq_intCast]; exact_mod_cast hA
    have hB' : -54 * (W.baseChange ℚ).c₆ = (u : ℚ) ^ 6 * B := by
      simp only [baseChange, map_c₆, algebraMap_int_eq, eq_intCast]; exact_mod_cast hB
    obtain ⟨C, hC⟩ := weierstrassCurveIdentity_2    _ hu hA' hB'
    have key : ∀ W₂ : WeierstrassCurve ℚ, C • W.baseChange ℚ = W₂ →
        ∃ e : (W.baseChange ℚ).toAffine.Point ≃+ W₂.toAffine.Point, ∃ a b : ℚ, a ≠ 0 ∧
          ∀ (x y : ℚ) (h : (W.baseChange ℚ).toAffine.Nonsingular x y), ∃ (y' : ℚ)
            (h' : W₂.toAffine.Nonsingular (a * x + b) y'),
              e (.some x y h) = .some (a * x + b) y' h' := by
      rintro _ rfl
      exact hV _ C
    exact key _ hC
end Corollaries
