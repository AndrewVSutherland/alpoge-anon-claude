module
public import P.DiophantineApplications.BinaryPolynomialValues.ExistsCoeffSupportCard
public import P.DiophantineApplications.BinaryPolynomialValues.AddLePow

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.BinaryValues
namespace AbsMulAbsSubTheory

theorem subBound_71 {x y : ℤ} (h : x ≠ y) : (1 : ℝ) ≤ |(x : ℝ) - y| := by
  have h' : (1 : ℤ) ≤ |x - y| := Int.one_le_abs (sub_ne_zero.mpr h)
  have h'' : (1 : ℝ) ≤ ((|x - y| : ℤ) : ℝ) := by exact_mod_cast h'
  simpa using h''

theorem distBoundDetIdentity {q₀ q₁ q₂ a b X : ℝ} (ha : 1 ≤ |a|) (hb : 1 ≤ |b|) (hab : 1 ≤ |a - b|)
    (h₀ : |q₀| ≤ X) (h₁ : |q₀ + q₁ * a + q₂ * a ^ 2| ≤ |a| * X)
    (h₂ : |q₀ + q₁ * b + q₂ * b ^ 2| ≤ |b| * X) : |q₂| ≤ 3 * X := by
  have hX : 0 ≤ X := (abs_nonneg _).trans h₀
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at ha
  have hb0Impl : b ≠ 0 := by rintro rfl; norm_num at hb
  have hAlgebraMapNeHv : a - b ≠ 0 := by intro h; rw [h] at hab; norm_num at hab
  have hSubNeMapZero : b - a ≠ 0 := by intro h; apply hAlgebraMapNeHv; linarith
  have hidImpl : q₂ = q₀ / (a * b) + (q₀ + q₁ * a + q₂ * a ^ 2) / (a * (a - b)) +
      (q₀ + q₁ * b + q₂ * b ^ 2) / (b * (b - a)) := by
    field_simp
    ring
  have t₀ : |q₀ / (a * b)| ≤ X := by
    rw [abs_div, abs_mul]
    exact (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le ha hb)).trans h₀
  have t₁ : |(q₀ + q₁ * a + q₂ * a ^ 2) / (a * (a - b))| ≤ X := by
    rw [abs_div, abs_mul, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hab (mul_nonneg hX (abs_nonneg a))
    linarith
  have t₂ : |(q₀ + q₁ * b + q₂ * b ^ 2) / (b * (b - a))| ≤ X := by
    have hba : 1 ≤ |b - a| := by rwa [abs_sub_comm]
    rw [abs_div, abs_mul, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hba (mul_nonneg hX (abs_nonneg b))
    linarith
  rw [hidImpl]
  calc _ ≤ |q₀ / (a * b)| + |(q₀ + q₁ * a + q₂ * a ^ 2) / (a * (a - b))| +
        |(q₀ + q₁ * b + q₂ * b ^ 2) / (b * (b - a))| := abs_add_three _ _ _
    _ ≤ 3 * X := by linarith

theorem addBound_478 {q₀ q₁ q₂ a X : ℝ} (ha : 1 ≤ |a|) (h₀ : |q₀| ≤ X)
    (h₁ : |q₀ + q₁ * a + q₂ * a ^ 2| ≤ |a| * X) : |q₁| ≤ 2 * X + |q₂| * |a| := by
  have hX : 0 ≤ X := (abs_nonneg _).trans h₀
  have hidImpl : q₁ * a = (q₀ + q₁ * a + q₂ * a ^ 2) - q₀ - q₂ * a ^ 2 := by ring
  have h : |q₁| * |a| ≤ |a| * X + X + |q₂| * |a| ^ 2 := by
    rw [← abs_mul, hidImpl]
    calc _ ≤ |q₀ + q₁ * a + q₂ * a ^ 2 - q₀| + |q₂ * a ^ 2| := abs_sub _ _
      _ ≤ |q₀ + q₁ * a + q₂ * a ^ 2| + |q₀| + |q₂ * a ^ 2| := by gcongr; exact abs_sub _ _
      _ ≤ _ := by rw [abs_mul, abs_pow]; linarith
  have ha0 : 0 < |a| := by linarith
  have hOneStrictBound_4 : X ≤ |a| * X := le_mul_of_one_le_left hX ha
  have h' : |q₁| * |a| ≤ (2 * X + |q₂| * |a|) * |a| := by nlinarith
  exact le_of_mul_le_mul_right h' ha0

theorem existsMvPolynomial_23 {γ : ℕ → ℕ → ℝ} (hγ : ArithmeticDeductionCondition γ 48) {r e : ℝ} (he : 0 < e) (K₂ : ℝ)
    (hK₂ : 1 ≤ K₂) : ∃ mvPolynomialInProof_61 : ℝ, 0 ≤ mvPolynomialInProof_61 ∧ ∀ s u₀ v₀ a b : ℝ, 1 ≤ s → ArithmeticDeductionCondition_3 e s u₀ v₀ →
      |rangeInProof_32 (arithmeticDeduction_3 r + γ) u₀ v₀| ≤ s ^ 27 →
      |rangeInProof_32 (arithmeticDeduction_3 r + γ) (u₀ + a) (v₀ + b)| ≤ s ^ 27 → 1 ≤ |a| → |a| ≤ s ^ 12 →
      |b| ≤ K₂ * |a| * s ^ 6 →
      |coeffImpl (arithmeticDeduction_3 r + γ) 1 0 u₀ v₀ * a + coeffImpl (arithmeticDeduction_3 r + γ) 0 1 u₀ v₀ * b| ≤
        mvPolynomialInProof_61 * a ^ 2 * s ^ 30 := by
  have hW : ArithmeticDeductionCondition (arithmeticDeduction_3 r + γ) 54 := (absurdInProof_2 r).add (hγ.mono (by norm_num))
  have hK : (1 : ℝ) ≤ 1 + 1 / e := by
    have : 0 < 1 / e := by positivity
    linarith
  set C : ℝ := 20 * supportCard (arithmeticDeduction_3 r + γ) * (1 + 1 / e) ^ 7 * K₂ ^ 3 with hC
  have hC0Impl : 0 ≤ C := by have := supportCardNonneg (arithmeticDeduction_3 r + γ); positivity
  refine ⟨C + 2, by linarith, ?_⟩
  intro s u₀ v₀ a b hs prodMulDistribHprod h0 h1 ha1Impl ha hb
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at ha1Impl
  have hBMembershipEqLtOfLtOfLe : 0 < |a| := by linarith
  obtain ⟨hu, hvImpl⟩ := prodMulDistribHprod.eqOrNeAbsZero he hs
  have hm : |b / a| ≤ K₂ * s ^ 6 := by
    rw [abs_div, div_le_iff₀ hBMembershipEqLtOfLtOfLe]
    linarith
  have key := rangeSupportCard hW (N := 2) (by norm_num) hK hK₂ hs hu hvImpl hm ha
  rw [rangeIdentity_141, div_mul_cancel₀ b ha0] at key
  norm_num at key
  have hlinImpl :
      (coeffImpl (arithmeticDeduction_3 r + γ) 1 0 u₀ v₀
          + coeffImpl (arithmeticDeduction_3 r + γ) 0 1 u₀ v₀ * (b / a)) * a
        = coeffImpl (arithmeticDeduction_3 r + γ) 1 0 u₀ v₀ * a
          + coeffImpl (arithmeticDeduction_3 r + γ) 0 1 u₀ v₀ * b := by
    field_simp
  rw [hlinImpl] at key
  have hCe : 20 * supportCard (arithmeticDeduction_3 r + γ) * (1 + e⁻¹) ^ 7 * K₂ ^ 3 = C := by rw [hC, one_div]
  rw [hCe] at key
  have ha2Impl : 1 ≤ a ^ 2 := by nlinarith [sq_abs a]
  have hPowEqBy_280 : s ^ 27 ≤ a ^ 2 * s ^ 30 := by
    calc s ^ 27 ≤ s ^ 30 := pow_le_pow_right₀ hs (by norm_num)
      _ ≤ a ^ 2 * s ^ 30 := le_mul_of_one_le_left (by positivity) ha2Impl
  rw [abs_le] at key h0 h1 ⊢
  constructor <;> nlinarith [key.1, key.2, h0.1, h0.2, h1.1, h1.2]

theorem detLeCard_5 {a a' b b' mvPolynomialInProof_1069 mvPolynomialInProof_1071 mvPolynomialInProof_61 c s r e : ℝ} (hs : 0 < s) (hMvPolynomialNonneg_2 : 0 ≤ mvPolynomialInProof_61)
    (hreImpl : 0 < r * e ^ 2) (h₁ : |mvPolynomialInProof_1069 * a + mvPolynomialInProof_1071 * b| ≤ mvPolynomialInProof_61 * a ^ 2 * s ^ 30)
    (h₂ : |mvPolynomialInProof_1069 * a' + mvPolynomialInProof_1071 * b'| ≤ mvPolynomialInProof_61 * a' ^ 2 * s ^ 30) (hT : r * e ^ 2 * s ^ 36 ≤ |mvPolynomialInProof_1071|)
    (ha : |a| ≤ c * s ^ 2) (ha' : |a'| ≤ c * s ^ 2) (hc : 2 * mvPolynomialInProof_61 * c ^ 3 ≤ r * e ^ 2 / 2) :
    |a * b' - a' * b| ≤ 1 / 2 := by
  have hdetImpl : (a * b' - a' * b) * mvPolynomialInProof_1071 =
      a * (mvPolynomialInProof_1069 * a' + mvPolynomialInProof_1071 * b') - a' * (mvPolynomialInProof_1069 * a + mvPolynomialInProof_1071 * b) := by ring
  have hcs0 : 0 ≤ c * s ^ 2 := (abs_nonneg a).trans ha
  have e₁ : a' ^ 2 ≤ (c * s ^ 2) ^ 2 := by rw [← sq_abs a']; gcongr
  have e₂ : a ^ 2 ≤ (c * s ^ 2) ^ 2 := by rw [← sq_abs a]; gcongr
  have hPowEqBy_328 : |a| * a' ^ 2 ≤ c ^ 3 * s ^ 6 := by
    calc |a| * a' ^ 2 ≤ (c * s ^ 2) * (c * s ^ 2) ^ 2 := by gcongr
      _ = c ^ 3 * s ^ 6 := by ring
  have hPowEqBy_779 : |a'| * a ^ 2 ≤ c ^ 3 * s ^ 6 := by
    calc |a'| * a ^ 2 ≤ (c * s ^ 2) * (c * s ^ 2) ^ 2 := by gcongr
      _ = c ^ 3 * s ^ 6 := by ring
  have k₁ : |a * b' - a' * b| * |mvPolynomialInProof_1071| ≤ 2 * mvPolynomialInProof_61 * c ^ 3 * s ^ 36 := by
    rw [← abs_mul, hdetImpl]
    calc _ ≤ |a * (mvPolynomialInProof_1069 * a' + mvPolynomialInProof_1071 * b')| + |a' * (mvPolynomialInProof_1069 * a + mvPolynomialInProof_1071 * b)| := abs_sub _ _
      _ ≤ |a| * (mvPolynomialInProof_61 * a' ^ 2 * s ^ 30) + |a'| * (mvPolynomialInProof_61 * a ^ 2 * s ^ 30) := by
          rw [abs_mul, abs_mul]; gcongr
      _ = mvPolynomialInProof_61 * s ^ 30 * (|a| * a' ^ 2 + |a'| * a ^ 2) := by ring
      _ ≤ mvPolynomialInProof_61 * s ^ 30 * (c ^ 3 * s ^ 6 + c ^ 3 * s ^ 6) := by gcongr
      _ = 2 * mvPolynomialInProof_61 * c ^ 3 * s ^ 36 := by ring
  have k₂ : |a * b' - a' * b| * (r * e ^ 2 * s ^ 36) ≤ (1 / 2) * (r * e ^ 2 * s ^ 36) := by
    calc _ ≤ |a * b' - a' * b| * |mvPolynomialInProof_1071| := by gcongr
      _ ≤ 2 * mvPolynomialInProof_61 * c ^ 3 * s ^ 36 := k₁
      _ ≤ (r * e ^ 2 / 2) * s ^ 36 := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right k₂ (by positivity)

theorem powBoundInProof_1566 {H₀ H₁ H₂ p₁ p₂ a a' c s C₃ : ℝ} (hs : 1 ≤ s) (hc1 : c ≤ 1) (hValuePos_31 : 0 ≤ C₃)
    (ha1Impl : 1 ≤ |a|) (hOneBound_43 : 1 ≤ |a'|) (haaImpl : 1 ≤ |a - a'|) (ha : |a| ≤ c * s ^ 2)
    (ha' : |a'| ≤ c * s ^ 2) (h₀ : |H₀| ≤ s ^ 27) (h₁ : |H₁| ≤ s ^ 27) (h₂ : |H₂| ≤ s ^ 27)
    (j₁ : |H₁ - (H₀ + p₁ * a + p₂ * a ^ 2)| ≤ C₃ * |a| ^ 3 * s ^ 18)
    (j₂ : |H₂ - (H₀ + p₁ * a' + p₂ * a' ^ 2)| ≤ C₃ * |a'| ^ 3 * s ^ 18)
    (absDiv : 5 * (1 + C₃) ≤ s) : |p₁| ≤ s ^ 33 ∧ |p₂| ≤ 3 * ((1 + C₃) * s ^ 27) := by
  have hs0 : 0 < s := by linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = s ^ 27 + C₃ * s ^ 22 := ⟨_, rfl⟩
  have hq : ∀ t H : ℝ, 1 ≤ |t| → |t| ≤ c * s ^ 2 → |H| ≤ s ^ 27 →
      |H - (H₀ + p₁ * t + p₂ * t ^ 2)| ≤ C₃ * |t| ^ 3 * s ^ 18 →
      |H₀ + p₁ * t + p₂ * t ^ 2| ≤ |t| * X := by
    intro t H ht1Impl ht hH hj
    have htsImpl : |t| ^ 2 ≤ s ^ 4 := by
      calc |t| ^ 2 ≤ (c * s ^ 2) ^ 2 := by gcongr
        _ ≤ (1 * s ^ 2) ^ 2 := by gcongr; linarith [abs_nonneg t]
        _ = s ^ 4 := by ring
    have hQ : |H₀ + p₁ * t + p₂ * t ^ 2| ≤ s ^ 27 + C₃ * |t| ^ 3 * s ^ 18 := by
      have := abs_sub_abs_le_abs_sub H (H - (H₀ + p₁ * t + p₂ * t ^ 2))
      rw [sub_sub_cancel] at this
      have h' : |H₀ + p₁ * t + p₂ * t ^ 2| ≤ |H| + |H - (H₀ + p₁ * t + p₂ * t ^ 2)| := by
        have := abs_sub H (H - (H₀ + p₁ * t + p₂ * t ^ 2))
        rwa [sub_sub_cancel] at this
      linarith
    have hst : s ^ 27 ≤ |t| * s ^ 27 := le_mul_of_one_le_left (by positivity) ht1Impl
    have hC : C₃ * |t| ^ 3 * s ^ 18 ≤ |t| * (C₃ * s ^ 22) := by
      calc C₃ * |t| ^ 3 * s ^ 18 = |t| * (C₃ * |t| ^ 2 * s ^ 18) := by ring
        _ ≤ |t| * (C₃ * s ^ 4 * s ^ 18) := by gcongr
        _ = |t| * (C₃ * s ^ 22) := by ring
    rw [hX]
    nlinarith
  have hq₁ := hq a H₁ ha1Impl ha h₁ j₁
  have hq₂ := hq a' H₂ hOneBound_43 ha' h₂ j₂
  have hClosedBallMembership : |H₀| ≤ X := by
    have : 0 ≤ C₃ * s ^ 22 := by positivity
    linarith
  have hp₂ : |p₂| ≤ 3 * X := distBoundDetIdentity ha1Impl hOneBound_43 haaImpl hClosedBallMembership hq₁ hq₂
  have hp₁ : |p₁| ≤ 2 * X + |p₂| * |a| := addBound_478 ha1Impl hClosedBallMembership hq₁
  have hXs : X ≤ (1 + C₃) * s ^ 27 := by
    have : s ^ 22 ≤ s ^ 27 := pow_le_pow_right₀ hs (by norm_num)
    have : C₃ * s ^ 22 ≤ C₃ * s ^ 27 := by gcongr
    linarith
  have hAbsNonnegIdentity_2 : 0 ≤ X := (abs_nonneg _).trans hClosedBallMembership
  refine ⟨?_, by linarith⟩
  have hSBound_4 : s ≤ s ^ 4 := by
    calc s = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ 4 := pow_le_pow_right₀ hs (by norm_num)
  have hac : |a| ≤ s ^ 2 := by
    calc |a| ≤ c * s ^ 2 := ha
      _ ≤ 1 * s ^ 2 := by gcongr
      _ = s ^ 2 := one_mul _
  have hX1 : X ≤ X * s ^ 2 := le_mul_of_one_le_right hAbsNonnegIdentity_2 (one_le_pow₀ hs)
  have hpa : |p₂| * |a| ≤ 3 * X * s ^ 2 := by
    calc |p₂| * |a| ≤ (3 * X) * s ^ 2 := by gcongr
      _ = 3 * X * s ^ 2 := by ring
  calc |p₁| ≤ 5 * X * s ^ 2 := by linarith
    _ ≤ 5 * ((1 + C₃) * s ^ 27) * s ^ 2 := by gcongr
    _ = (5 * (1 + C₃)) * s ^ 29 := by ring
    _ ≤ s ^ 4 * s ^ 29 := by gcongr; linarith
    _ = s ^ 33 := by ring

theorem existsRange_3 {γ : ℕ → ℕ → ℝ} (hγ : ArithmeticDeductionCondition γ 48) {r e : ℝ} (hr : 0 < r) (he : 0 < e) :
    ∃ c s₀ : ℝ, 0 < c ∧ 1 ≤ s₀ ∧ ∀ s u₀ v₀ a b a' b' : ℝ, s₀ ≤ s →
      ArithmeticDeductionCondition_3 e s u₀ v₀ → ArithmeticDeductionCondition_3 e s (u₀ + a) (v₀ + b) → ArithmeticDeductionCondition_3 e s (u₀ + a') (v₀ + b') →
      |rangeInProof_32 (arithmeticDeduction_3 r + γ) u₀ v₀| ≤ s ^ 27 →
      |rangeInProof_32 (arithmeticDeduction_3 r + γ) (u₀ + a) (v₀ + b)| ≤ s ^ 27 →
      |rangeInProof_32 (arithmeticDeduction_3 r + γ) (u₀ + a') (v₀ + b')| ≤ s ^ 27 →
      1 ≤ |a| → 1 ≤ |a'| → 1 ≤ |a - a'| → |a| ≤ c * s ^ 2 → |a'| ≤ c * s ^ 2 →
      (|a * b' - a' * b| ≤ 1 / 2 → a * b' - a' * b = 0) → False := by
  obtain ⟨K₂, s₁, hK₂, hs₁, equationInProof⟩ := rangeLePow_19 hγ hr he
  obtain ⟨s₃, hs₃, hRangeNotMem⟩ := existsCoeffSupportCard hγ hr he
  obtain ⟨mvPolynomialInProof_61, hMvPolynomialNonneg_2, hlinImpl⟩ := existsMvPolynomial_23 hγ (r := r) he K₂ hK₂
  obtain ⟨κ, s₄, hκ, hs₄, hPBound_11⟩ := addLePow_72 hγ hr he
  have hW : ArithmeticDeductionCondition (arithmeticDeduction_3 r + γ) 54 := (absurdInProof_2 r).add (hγ.mono (by norm_num))
  have hK : (1 : ℝ) ≤ 1 + 1 / e := by
    have : 0 < 1 / e := by positivity
    linarith
  obtain ⟨C₃, hValuePos_31⟩ : ∃ C : ℝ, C = 20 * supportCard (arithmeticDeduction_3 r + γ) * (1 + 1 / e) ^ 7 * K₂ ^ 3 :=
    ⟨_, rfl⟩
  have hAddIdentity_274 : 0 ≤ C₃ := by rw [hValuePos_31]; have := supportCardNonneg (arithmeticDeduction_3 r + γ); positivity
  have hreImpl : 0 < r * e ^ 2 := by positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min 1 (r * e ^ 2 / (4 * (mvPolynomialInProof_61 + 1))) := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ lt_min one_pos (by positivity)
  have hc1 : c ≤ 1 := hc ▸ min_le_left _ _
  have hc2Impl : c ≤ r * e ^ 2 / (4 * (mvPolynomialInProof_61 + 1)) := hc ▸ min_le_right _ _
  have hc3 : 2 * mvPolynomialInProof_61 * c ^ 3 ≤ r * e ^ 2 / 2 := by
    have h4 : 4 * (mvPolynomialInProof_61 + 1) * c ≤ r * e ^ 2 := by
      rw [le_div_iff₀ (by positivity)] at hc2Impl; linarith
    have : c ^ 3 ≤ c := by
      calc c ^ 3 ≤ c ^ 1 := pow_le_pow_of_le_one hc0.le hc1 (by norm_num)
        _ = c := pow_one c
    calc 2 * mvPolynomialInProof_61 * c ^ 3 ≤ 2 * mvPolynomialInProof_61 * c := by gcongr
      _ ≤ 2 * (mvPolynomialInProof_61 + 1) * c := by gcongr; linarith
      _ = (4 * (mvPolynomialInProof_61 + 1) * c) / 2 := by ring
      _ ≤ r * e ^ 2 / 2 := by gcongr
  have h3 : 0 ≤ 3 * (1 + C₃) / κ := by positivity
  refine ⟨c, 1 + s₁ + s₃ + s₄ + 3 * (1 + C₃) / κ + 5 * (1 + C₃), hc0, by linarith, ?_⟩
  intro s u₀ v₀ a b a' b' hs hb₀ hb₁ hb₂ hv₀ hv₁ hv₂ ha1Impl hOneBound_43 haaImpl ha ha' hD
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hcs : c * s ^ 2 ≤ s ^ 12 := by
    calc c * s ^ 2 ≤ 1 * s ^ 2 := by gcongr
      _ = s ^ 2 := one_mul _
      _ ≤ s ^ 12 := pow_le_pow_right₀ hs1 (by norm_num)
  obtain ⟨hu, hvImpl⟩ := hb₀.eqOrNeAbsZero he hs1
  have hsbImpl : |b| ≤ K₂ * |a| * s ^ 6 := by
    have := equationInProof s u₀ v₀ (u₀ + a) (v₀ + b) (by linarith) hb₀ hb₁ hv₀ hv₁ (by simpa using ha1Impl)
      (by simpa using ha.trans hcs)
    simpa using this
  have hsb' : |b'| ≤ K₂ * |a'| * s ^ 6 := by
    have := equationInProof s u₀ v₀ (u₀ + a') (v₀ + b') (by linarith) hb₀ hb₂ hv₀ hv₂ (by simpa using hOneBound_43)
      (by simpa using ha'.trans hcs)
    simpa using this
  have hl₁ := hlinImpl s u₀ v₀ a b hs1 hb₀ hv₀ hv₁ ha1Impl (ha.trans hcs) hsbImpl
  have hl₂ := hlinImpl s u₀ v₀ a' b' hs1 hb₀ hv₀ hv₂ hOneBound_43 (ha'.trans hcs) hsb'
  have hT := hRangeNotMem s u₀ v₀ (by linarith) hb₀ hv₀
  have hD0 : a * b' - a' * b = 0 := hD (detLeCard_5 hs0 hMvPolynomialNonneg_2 hreImpl hl₁ hl₂ hT ha ha' hc3)
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at ha1Impl
  have hBMembershipEqLtOfLtOfLe : 0 < |a| := by linarith
  obtain ⟨m, hMulEqUnits⟩ : ∃ m : ℝ, m = b / a := ⟨_, rfl⟩
  have hmb : m * a = b := by rw [hMulEqUnits]; exact div_mul_cancel₀ b ha0
  have hMaxEqMaxLe_2 : m * a' = b' := by
    rw [hMulEqUnits, div_mul_eq_mul_div, div_eq_iff ha0]; linarith
  have hm : |m| ≤ K₂ * s ^ 6 := by
    rw [hMulEqUnits, abs_div, div_le_iff₀ hBMembershipEqLtOfLtOfLe]; linarith
  have j₁ := rangeSupportCard hW (N := 3) (by norm_num) hK hK₂ hs1 hu hvImpl hm (ha.trans hcs)
  have j₂ := rangeSupportCard hW (N := 3) (by norm_num) hK hK₂ hs1 hu hvImpl hm (ha'.trans hcs)
  rw [rangeIdentity_106, hmb, ← hValuePos_31] at j₁
  rw [rangeIdentity_106, hMaxEqMaxLe_2, ← hValuePos_31] at j₂
  obtain ⟨hp₁, hp₂⟩ := powBoundInProof_1566 hs1 hc1 hAddIdentity_274 ha1Impl hOneBound_43 haaImpl ha ha' hv₀ hv₁ hv₂ j₁ j₂
    (by linarith)
  have hκs := hPBound_11 s u₀ v₀ m (by linarith) hb₀ hv₀ hp₁
  have hEquivIdentity : 3 * (1 + C₃) / κ < s ^ 3 := by
    have : s ≤ s ^ 3 := by
      calc s = s ^ 1 := (pow_one s).symm
        _ ≤ s ^ 3 := pow_le_pow_right₀ hs1 (by norm_num)
    linarith
  rw [div_lt_iff₀ hκ] at hEquivIdentity
  have : 3 * ((1 + C₃) * s ^ 27) < κ * s ^ 30 := by
    calc 3 * ((1 + C₃) * s ^ 27) = 3 * (1 + C₃) * s ^ 27 := by ring
      _ < s ^ 3 * κ * s ^ 27 := by gcongr
      _ = κ * s ^ 30 := by ring
  linarith

theorem mulEqZero_67 (x₁ y₁ x₂ y₂ : ℤ) (h : |(x₁ : ℝ) * y₂ - x₂ * y₁| ≤ 1 / 2) :
    (x₁ : ℝ) * y₂ - x₂ * y₁ = 0 := by
  have hc : ((x₁ * y₂ - x₂ * y₁ : ℤ) : ℝ) = (x₁ : ℝ) * y₂ - x₂ * y₁ := by push_cast; ring
  rw [← hc] at h ⊢
  by_contra hNeInProof
  have h0 : x₁ * y₂ - x₂ * y₁ ≠ 0 := by exact_mod_cast hNeInProof
  have h1 : (1 : ℝ) ≤ |((x₁ * y₂ - x₂ * y₁ : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h0
  linarith

end AbsMulAbsSubTheory

open AbsMulAbsSubTheory in
theorem notExistsNotLt : BinaryPolynomialSupportCondition := by
  intro g r e hr he hg
  obtain ⟨c, s₀, hc, hs₀, H⟩ := existsRange_3 (coeffInProof_27 hg) (r := (r : ℝ)) (by exact_mod_cast hr) he
  refine ⟨c, s₀ ^ 12, hc, fun Y hY z hinj hIcoInclusion prodMulDistribHprod => ?_⟩
  by_contra hNeInProof
  simp only [not_exists, not_lt] at hNeInProof
  have hY0Impl : 0 ≤ Y := le_trans (by positivity) hY
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = Y ^ (1 / 12 : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hsdef ▸ Real.rpow_nonneg hY0Impl _
  have hpowImpl : ∀ (n : ℕ) (x : ℝ), x = n / 12 → Y ^ x = s ^ n := by
    intro n x hx
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul hY0Impl, hx]
    congr 1
    ring
  have hYEqRpowOne : Y = s ^ 12 := by rw [← hpowImpl 12 1 (by norm_num), Real.rpow_one]
  have expInProof_148 : Y ^ (1 / 6 : ℝ) = s ^ 2 := hpowImpl 2 _ (by norm_num)
  have h32 : Y ^ (3 / 2 : ℝ) = s ^ 18 := hpowImpl 18 _ (by norm_num)
  have hPowEqPowLePowOfLeOne_2 : Y ^ (9 / 4 : ℝ) = s ^ 27 := hpowImpl 27 _ (by norm_num)
  have hs : s₀ ≤ s := by
    rw [hYEqRpowOne] at hY
    exact le_of_pow_le_pow_left₀ (by norm_num) hs0 hY
  rw [expInProof_148] at hIcoInclusion
  rw [h32, hYEqRpowOne] at prodMulDistribHprod
  rw [hPowEqPowLePowOfLeOne_2] at hNeInProof
  have hCardEqHY : ∀ i, ArithmeticDeductionCondition_3 e s ((z i).1 : ℝ) ((z i).2 : ℝ) := prodMulDistribHprod
  have hvalImpl : ∀ i, |rangeInProof_32 (arithmeticDeduction_3 r + coeffInProof_13 g) ((z i).1 : ℝ) ((z i).2 : ℝ)| ≤ s ^ 27 := by
    intro i
    rw [← aevalEqC hg]
    exact hNeInProof i
  have hne' : ∀ i j : Fin 3, i ≠ j → (z i).1 ≠ (z j).1 := fun i j hij h => hij (hinj h)
  have hw : ∀ i j, |((z i).1 : ℝ) - (z j).1| ≤ c * s ^ 2 := fun i j =>
    abs_sub_le_iff.mpr ⟨hIcoInclusion i j, hIcoInclusion j i⟩
  refine H s ((z 0).1) ((z 0).2) (((z 1).1 : ℝ) - (z 0).1) (((z 1).2 : ℝ) - (z 0).2)
    (((z 2).1 : ℝ) - (z 0).1) (((z 2).2 : ℝ) - (z 0).2) hs (hCardEqHY 0) ?_ ?_ (hvalImpl 0) ?_ ?_
    (subBound_71 (hne' 1 0 (by decide))) (subBound_71 (hne' 2 0 (by decide)))
    ?_ (hw 1 0) (hw 2 0) ?_
  · convert hCardEqHY 1 using 1 <;> ring
  · convert hCardEqHY 2 using 1 <;> ring
  · convert hvalImpl 1 using 3 <;> ring
  · convert hvalImpl 2 using 3 <;> ring
  · convert subBound_71 (hne' 1 2 (by decide)) using 2
    ring
  · intro h
    have := mulEqZero_67 ((z 1).1 - (z 0).1) ((z 1).2 - (z 0).2) ((z 2).1 - (z 0).1)
      ((z 2).2 - (z 0).2)
    push_cast at this
    exact this h

end Arithmetic.Deduction.BinaryValues
