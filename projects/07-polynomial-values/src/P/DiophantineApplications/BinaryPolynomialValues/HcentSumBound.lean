module
public import P.DiophantineApplications.BinaryPolynomialValues.EvalPderiv
public import P.DiophantineApplications.BinaryPolynomialValues.Count

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.BinaryValues
namespace AbsPosSubNeZeroTheory
open MvPolynomial

theorem powIdentity_549 (M : ℝ) (n : ℕ) (hM : 1 ≤ M) (hn : 1 ≤ n) :
    1 ≤ M ^ (1 / (48 * n : ℝ)) ∧ M ^ (1 / (48 * n : ℝ)) ≤ (M ^ (1 / (48 * n : ℝ))) ^ n ∧
      M = ((M ^ (1 / (48 * n : ℝ))) ^ n) ^ 48 ∧
      ∀ j : ℕ, (M ^ j) ^ (1 / (48 * n : ℝ)) = (M ^ (1 / (48 * n : ℝ))) ^ j := by
  have hM0Impl : 0 ≤ M := by linarith
  have hn0Impl : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 1 ≤ M ^ (1 / (48 * n : ℝ)) := Real.one_le_rpow hM (by positivity)
  refine ⟨hr, ?_, ?_, fun j => ?_⟩
  · calc M ^ (1 / (48 * n : ℝ)) = (M ^ (1 / (48 * n : ℝ))) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hr hn
  · rw [← pow_mul, ← Real.rpow_natCast (M ^ _) (n * 48), ← Real.rpow_mul hM0Impl]
    have h : (1 / (48 * n : ℝ)) * ((n * 48 : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp
    rw [h, Real.rpow_one]
  · rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hM0Impl, ← Real.rpow_mul hM0Impl,
      mul_comm]

theorem addBound_454 (a κ B : ℝ) (z : ℤ × ℤ) (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1 / 4) (hB : 1 ≤ B)
    (h1 : B ≤ (z.2 : ℝ)) (h2 : (z.2 : ℝ) ≤ 2 * B) (h3 : |(z.1 : ℝ) - a * z.2| ≤ κ * z.2) :
    logHeightLeFinrank_2 z ≤ (2 * |a| + 4) * B := by
  have hvImpl : 0 ≤ (z.2 : ℝ) := by linarith
  have hu : |(z.1 : ℝ)| ≤ |(z.1 : ℝ) - a * z.2| + |a| * z.2 := by
    calc |(z.1 : ℝ)| = |((z.1 : ℝ) - a * z.2) + a * z.2| := by ring_nf
      _ ≤ |(z.1 : ℝ) - a * z.2| + |a * z.2| := abs_add_le _ _
      _ = |(z.1 : ℝ) - a * z.2| + |a| * z.2 := by rw [abs_mul, abs_of_nonneg hvImpl]
  have ha : 0 ≤ |a| := abs_nonneg a
  unfold logHeightLeFinrank_2
  rw [abs_of_nonneg hvImpl]
  nlinarith

theorem mulIdentity_1137 (g h : BinaryPolynomial) (z : ℤ × ℤ) : val (g * h) z = val g z * val h z := by
  simp [val, ev]

theorem iffRpowNatCast (a κ c : ℝ) (z : ℤ × ℤ) :
    ((z.1 : ℚ), (z.2 : ℚ)) ∈ TopIdentitySignIdentityCondition 1 a κ c ↔
      |(z.1 : ℝ) - a * z.2| ≤ κ * z.2 ∧ c < (z.2 : ℝ) := by
  simp [TopIdentitySignIdentityCondition]

end AbsPosSubNeZeroTheory

open AbsPosSubNeZeroTheory in
theorem hcentSumBound : ArithmeticDeductionCondition_18 := by
  intro orderInProof_33 hcent_3 hcent_2 modelCondition_11 shiftInProof_6 f k a b ha hdegImpl hk hcent
  obtain ⟨F, a', b', sumBound, hF, hsupp, htop, -⟩ := id hcent
  set n : ℕ := (4 * k + 2) * k with hn
  have hn1 : 1 ≤ n := by rw [hn]; nlinarith
  set ε : ℝ := 1 / (48 * n : ℝ) with hPowIdentity_24
  have hε : 0 < ε := by positivity
  obtain ⟨H₁, C₁, hH₁, hC₁, hchain⟩ := orderInProof_33 f ε hε
  obtain ⟨H₂, hISupNonnegOfNonnegHomClass, hH₂, infinitePlaceInProof, c₀, hInfinitePlaceNonneg, hc₀, hsize⟩ := modelCondition_11 f k a b ε hk hε hcent
  have hd : 0 < |a' - a| := abs_pos.mpr (sub_ne_zero.mpr sumBound)
  set κ : ℝ := min infinitePlaceInProof (min (1 / 4) (|a' - a| / 4)) with algebraMapIntermediateField_7
  have hκ : 0 < κ := lt_min hInfinitePlaceNonneg (lt_min (by norm_num) (by positivity))
  have hInfinitePlaceEqMinLeLeft : κ ≤ infinitePlaceInProof := min_le_left _ _
  have hκ₁ : κ ≤ 1 / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have lamInProof_90 : κ ≤ |a' - a| / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  set c : ℝ := max c₀ 1 with submoduleInProof_696
  set CsImpl : ℝ := max hISupNonnegOfNonnegHomClass 1 with maxInProof_133
  have hLeMaxRightIdentity_36 : 1 ≤ CsImpl := le_max_right _ _
  set A₀ : ℝ := (|a'| + 1) / |a' - a| * C₁ with hA₀
  have hMulEqMulNonneg_30 : 0 ≤ A₀ := by positivity
  set c₂ : ℝ := 2 * |a| + 4 with hc₂
  have hRpowNatCast_3 : 0 < c₂ := by positivity
  set D₀ : ℝ := (c₂ * CsImpl) ^ ε with hFactorialIdentity
  have hRpowNatCast : 0 ≤ D₀ := by positivity
  set Γ : ℝ := (A₀ * c₂ * D₀) ^ (k - 2) with hΓ
  obtain ⟨Cc, hcountImpl⟩ := countImpl F k a b a' b' κ CsImpl Γ hk ha hdegImpl sumBound hκ hκ₁ lamInProof_90 hsupp htop shiftInProof_6 hcent_2
  have hsub : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ TopIdentitySignIdentityCondition 1 a κ c →
      ((z.1 : ℚ), (z.2 : ℚ)) ∈ TopIdentitySignIdentityCondition 1 a infinitePlaceInProof c₀ := by
    intro z hz
    rw [iffRpowNatCast] at hz ⊢
    have hvImpl : 0 ≤ (z.2 : ℝ) := by linarith [le_max_right c₀ 1, hz.2]
    exact ⟨le_trans hz.1 (mul_le_mul_of_nonneg_right hInfinitePlaceEqMinLeLeft hvImpl),
      lt_of_le_of_lt (le_max_left _ _) hz.2⟩
  refine ⟨κ, c, hκ, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  refine hcent_3 f (H₁ * H₂) (TopIdentitySignIdentityCondition 1 a κ c) (1 / 8) (max CsImpl (2 * max Cc 0)) ((4 * k + 2 : ℕ) : ℝ)
    (mul_ne_zero hH₁ hH₂) (by norm_num) ?_ ?_ ?_
  · rintro ⟨p, q⟩ hz
    have h : c < (q : ℝ) := hz.2
    have h1 : (1 : ℝ) ≤ q := by linarith [le_max_right c₀ 1]
    exact_mod_cast h1
  · intro z hz hH
    rw [mulIdentity_1137] at hH
    have h := (hsize z (hsub z hz) (right_ne_zero_of_mul hH)).1
    rw [Real.rpow_natCast]
    have h0 : 0 ≤ (1 + |(val f z : ℝ)|) ^ (4 * k + 2) := by positivity
    calc (z.2 : ℝ) ≤ hISupNonnegOfNonnegHomClass * (1 + |(val f z : ℝ)|) ^ (4 * k + 2) := h
      _ ≤ max CsImpl (2 * max Cc 0) * (1 + |(val f z : ℝ)|) ^ (4 * k + 2) :=
        mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) h0
  · intro N B hN hB T hT
    have hM : 1 ≤ 2 * N := by linarith
    obtain ⟨hr, hryImpl, hMulVecEqZero, hpowImpl⟩ := powIdentity_549 (2 * N) n hM hn1
    set r : ℝ := (2 * N) ^ (1 / (48 * n : ℝ)) with aevalCoeff_6
    set y : ℝ := r ^ n with cardInProof_146
    have hy : 1 ≤ y := le_trans hr hryImpl
    have hy0 : 0 ≤ y := by linarith
    have inlInr : 0 ≤ N := by linarith
    have hcTImpl := hcountImpl y B T hy hB ?_
    · have hPowEqOneLePow_65 : y ^ 42 ≤ 2 * N ^ (7 / 8 : ℝ) := by
        have e1 : y ^ 42 = (2 * N) ^ (7 / 8 : ℝ) := by
          rw [hMulVecEqZero, ← Real.rpow_natCast y 48, ← Real.rpow_mul hy0, ← Real.rpow_natCast y 42]
          norm_num
        have e2 : (2 : ℝ) ^ (7 / 8 : ℝ) ≤ 2 := by
          calc (2 : ℝ) ^ (7 / 8 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        rw [e1, Real.mul_rpow (by norm_num) inlInr]
        exact mul_le_mul_of_nonneg_right e2 (by positivity)
      have hCc : Cc * y ^ 42 ≤ max Cc 0 * y ^ 42 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have hPowIdentity_477 : 0 ≤ N ^ (7 / 8 : ℝ) := by positivity
      rw [show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num]
      have hm : 0 ≤ max Cc 0 := le_max_right _ _
      nlinarith [le_max_right CsImpl (2 * max Cc 0), mul_le_mul_of_nonneg_left hPowEqOneLePow_65 hm]
    · intro z hz
      obtain ⟨hCoeffMemS, hH, hfN, h1, h2⟩ := hT z hz
      rw [mulIdentity_1137] at hH
      have expInProof_149 := left_ne_zero_of_mul hH
      have hH2 := right_ne_zero_of_mul hH
      have ht := (iffRpowNatCast a κ c z).1 hCoeffMemS
      obtain ⟨hsvImpl, hss⟩ := hsize z (hsub z hCoeffMemS) hH2
      have hfaImpl : 0 ≤ |(val f z : ℝ)| := abs_nonneg _
      have hf1 : 1 + |(val f z : ℝ)| ≤ 2 * N := by linarith
      refine ⟨h1, h2, ht.1, ?_, ?_⟩
      · calc |(z.1 : ℝ) - a * z.2 - b| * z.2 ≤ hISupNonnegOfNonnegHomClass * (1 + |(val f z : ℝ)|) ^ (1 + ε) := hss
          _ ≤ CsImpl * (2 * N) ^ (1 + ε) :=
            mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow (by positivity) hf1 (by positivity))
              (by positivity) (by positivity)
          _ = CsImpl * (2 * N * r) := by rw [Real.rpow_add (by positivity), Real.rpow_one]
          _ ≤ CsImpl * y ^ 49 := by
            rw [pow_succ, ← hMulVecEqZero]
            gcongr
      · have hderImpl := evalPderiv f F a b a' b' sumBound hF C₁ ε (by linarith) z (hchain z expInProof_149) (k - 2)
        have heightLeFinrank := addBound_454 a κ B z hκ.le hκ₁ hB h1 h2 ht.1
        have hUnfoldIdentity_4 : 0 < logHeightLeFinrank_2 z := by unfold logHeightLeFinrank_2; positivity
        have hBC : B ≤ CsImpl * (2 * N) ^ (4 * k + 2) :=
          calc B ≤ (z.2 : ℝ) := h1
            _ ≤ hISupNonnegOfNonnegHomClass * (1 + |(val f z : ℝ)|) ^ (4 * k + 2) := hsvImpl
            _ ≤ CsImpl * (2 * N) ^ (4 * k + 2) :=
              mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by positivity) hf1 _)
                (by positivity) (by positivity)
        have hOneBound_30 : c₂ * B ≤ c₂ * CsImpl * (2 * N) ^ (4 * k + 2) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hBC hRpowNatCast_3.le
        have hPowEqBy_351 : logHeightLeFinrank_2 z ^ ε ≤ D₀ * r ^ (4 * k + 2) := by
          calc logHeightLeFinrank_2 z ^ ε ≤ (c₂ * CsImpl * (2 * N) ^ (4 * k + 2)) ^ ε :=
                Real.rpow_le_rpow hUnfoldIdentity_4.le (heightLeFinrank.trans hOneBound_30) hε.le
            _ = D₀ * r ^ (4 * k + 2) := by
              rw [Real.mul_rpow (by positivity) (by positivity), hpowImpl]
        have hOneLeSz : logHeightLeFinrank_2 z ^ (1 + ε) ≤ c₂ * B * (D₀ * r ^ (4 * k + 2)) := by
          rw [Real.rpow_add hUnfoldIdentity_4, Real.rpow_one]
          exact mul_le_mul heightLeFinrank hPowEqBy_351 (by positivity) (by positivity)
        have hknImpl : (4 * k + 2) * (k - 2) ≤ n := by
          rw [hn]
          exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        have hrk : r ^ ((4 * k + 2) * (k - 2)) ≤ y := pow_le_pow_right₀ hr hknImpl
        have hOneLePowIdentity_8 : 0 ≤ logHeightLeFinrank_2 z ^ (1 + ε) := by positivity
        calc |MvPolynomial.eval ![(z.1 : ℝ) - a * z.2 - b, (z.1 : ℝ) - a' * z.2 - b']
              ((MvPolynomial.pderiv 0)^[k - 2] F)|
            ≤ (A₀ * logHeightLeFinrank_2 z ^ (1 + ε)) ^ (k - 2) * |(val f z : ℝ)| := hderImpl
          _ ≤ (A₀ * (c₂ * B * (D₀ * r ^ (4 * k + 2)))) ^ (k - 2) * (2 * N) := by
            gcongr
            linarith
          _ = (A₀ * c₂ * D₀ * B * r ^ (4 * k + 2)) ^ (k - 2) * (2 * N) := by ring
          _ = Γ * B ^ (k - 2) * r ^ ((4 * k + 2) * (k - 2)) * (2 * N) := by
            rw [hΓ, pow_mul, mul_pow, mul_pow]
          _ ≤ Γ * B ^ (k - 2) * y * y ^ 48 := by
            rw [← hMulVecEqZero]
            gcongr
          _ = Γ * B ^ (k - 2) * y ^ 49 := by ring

end Arithmetic.Deduction.BinaryValues
