import P.AbcPolynomialMethod.SubspaceTheoremHeights.DimNeMatrix
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem.CastLEProdNonnegTheory
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
theorem dimEqZero_2 {R k : ℕ} {L : Fin R → Fin n → K} {om vMembership_5 : Fin (n.choose k) → K} :
    vMembership_5 ∈ submoduleInProof_107 L om ↔
      ∀ J : Fin k → Fin R, dimInProof_6 L J ⬝ᵥ om = 0 → dimInProof_6 L J ⬝ᵥ vMembership_5 = 0 := Iff.rfl

theorem multBound {G : Type} [Fintype G] [DecidableEq G]
    (infinitePlaceInProof_43 : InfinitePlace K → G) (T : Finset (FinitePlace K)) (equivFinInProof : FinitePlace K → G)
    (u₁ v₁ : InfinitePlace K → ℝ) (lamSubmodule v₂ : FinitePlace K → ℝ) {q : ℝ}
    (h : ∀ γ : G, (∏ w ∈ Finset.univ.filter (fun w => infinitePlaceInProof_43 w = γ), u₁ w ^ w.mult) *
        ∏ v ∈ T.filter (fun v => equivFinInProof v = γ), lamSubmodule v ≤
      ((∏ w ∈ Finset.univ.filter (fun w => infinitePlaceInProof_43 w = γ), v₁ w ^ w.mult) *
        ∏ v ∈ T.filter (fun v => equivFinInProof v = γ), v₂ v) * q)
    (hu₁ : ∀ w, 0 ≤ u₁ w) (hu₂ : ∀ v, 0 ≤ lamSubmodule v) :
    (∏ w, u₁ w ^ w.mult) * ∏ v ∈ T, lamSubmodule v ≤
      ((∏ w, v₁ w ^ w.mult) * ∏ v ∈ T, v₂ v) * q ^ Fintype.card G := by
  calc (∏ w, u₁ w ^ w.mult) * ∏ v ∈ T, lamSubmodule v
      = ∏ γ : G, ((∏ w ∈ Finset.univ.filter (fun w => infinitePlaceInProof_43 w = γ), u₁ w ^ w.mult) *
          ∏ v ∈ T.filter (fun v => equivFinInProof v = γ), lamSubmodule v) := by
        rw [Finset.prod_mul_distrib, Finset.prod_fiberwise, Finset.prod_fiberwise]
    _ ≤ ∏ γ : G, (((∏ w ∈ Finset.univ.filter (fun w => infinitePlaceInProof_43 w = γ), v₁ w ^ w.mult) *
          ∏ v ∈ T.filter (fun v => equivFinInProof v = γ), v₂ v) * q) :=
        Finset.prod_le_prod₀ (fun γ _ => mul_nonneg
          (Finset.prod_nonneg fun w _ => pow_nonneg (hu₁ w) _)
          (Finset.prod_nonneg fun v _ => hu₂ v)) fun γ _ => h γ
    _ = ((∏ w, v₁ w ^ w.mult) * ∏ v ∈ T, v₂ v) * q ^ Fintype.card G := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_fiberwise,
          Finset.prod_fiberwise, Finset.prod_const, Finset.card_univ]

theorem lamBound_32 {k : ℕ} {lam : Fin n → ℝ} (hlam : ∀ j, 0 < lam j) (hmono : Monotone lam)
    (hk : k < n) (hk1Impl : 1 ≤ k) {I : Fin (n.choose k)} (hI : I ≠ cardInProof_38 n k hk.le) :
    (∏ b : Fin k, lam (Fin.castLE hk.le b)) * lam ⟨k, hk⟩ ≤
      (∏ b, lam (cardOrderEmbOfFin n k I b)) * lam ⟨k - 1, by omega⟩ := by
  set last : Fin k := ⟨k - 1, by omega⟩ with hlast
  rw [← Finset.mul_prod_erase _ (fun b => lam (Fin.castLE hk.le b)) (Finset.mem_univ last),
    ← Finset.mul_prod_erase _ (fun b => lam (cardOrderEmbOfFin n k I b)) (Finset.mem_univ last)]
  have h1 : ∏ b ∈ Finset.univ.erase last, lam (Fin.castLE hk.le b) ≤
      ∏ b ∈ Finset.univ.erase last, lam (cardOrderEmbOfFin n k I b) :=
    Finset.prod_le_prod₀ (fun b _ => (hlam _).le) fun b _ =>
      hmono (Fin.le_def.mpr (by simpa using zeroLeSuccLe (strictMonoInProof_2 I) b))
  have h2 : lam ⟨k, hk⟩ ≤ lam (cardOrderEmbOfFin n k I last) :=
    hmono (Fin.le_def.mpr (kLeSub hk.le hk1Impl hI))
  have h3 : Fin.castLE hk.le last = ⟨k - 1, by omega⟩ := Fin.ext rfl
  rw [h3]
  calc lam ⟨k - 1, by omega⟩ * (∏ b ∈ Finset.univ.erase last, lam (Fin.castLE hk.le b)) *
        lam ⟨k, hk⟩
      = lam ⟨k - 1, by omega⟩ *
          ((∏ b ∈ Finset.univ.erase last, lam (Fin.castLE hk.le b)) * lam ⟨k, hk⟩) := by ring
    _ ≤ lam ⟨k - 1, by omega⟩ *
          ((∏ b ∈ Finset.univ.erase last, lam (cardOrderEmbOfFin n k I b)) * lam (cardOrderEmbOfFin n k I last)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (hlam _).le
          (Finset.prod_nonneg fun b _ => (hlam _).le)) (hlam _).le
    _ = _ := by ring

theorem logLeN_5 (n k : ℕ) : Real.log (n.choose k : ℝ) ≤ n := by
  rcases Nat.eq_zero_or_pos (n.choose k) with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Nat.cast_nonneg n
  · calc Real.log (n.choose k : ℝ) ≤ Real.log ((2 : ℝ) ^ n) :=
          Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.choose_le_two_pow n k)
      _ = n * Real.log 2 := Real.log_pow _ _
      _ ≤ n * 1 := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg n)
      _ = n := mul_one _

theorem logBound_38 (m : ℕ) : Real.log (m.factorial : ℝ) ≤ m * Real.log m := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos m)
    (by exact_mod_cast Nat.factorial_le_pow m)

theorem logLePow_15 (m : ℕ) : Real.log (m.factorial : ℝ) ≤ (m : ℝ) ^ 2 :=
  (logBound_38 m).trans (by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg m)) (Nat.cast_nonneg m))

theorem multBound_3 {k : ℕ} (T : Finset (FinitePlace K))
    (p₁ p₂ p₃ P : InfinitePlace K → ℝ) (q₁ q₂ q₃ Q : FinitePlace K → ℝ)
    (hp₁ : ∀ w, 0 ≤ p₁ w) (hp₂ : ∀ w, 0 ≤ p₂ w) (hp₃ : ∀ w, 0 ≤ p₃ w)
    (hq₁ : ∀ v, 0 ≤ q₁ v) (hq₂ : ∀ v, 0 ≤ q₂ v) (hValueNonneg_42 : ∀ v, 0 ≤ q₃ v)
    (hP : ∀ w, p₁ w ^ k * p₂ w * p₃ w ≤ P w) (hQ : ∀ v ∈ T, q₁ v ^ k * q₂ v * q₃ v ≤ Q v) :
    ((∏ w, p₁ w ^ w.mult) * ∏ v ∈ T, q₁ v) ^ k * ((∏ w, p₂ w ^ w.mult) * ∏ v ∈ T, q₂ v) *
      ((∏ w, p₃ w ^ w.mult) * ∏ v ∈ T, q₃ v) ≤ (∏ w, P w ^ w.mult) * ∏ v ∈ T, Q v := by
  have hw : ∀ w, 0 ≤ p₁ w ^ k * p₂ w * p₃ w := fun w =>
    mul_nonneg (mul_nonneg (pow_nonneg (hp₁ w) _) (hp₂ w)) (hp₃ w)
  have hvImpl : ∀ v, 0 ≤ q₁ v ^ k * q₂ v * q₃ v := fun v =>
    mul_nonneg (mul_nonneg (pow_nonneg (hq₁ v) _) (hq₂ v)) (hValueNonneg_42 v)
  have e : ((∏ w, p₁ w ^ w.mult) * ∏ v ∈ T, q₁ v) ^ k * ((∏ w, p₂ w ^ w.mult) * ∏ v ∈ T, q₂ v) *
      ((∏ w, p₃ w ^ w.mult) * ∏ v ∈ T, q₃ v) =
      (∏ w, (p₁ w ^ k * p₂ w * p₃ w) ^ w.mult) * ∏ v ∈ T, (q₁ v ^ k * q₂ v * q₃ v) := by
    simp only [mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow]
    have h : ∀ w : InfinitePlace K, (p₁ w ^ w.mult) ^ k = (p₁ w ^ k) ^ w.mult :=
      fun w => pow_right_comm _ _ _
    simp only [h]
    ring
  rw [e]
  exact mul_le_mul
    (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (hw w) _) fun w _ =>
      pow_le_pow_left₀ (hw w) (hP w) _)
    (Finset.prod_le_prod₀ (fun v _ => hvImpl v) hQ) (Finset.prod_nonneg fun v _ => hvImpl v)
    (Finset.prod_nonneg fun w _ => pow_nonneg ((hw w).trans (hP w)) _)

theorem logBound_134 {k d R₁ R₂ : ℕ} {relativeLogHeightImpl logBoundRelativeLogHeight Θ Δ D CastCharZeroIntegerData Bd ρ hSingleIdentity_10 M c₂ subalgebraInProof_5 completionIdentity : ℝ}
    (hrel0 : 0 < relativeLogHeightImpl) (hCompletionIdentityPos : 0 < completionIdentity) (hCwImpl : 0 < CastCharZeroIntegerData) (hBd : 0 < Bd) (kInProof : 0 ≤ ρ)
    (hValueNonneg_68 : 0 ≤ hSingleIdentity_10) (hM0Impl : 0 < M) (hc₂ : 0 < c₂) (carrierInProof_16 : 0 < subalgebraInProof_5) (hFrameIdentity_4 : 0 ≤ Θ) (hD0 : 0 ≤ D)
    (hrel : relativeLogHeightImpl ≤ logBoundRelativeLogHeight) (hΘ : logBoundRelativeLogHeight ≤ Θ * (c₂ ^ d * relativeLogHeightImpl) ^ R₁) (hΔ : 1 ≤ Δ)
    (hD : 1 ≤ D * (subalgebraInProof_5 ^ d) ^ R₂) (hmainImpl : D ^ k * Δ * Θ ≤ CastCharZeroIntegerData ^ d * Bd ^ d * ρ ^ d * hSingleIdentity_10 ^ k)
    (hM : hSingleIdentity_10 ≤ M) (hρ : ρ * completionIdentity ≤ 1) :
    Real.log relativeLogHeightImpl + d * Real.log completionIdentity ≤ d * Real.log CastCharZeroIntegerData + d * Real.log Bd + k * Real.log M +
      R₁ * (d * Real.log c₂ + Real.log relativeLogHeightImpl) + k * (R₂ * (d * Real.log subalgebraInProof_5)) := by
  have hq₁ : 0 < (c₂ ^ d * relativeLogHeightImpl) ^ R₁ := by positivity
  have hq₂ : 0 < (subalgebraInProof_5 ^ d) ^ R₂ := by positivity
  have h1 : relativeLogHeightImpl ≤ (D ^ k * Δ * Θ) * (c₂ ^ d * relativeLogHeightImpl) ^ R₁ * ((subalgebraInProof_5 ^ d) ^ R₂) ^ k := by
    have honeImpl : (1 : ℝ) ≤ Δ * (D * (subalgebraInProof_5 ^ d) ^ R₂) ^ k :=
      one_le_mul_of_one_le_of_one_le hΔ (one_le_pow₀ hD)
    calc relativeLogHeightImpl ≤ Θ * (c₂ ^ d * relativeLogHeightImpl) ^ R₁ := hrel.trans hΘ
      _ ≤ Θ * (c₂ ^ d * relativeLogHeightImpl) ^ R₁ * (Δ * (D * (subalgebraInProof_5 ^ d) ^ R₂) ^ k) :=
        le_mul_of_one_le_right (mul_nonneg hFrameIdentity_4 hq₁.le) honeImpl
      _ = _ := by ring
  have h2 : relativeLogHeightImpl ≤ (CastCharZeroIntegerData ^ d * Bd ^ d * ρ ^ d * M ^ k) * (c₂ ^ d * relativeLogHeightImpl) ^ R₁ *
      ((subalgebraInProof_5 ^ d) ^ R₂) ^ k := by
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hmainImpl.trans ?_) hq₁.le) (by positivity))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hValueNonneg_68 hM k) (by positivity)
  have h3 : relativeLogHeightImpl * completionIdentity ^ d ≤
      CastCharZeroIntegerData ^ d * Bd ^ d * M ^ k * (c₂ ^ d * relativeLogHeightImpl) ^ R₁ * ((subalgebraInProof_5 ^ d) ^ R₂) ^ k := by
    calc relativeLogHeightImpl * completionIdentity ^ d ≤ (CastCharZeroIntegerData ^ d * Bd ^ d * ρ ^ d * M ^ k) * (c₂ ^ d * relativeLogHeightImpl) ^ R₁ *
          ((subalgebraInProof_5 ^ d) ^ R₂) ^ k * completionIdentity ^ d := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (CastCharZeroIntegerData ^ d * Bd ^ d * M ^ k * (c₂ ^ d * relativeLogHeightImpl) ^ R₁ * ((subalgebraInProof_5 ^ d) ^ R₂) ^ k) *
          (ρ * completionIdentity) ^ d := by ring
      _ ≤ (CastCharZeroIntegerData ^ d * Bd ^ d * M ^ k * (c₂ ^ d * relativeLogHeightImpl) ^ R₁ * ((subalgebraInProof_5 ^ d) ^ R₂) ^ k) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (mul_nonneg kInProof hCompletionIdentityPos.le) hρ) (by positivity)
      _ = _ := mul_one _
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_mul (by positivity : relativeLogHeightImpl ≠ 0) (by positivity : completionIdentity ^ d ≠ 0),
    Real.log_mul (by positivity : CastCharZeroIntegerData ^ d * Bd ^ d * M ^ k * (c₂ ^ d * relativeLogHeightImpl) ^ R₁ ≠ 0)
      (by positivity : ((subalgebraInProof_5 ^ d) ^ R₂) ^ k ≠ 0),
    Real.log_mul (by positivity : CastCharZeroIntegerData ^ d * Bd ^ d * M ^ k ≠ 0)
      (by positivity : (c₂ ^ d * relativeLogHeightImpl) ^ R₁ ≠ 0),
    Real.log_mul (by positivity : CastCharZeroIntegerData ^ d * Bd ^ d ≠ 0) (by positivity : M ^ k ≠ 0),
    Real.log_mul (by positivity : CastCharZeroIntegerData ^ d ≠ 0) (by positivity : Bd ^ d ≠ 0)] at h4
  simp only [Real.log_pow] at h4
  rw [Real.log_mul (by positivity : c₂ ^ d ≠ 0) (by positivity : relativeLogHeightImpl ≠ 0), Real.log_pow] at h4
  linarith

theorem logLePow_18 {n k R : ℕ} (hk : k ≤ n) (hR : 1 ≤ R) {h₁ : ℝ} (hh₁ : 0 ≤ h₁) :
    Real.log ((n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 * (n.factorial : ℝ) ^ k *
        Real.exp h₁ ^ k) +
      Real.log (((n.choose k - 1).factorial : ℝ) *
        ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ (n.choose k - 1)) +
      (R : ℝ) ^ k * Real.log ((n.choose k : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k)) +
      k * ((R : ℝ) ^ n * Real.log ((n.factorial : ℝ) * Real.exp h₁ ^ n)) ≤
    16 * ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 * (1 + h₁) := by
  have hN : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have hkf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hnfImpl : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hEvalEqNorm : (0 : ℝ) < (n.choose k - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have he : (0 : ℝ) < Real.exp h₁ := Real.exp_pos h₁
  have e1 : Real.log ((n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 * (n.factorial : ℝ) ^ k *
      Real.exp h₁ ^ k) = 2 * Real.log (n.choose k) + 3 * Real.log k.factorial +
        k * Real.log n.factorial + k * h₁ := by
    rw [Real.log_mul (by positivity : (n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 *
        (n.factorial : ℝ) ^ k ≠ 0) (by positivity : Real.exp h₁ ^ k ≠ 0),
      Real.log_mul (by positivity : (n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 ≠ 0)
        (by positivity : (n.factorial : ℝ) ^ k ≠ 0),
      Real.log_mul (by positivity : (n.choose k : ℝ) ^ 2 ≠ 0)
        (by positivity : (k.factorial : ℝ) ^ 3 ≠ 0)]
    simp only [Real.log_pow, Real.log_exp, Nat.cast_ofNat]
  have e2 : Real.log (((n.choose k - 1).factorial : ℝ) *
      ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ (n.choose k - 1)) =
      Real.log (n.choose k - 1).factorial +
        ((n.choose k - 1 : ℕ) : ℝ) * (Real.log k.factorial + k * h₁) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  have e3Impl : Real.log ((n.choose k : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k)) =
      Real.log (n.choose k) + Real.log k.factorial + k * h₁ := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp]
    ring
  have e4 : Real.log ((n.factorial : ℝ) * Real.exp h₁ ^ n) = Real.log n.factorial + n * h₁ := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  rw [e1, e2, e3Impl, e4]
  have ha0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ht1Impl : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hr1 : (1 : ℝ) ≤ (R : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hR)
  have f1 : Real.log (n.choose k) ≤ n := logLeN_5 n k
  have hLogEqLogNatCastNonneg_3 : 0 ≤ Real.log (n.choose k) := Real.log_natCast_nonneg _
  have f3Impl : Real.log n.factorial ≤ (n : ℝ) ^ 2 := logLePow_15 n
  have hLogEqLogNatCastNonneg_8 : 0 ≤ Real.log n.factorial := Real.log_natCast_nonneg _
  have f2 : Real.log k.factorial ≤ (n : ℝ) ^ 2 :=
    (Real.log_le_log hkf (by exact_mod_cast Nat.factorial_le hk)).trans f3Impl
  have hLogEqLogNatCastNonneg_2 : 0 ≤ Real.log k.factorial := Real.log_natCast_nonneg _
  have f5 : ((n.choose k - 1 : ℕ) : ℝ) ≤ 2 ^ n := by
    exact_mod_cast (Nat.sub_le _ _).trans (Nat.choose_le_two_pow n k)
  have logInProof_153 : Real.log ((n.choose k - 1 : ℕ) : ℝ) ≤ n := by
    rcases Nat.eq_zero_or_pos (n.choose k - 1) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact ha0
    · exact (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast Nat.sub_le _ _)).trans f1
  have f4 : Real.log (n.choose k - 1).factorial ≤ 2 ^ n * n :=
    (logBound_38 _).trans (mul_le_mul f5 logInProof_153 (Real.log_natCast_nonneg _) (by linarith))
  have pairIdentity_2 : (k : ℝ) ≤ n := by exact_mod_cast hk
  have valueEqZero_24 : (R : ℝ) ^ k ≤ (R : ℝ) ^ n := pow_le_pow_right₀ (by exact_mod_cast hR) hk
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have b1Impl : (k : ℝ) * Real.log n.factorial ≤ n * (n : ℝ) ^ 2 := mul_le_mul pairIdentity_2 f3Impl hLogEqLogNatCastNonneg_8 ha0
  have b2Impl : (k : ℝ) * h₁ ≤ n * h₁ := mul_le_mul_of_nonneg_right pairIdentity_2 hh₁
  have b3Impl : ((n.choose k - 1 : ℕ) : ℝ) * (Real.log k.factorial + k * h₁) ≤
      2 ^ n * ((n : ℝ) ^ 2 + n * h₁) :=
    mul_le_mul f5 (add_le_add f2 b2Impl) (add_nonneg hLogEqLogNatCastNonneg_2 (mul_nonneg hk0Impl hh₁)) (by linarith)
  have b4Impl : (R : ℝ) ^ k * (Real.log (n.choose k) + Real.log k.factorial + k * h₁) ≤
      (R : ℝ) ^ n * (n + (n : ℝ) ^ 2 + n * h₁) :=
    mul_le_mul valueEqZero_24 (add_le_add (add_le_add f1 f2) b2Impl)
      (add_nonneg (add_nonneg hLogEqLogNatCastNonneg_3 hLogEqLogNatCastNonneg_2) (mul_nonneg hk0Impl hh₁)) (by linarith)
  have pointSubmoduleLePow : (k : ℝ) * ((R : ℝ) ^ n * (Real.log n.factorial + n * h₁)) ≤
      n * ((R : ℝ) ^ n * ((n : ℝ) ^ 2 + n * h₁)) :=
    mul_le_mul pairIdentity_2 (mul_le_mul_of_nonneg_left (add_le_add f3Impl le_rfl) (by linarith))
      (mul_nonneg (by linarith) (add_nonneg hLogEqLogNatCastNonneg_8 (mul_nonneg ha0 hh₁))) ha0
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 := ⟨_, rfl⟩
  have key : ∀ x y z : ℝ, 0 ≤ x → x ≤ (R : ℝ) ^ n + 1 → 0 ≤ y → y ≤ 2 ^ n → 0 ≤ z →
      z ≤ ((n : ℝ) + 1) ^ 3 → x * y * z ≤ P := fun x y z hx hxr hy hytImpl hz hza => by
    rw [hP]
    exact mul_le_mul (mul_le_mul hxr hytImpl hy (by linarith)) hza hz (by positivity)
  have z1Impl : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by nlinarith
  have z2Impl : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 3 := by nlinarith
  have powMemAddSubmonoid : (n : ℝ) ^ 3 ≤ ((n : ℝ) + 1) ^ 3 := pow_le_pow_left₀ ha0 (by linarith) 3
  have m1 := key 1 1 n zero_le_one (by linarith) zero_le_one ht1Impl ha0 z1Impl
  have prodEqMul := key 1 1 ((n : ℝ) ^ 2) zero_le_one (by linarith) zero_le_one ht1Impl (by positivity) z2Impl
  have maxLeMaxRightMap := key 1 1 ((n : ℝ) ^ 3) zero_le_one (by linarith) zero_le_one ht1Impl (by positivity) powMemAddSubmonoid
  have modelInProof := key 1 (2 ^ n) n zero_le_one (by linarith) (by linarith) le_rfl ha0 z1Impl
  have sizeInProof := key 1 (2 ^ n) ((n : ℝ) ^ 2) zero_le_one (by linarith) (by linarith) le_rfl
    (by positivity) z2Impl
  have modelInProof_3 := key ((R : ℝ) ^ n) 1 n (by linarith) (by linarith) zero_le_one ht1Impl ha0 z1Impl
  have lieInProof_5 := key ((R : ℝ) ^ n) 1 ((n : ℝ) ^ 2) (by linarith) (by linarith) zero_le_one ht1Impl
    (by positivity) z2Impl
  have modelInProof_4 := key ((R : ℝ) ^ n) 1 ((n : ℝ) ^ 3) (by linarith) (by linarith) zero_le_one ht1Impl
    (by positivity) powMemAddSubmonoid
  have hm1 := mul_le_mul_of_nonneg_right m1 hh₁
  have hltInProof_2 := mul_le_mul_of_nonneg_right modelInProof hh₁
  have realInProof_44 := mul_le_mul_of_nonneg_right modelInProof_3 hh₁
  have hPowEqPowLtPowLeft := mul_le_mul_of_nonneg_right lieInProof_5 hh₁
  have hgoal : 16 * ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 * (1 + h₁) =
      16 * P * (1 + h₁) := by
    rw [hP]
    ring
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have houseInProof_7 : 0 ≤ P * h₁ := mul_nonneg hP0 hh₁
  rw [hgoal]
  linarith [hP0, houseInProof_7, hm1, hltInProof_2, realInProof_44, hPowEqPowLtPowLeft, m1, prodEqMul, maxLeMaxRightMap, modelInProof, sizeInProof, modelInProof_3, lieInProof_5, modelInProof_4, b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow, f4]

end ExplicitBounds.SubspaceTheorem.CastLEProdNonnegTheory
