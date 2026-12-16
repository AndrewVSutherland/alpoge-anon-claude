module
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableCondition
public import P.EffectiveHeightBounds.WittVectorHeights.ToAlgebra

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField Height Module Polynomial

private lemma logHeightIdentity_8 {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x] = logHeight₁ x := by
  rw [logHeight₁_eq_logHeight, logHeight_swap]

private lemma logHeightEqFinrank {K F : Type} [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] (z : K) :
    logHeight₁ (algebraMap K F z) = finrank K F * logHeight₁ z := by
  have periodPair : (fun i => algebraMap K F (![z, 1] i)) = ![algebraMap K F z, 1] := by
    funext i
    fin_cases i <;> simp
  rw [logHeight₁_eq_log_mulHeight₁, logHeight₁_eq_log_mulHeight₁, mulHeight₁_eq_mulHeight,
    mulHeight₁_eq_mulHeight, ← periodPair, Arithmetic.Roth.Subspace.heightIdentity, Real.log_pow]

private lemma logLeHeight {K : Type} [Field K] [NumberField K] {x : K}
    (hx : x ≠ 0) : Real.log |(Algebra.norm ℚ x : ℝ)| ≤ logHeight₁ x := by
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm, NumberField.logHeight₁_eq,
    Real.log_prod (fun w _ => pow_ne_zero _ ((_root_.map_ne_zero _).mpr hx))]
  have hfin : 0 ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v x) :=
    finsum_nonneg fun _ => Real.posLog_nonneg
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun w _ => ?_) hfin
  rw [Real.log_pow, Real.posLog_apply]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)

private lemma logHeightEqLog {m : ℤ} (hm : m ≠ 0) :
    logHeight₁ (m : ℚ) = Real.log |(m : ℝ)| := by
  rw [Rat.logHeight₁_eq_log_max]
  have h1 : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm
  simp only [Rat.num_intCast, Rat.den_intCast, max_eq_left h1]
  rw [Nat.cast_natAbs, Int.cast_abs]

private lemma logHeightLeFinrank_22 {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight₁ (Algebra.norm ℚ x) ≤ (2 * finrank ℚ K + 1) * logHeight₁ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [logHeight₁_zero]
  obtain ⟨n, hn, hnle, hint⟩ := exists_nat_le_mulHeight₁ x
  have : NeZero n := ⟨hn⟩
  set N := finrank ℚ K
  set q := Algebra.norm ℚ x with rangePolynomial_2
  have hq : q ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  let hEqInProof_58 : 𝓞 K := ⟨(n : K) * x, hint⟩
  set m := Algebra.norm ℤ hEqInProof_58
  have hm : (m : ℚ) = (n : ℚ) ^ N * q := by
    have h1 : ((Algebra.norm ℤ hEqInProof_58 : ℤ) : ℚ) = Algebra.norm ℚ ((n : K) * x) :=
      Algebra.coe_norm_int hEqInProof_58
    rw [h1, map_mul, show (n : K) = algebraMap ℚ K (n : ℚ) by simp, Algebra.norm_algebraMap]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hm
    exact hq ((mul_eq_zero.mp hm.symm).resolve_left (pow_ne_zero _ (by exact_mod_cast hn)))
  have hsplit : q = ((n : ℚ) ^ N)⁻¹ * (m : ℚ) := by
    rw [hm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast hn)), one_mul]
  have hMultiplicityEqBy : |(m : ℝ)| = (n : ℝ) ^ N * |(q : ℝ)| := by
    have : (m : ℝ) = (n : ℝ) ^ N * (q : ℝ) := by exact_mod_cast hm
    rw [this, abs_mul, abs_of_pos (pow_pos hnpos _)]
  have hMulLeM : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have logInProof_153 : Real.log |(m : ℝ)| = N * Real.log n + Real.log |(q : ℝ)| := by
    rw [hMultiplicityEqBy, Real.log_mul (pow_ne_zero _ hnpos.ne') (abs_ne_zero.mpr hMulLeM), Real.log_pow]
  have hLogLeAdd_2 : Real.log n ≤ logHeight₁ x :=
    Real.log_le_log hnpos hnle
  have hq' : Real.log |(q : ℝ)| ≤ logHeight₁ x := logLeHeight hx
  have h0 : 0 ≤ logHeight₁ x := zero_le_logHeight₁ x
  calc logHeight₁ q ≤ logHeight₁ (((n : ℚ) ^ N)⁻¹) + logHeight₁ (m : ℚ) := by
        rw [hsplit]; exact logHeight₁_mul_le _ _
    _ = N * Real.log n + (N * Real.log n + Real.log |(q : ℝ)|) := by
        rw [logHeight₁_inv, logHeight₁_pow, Rat.logHeight₁_natCast, logHeightEqLog hm0, logInProof_153]
    _ ≤ (2 * N + 1) * logHeight₁ x := by
        have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left hLogLeAdd_2 hN]

private def logInProof_82 (d : ℕ) (C : ℝ) : ℝ :=
  (d + 1) * (d * (C + Real.log (d + 1)) + d) + d * Real.log (d + 1)

private lemma logHeightLeFinrank_9 {K : Type} [Field K] [NumberField K] {d : ℕ}
    (hd : finrank ℚ K ≤ d) {C : ℝ} (hC : 0 ≤ C) (θ : K)
    (hcoeff : ∀ k, logHeight₁ ((minpoly ℚ θ).coeff k) ≤ C * (logHeight₁ θ + 1)) :
    logHeight₁ (aeval θ (derivative (minpoly ℚ θ))) ≤
      logInProof_82 d C * (logHeight₁ θ + 1) := by
  set p := minpoly ℚ θ
  set h := logHeight₁ θ
  have h0 : 0 ≤ h := zero_le_logHeight₁ θ
  have hdegImpl : p.natDegree ≤ d := (minpoly.natDegree_le θ).trans hd
  have coeffInProof_54 : p.derivative.natDegree ≤ d := (natDegree_derivative_le p).trans (by omega)
  set s := Finset.range (p.derivative.natDegree + 1)
  have hs : s.card ≤ d + 1 := by simp only [s, Finset.card_range]; omega
  have hs1 : 1 ≤ s.card := by simp [s]
  have logInProof_152 : 0 ≤ Real.log ((d : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
  have logInProof_155 : Real.log s.card ≤ Real.log ((d : ℝ) + 1) :=
    Real.log_le_log (by exact_mod_cast hs1) (by exact_mod_cast hs)
  have hdR : (finrank ℚ K : ℝ) ≤ d := by exact_mod_cast hd
  have htermImpl : ∀ k ∈ s, logHeight₁ (p.derivative.coeff k • θ ^ k) ≤
      (d * (C + Real.log (d + 1)) + d) * (h + 1) := by
    intro k hk
    have hk' : k ≤ d := by simp only [s, Finset.mem_range] at hk; omega
    have hValueEqZero_15 : (k : ℝ) ≤ d := by exact_mod_cast hk'
    have hc : logHeight₁ (p.derivative.coeff k) ≤ C * (h + 1) + Real.log (d + 1) := by
      rw [coeff_derivative]
      have hnatImpl : logHeight₁ ((k : ℚ) + 1) = Real.log ((k : ℝ) + 1) := by
        have := Rat.logHeight₁_natCast (k + 1)
        push_cast at this
        exact this
      calc logHeight₁ (p.coeff (k + 1) * ((k : ℚ) + 1))
          ≤ logHeight₁ (p.coeff (k + 1)) + logHeight₁ ((k : ℚ) + 1) := logHeight₁_mul_le _ _
        _ ≤ C * (h + 1) + Real.log (d + 1) := by
          rw [hnatImpl]
          gcongr
          exact hcoeff _
    have hc0 : 0 ≤ logHeight₁ (p.derivative.coeff k) := zero_le_logHeight₁ _
    rw [Algebra.smul_def]
    calc logHeight₁ (algebraMap ℚ K (p.derivative.coeff k) * θ ^ k)
        ≤ logHeight₁ (algebraMap ℚ K (p.derivative.coeff k)) + logHeight₁ (θ ^ k) :=
          logHeight₁_mul_le _ _
      _ = finrank ℚ K * logHeight₁ (p.derivative.coeff k) + k * h := by
          rw [logHeightEqFinrank, logHeight₁_pow]
      _ ≤ d * (C * (h + 1) + Real.log (d + 1)) + d * h := by
          gcongr
      _ ≤ (d * (C + Real.log (d + 1)) + d) * (h + 1) := by
          have hd0Impl : (0 : ℝ) ≤ d := d.cast_nonneg
          nlinarith [mul_nonneg hd0Impl logInProof_152, mul_nonneg (mul_nonneg hd0Impl logInProof_152) h0]
  have hsum : ∑ k ∈ s, logHeight₁ (p.derivative.coeff k • θ ^ k) ≤
      s.card * ((d * (C + Real.log (d + 1)) + d) * (h + 1)) := by
    have := Finset.sum_le_card_nsmul s _ _ htermImpl
    simpa [nsmul_eq_mul] using this
  have hB0 : 0 ≤ (d * (C + Real.log (d + 1)) + d) * (h + 1) := by positivity
  calc logHeight₁ (aeval θ p.derivative)
      = logHeight₁ (∑ k ∈ s, p.derivative.coeff k • θ ^ k) := by rw [aeval_eq_sum_range]
    _ ≤ totalWeight K * Real.log s.card + ∑ k ∈ s, logHeight₁ (p.derivative.coeff k • θ ^ k) :=
        logHeight₁_sum_le _ _
    _ ≤ d * Real.log (d + 1) + (d + 1) * ((d * (C + Real.log (d + 1)) + d) * (h + 1)) := by
        rw [totalWeight_eq_finrank]
        gcongr
        exact hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hB0)
    _ ≤ logInProof_82 d C * (h + 1) := by
        unfold logInProof_82
        have hd0Impl : (0 : ℝ) ≤ d := d.cast_nonneg
        nlinarith [mul_nonneg (mul_nonneg hd0Impl logInProof_152) h0]

private lemma logHeightLeFinrank_17 {F : Type} [Field F] [NumberField F] {x : F} {Q : ℝ}
    (hx : logHeight ![(1 : F), x] / finrank ℚ F ≤ Q) : logHeight₁ x ≤ finrank ℚ F * Q := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [logHeightIdentity_8, div_le_iff₀ hF] at hx
  linarith

private lemma finrankBound_35 (L L' : Type) [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] :
    finrank ℚ L ≤ finrank ℚ L' ∧ finrank L L' ≤ finrank ℚ L' := by
  have : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have hFinrankEqFinrankPos_5 : 0 < finrank ℚ L := Module.finrank_pos
  have hCompletionIdentityEqUnfold : 0 < finrank L L' := Module.finrank_pos
  rw [← Module.finrank_mul_finrank ℚ L L']
  exact ⟨Nat.le_mul_of_pos_right _ hCompletionIdentityEqUnfold, Nat.le_mul_of_pos_left _ hFinrankEqFinrankPos_5⟩

private lemma finrankLeMul {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {d : ℕ} (hd : finrank ℚ L' ≤ d) {Q : ℝ} (hQ : 0 ≤ Q) {x : L}
    (hx : logHeight ![(1 : L), x] / finrank ℚ L ≤ Q) :
    (finrank L L' : ℝ) * logHeight₁ x ≤ d * Q := by
  have hFinrankIdentity_33 : (finrank ℚ L : ℝ) * finrank L L' = finrank ℚ L' := by
    exact_mod_cast Module.finrank_mul_finrank ℚ L L'
  have hdR : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast hd
  calc (finrank L L' : ℝ) * logHeight₁ x ≤ finrank L L' * (finrank ℚ L * Q) := by
        gcongr; exact logHeightLeFinrank_17 hx
    _ = finrank ℚ L' * Q := by rw [← hFinrankIdentity_33]; ring
    _ ≤ d * Q := by gcongr

private lemma logHeightDistinct_2 {𝒞 : Cone} {L L' : Type} [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra L L'] {g a d : ℕ} {C Q : ℝ} (hd : finrank ℚ L' ≤ d)
    (hQ : 0 ≤ Q) (E : PadicValNatData 𝒞 L L') {t : 𝒞.θ → L} {y : 𝒞.η → L'} (hE : E.IntermediateFieldAdjoinCondition_7 g t y)
    (intermediateFieldAdjoin_53 : logHeight ![(1 : L), E.polynomialMvPolynomial] / finrank ℚ L ≤ Q)
    (hG : logHeight ![(1 : L'), E.G] / finrank ℚ L' ≤ Q)
    (hcoeff : ∀ k, logHeight ![(1 : ℚ), (minpoly ℚ E.polynomialMvPolynomial).coeff k] ≤
      C * (logHeight ![(1 : L), E.polynomialMvPolynomial] + 1)) :
    E.normAlgebraMap_2 g a ≠ 0 ∧ logHeight₁ (E.normAlgebraMap_2 g a) ≤
      g * a * ((2 * d + 1) *
        (logInProof_82 d (max C 0) * d * (Q + 1) + d * Q)) := by
  set B := logInProof_82 d (max C 0)
  obtain ⟨algebraMapInProof_150, hrd⟩ := finrankBound_35 L L'
  have hB0 : 0 ≤ B := by
    have := le_max_right C 0
    have logInProof_152 : 0 ≤ Real.log ((d : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
    simp only [B, logInProof_82]
    positivity
  have hQExpansionIdentity_2 : ∀ k, logHeight₁ ((minpoly ℚ E.polynomialMvPolynomial).coeff k) ≤
      max C 0 * (logHeight₁ E.polynomialMvPolynomial + 1) := by
    intro k
    have h1 := hcoeff k
    rw [logHeightIdentity_8, logHeightIdentity_8] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by linarith [zero_le_logHeight₁ E.polynomialMvPolynomial]))
  have hc := logHeightLeFinrank_9 (algebraMapInProof_150.trans hd) (le_max_right _ _) E.polynomialMvPolynomial hQExpansionIdentity_2
  set c := aeval E.polynomialMvPolynomial (derivative (minpoly ℚ E.polynomialMvPolynomial)) with hCEqAdd
  have hc0 : c ≠ 0 := (Algebra.IsSeparable.isSeparable ℚ E.polynomialMvPolynomial).aeval_derivative_ne_zero
    (minpoly.aeval ℚ E.polynomialMvPolynomial)
  have hGenNeMulNeZero : algebraMap L L' c * E.G ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero _).mpr hc0) hE.2.2.2.1
  refine ⟨pow_ne_zero _ (Algebra.norm_ne_zero_iff.mpr hGenNeMulNeZero), ?_⟩
  unfold PadicValNatData.normAlgebraMap_2
  rw [← hCEqAdd, logHeight₁_pow]
  have hnorm := logHeightLeFinrank_22 (algebraMap L L' c * E.G)
  have hmul := logHeight₁_mul_le (algebraMap L L' c) E.G
  rw [logHeightEqFinrank] at hmul
  have hFinrankIdentity_33 : (finrank ℚ L : ℝ) * finrank L L' = finrank ℚ L' := by
    exact_mod_cast Module.finrank_mul_finrank ℚ L L'
  have hdR : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast hd
  have hFinrankIdentity_23 : (finrank L L' : ℝ) ≤ d := by exact_mod_cast hrd.trans hd
  have hPolynomialIdentity_8 := logHeightLeFinrank_17 intermediateFieldAdjoin_53
  have hrc : (finrank L L' : ℝ) * logHeight₁ c ≤ B * d * (Q + 1) := by
    calc (finrank L L' : ℝ) * logHeight₁ c
        ≤ finrank L L' * (B * (finrank ℚ L * Q + 1)) := by
          gcongr
          exact hc.trans (by gcongr)
      _ = B * (finrank ℚ L' * Q + finrank L L') := by rw [← hFinrankIdentity_33]; ring
      _ ≤ B * (d * Q + d) := by gcongr
      _ = B * d * (Q + 1) := by ring
  have differentiableAtInProof_33 : logHeight₁ E.G ≤ d * Q := (logHeightLeFinrank_17 hG).trans (by gcongr)
  have hinner : logHeight₁ (algebraMap L L' c * E.G) ≤ B * d * (Q + 1) + d * Q := by linarith
  have hIdealIdentity_12 : logHeight₁ (Algebra.norm ℚ (algebraMap L L' c * E.G)) ≤
      (2 * d + 1) * (B * d * (Q + 1) + d * Q) :=
    hnorm.trans (mul_le_mul (by linarith) hinner (zero_le_logHeight₁ _) (by positivity))
  push_cast
  exact mul_le_mul_of_nonneg_left hIdealIdentity_12 (by positivity)

private lemma normNeLogHeight {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {d : ℕ} (hd : finrank ℚ L' ≤ d) {Q : ℝ} (hQ : 0 ≤ Q) {x : L}
    (hx0 : x ≠ 0) (hx : logHeight ![(1 : L), x] / finrank ℚ L ≤ Q) :
    Algebra.norm ℚ (algebraMap L L' x) ≠ 0 ∧
      logHeight₁ (Algebra.norm ℚ (algebraMap L L' x)) ≤ (2 * d + 1) * (d * Q) := by
  refine ⟨Algebra.norm_ne_zero_iff.mpr ((_root_.map_ne_zero _).mpr hx0), ?_⟩
  have h1 := logHeightLeFinrank_22 (algebraMap L L' x)
  rw [logHeightEqFinrank] at h1
  have h3 := finrankLeMul hd hQ hx
  have hdR : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast hd
  exact h1.trans (mul_le_mul (by linarith) h3 (by positivity) (by positivity))

private lemma toNatBound {w : ℤ} {a e g k : ℕ} (hw : w = a * ((e : ℤ) - g * k) + 1) :
    (((-w).toNat : ℕ) : ℝ) ≤ a * (e + g * k) + 1 ∧ ((w.toNat : ℕ) : ℝ) ≤ a * (e + g * k) + 1 := by
  have h1 : (0 : ℤ) ≤ a * (g * k) := by positivity
  have h2 : (0 : ℤ) ≤ a * e := by positivity
  have hu : (((-w).toNat : ℕ) : ℤ) ≤ a * (e + g * k) + 1 := by
    rw [Int.toNat_eq_max]
    exact max_le (by rw [hw]; nlinarith) (by positivity)
  have hvImpl : ((w.toNat : ℕ) : ℤ) ≤ a * (e + g * k) + 1 := by
    rw [Int.toNat_eq_max]
    exact max_le (by rw [hw]; nlinarith) (by positivity)
  exact ⟨by exact_mod_cast hu, by exact_mod_cast hvImpl⟩

private lemma addBound_244 {a a' g e k d B Q T FrameCondition u v : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a')
    (hg : 0 ≤ g) (he : 0 ≤ e) (hk : 0 ≤ k) (hQ : 0 ≤ Q)
    (hT0Impl : 0 ≤ T) (hT : T ≤ (2 * d + 1) * (B * d + d) * (Q + 1)) (hFrameConditionNonneg : 0 ≤ FrameCondition)
    (hLbImpl : FrameCondition ≤ (2 * d + 1) * d * (Q + 1)) (hu : u ≤ a * (e + g * k) + 1)
    (hvImpl : v ≤ a * (e + g * k) + 1) :
    (a' * Q + g * a * T + u * FrameCondition) + (a' * Q + g * a * T + v * FrameCondition) ≤
      (2 + 2 * g * ((2 * d + 1) * (B * d + d)) + 2 * ((e + g * k + 1) * ((2 * d + 1) * d))) *
        ((a + a' + 1) * (Q + 1)) := by
  set S := a + a' + 1 with hS
  have hS0 : 0 ≤ S := by positivity
  have ht1Impl : a' * Q ≤ S * (Q + 1) :=
    mul_le_mul (by linarith) (by linarith) hQ hS0
  have ht2Impl : g * a * T ≤ g * ((2 * d + 1) * (B * d + d)) * (S * (Q + 1)) := by
    calc g * a * T ≤ g * S * ((2 * d + 1) * (B * d + d) * (Q + 1)) := by
          gcongr; linarith
      _ = _ := by ring
  have hW : a * (e + g * k) + 1 ≤ (e + g * k + 1) * S := by
    rw [hS]; nlinarith [mul_nonneg ha' (add_nonneg he (mul_nonneg hg hk))]
  have hu' : u ≤ (e + g * k + 1) * S := hu.trans hW
  have hv' : v ≤ (e + g * k + 1) * S := hvImpl.trans hW
  have hu0 : u * FrameCondition ≤ (e + g * k + 1) * S * ((2 * d + 1) * d * (Q + 1)) :=
    mul_le_mul hu' hLbImpl hFrameConditionNonneg (by positivity)
  have hv0Impl : v * FrameCondition ≤ (e + g * k + 1) * S * ((2 * d + 1) * d * (Q + 1)) :=
    mul_le_mul hv' hLbImpl hFrameConditionNonneg (by positivity)
  have : (2 + 2 * g * ((2 * d + 1) * (B * d + d)) + 2 * ((e + g * k + 1) * ((2 * d + 1) * d))) *
      (S * (Q + 1)) = 2 * (S * (Q + 1)) + 2 * (g * ((2 * d + 1) * (B * d + d)) * (S * (Q + 1))) +
      2 * ((e + g * k + 1) * S * ((2 * d + 1) * d * (Q + 1))) := by ring
  rw [this]
  linarith


private lemma logHeightDistinct_3 {𝒞 : Cone} {g e d : ℕ} {K C₀ subalgebraInProof_5 : ℝ} {a₀ : 𝒞.θ} {α : 𝒞.A}
    (carrierInProof_16 : ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d → ∀ θ : L,
      IntermediateField.adjoin ℚ {θ} = ⊤ →
      ∀ k, logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤ subalgebraInProof_5 * (logHeight ![(1 : L), θ] + 1))
    (a a' : ℕ) {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    {t : 𝒞.θ → L} {y : 𝒞.η → L'} {D subringMvPowerSeries : PadicValNatData 𝒞 L L'} {n boxSubmoduleZMod : ℤ}
    (hgood : 𝒞.FinrankIntermediateFieldCondition d K a₀ α t y) (hV : D.IntermediateFieldAdjoinCondition_7 g t y) (hadmissible : subringMvPowerSeries.IntermediateFieldAdjoinCondition_7 g t y)
    (intermediateFieldAdjoin_53 : logHeight ![(1 : L), D.polynomialMvPolynomial] / finrank ℚ L ≤ C₀ * (logHeightFinrank t + 1))
    (logHeightInProof_17 : logHeight ![(1 : L), subringMvPowerSeries.polynomialMvPolynomial] / finrank ℚ L ≤ C₀ * (logHeightFinrank t + 1))
    (hG : logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (logHeightFinrank t + 1))
    (hBallMembership_3 : logHeight ![(1 : L'), subringMvPowerSeries.G] / finrank ℚ L' ≤ C₀ * (logHeightFinrank t + 1))
    (hlam : logHeight ![(1 : L), subringMvPowerSeries.s / D.s] / finrank ℚ L ≤ C₀ * (logHeightFinrank t + 1))
    (hn : 0 < n) (hnS : 0 < boxSubmoduleZMod) (hLogLeAdd_2 : Real.log n ≤ C₀ * (logHeightFinrank t + 1))
    (hLogLeAdd_4 : Real.log boxSubmoduleZMod ≤ C₀ * (logHeightFinrank t + 1)) :
    normAlgebraMap D subringMvPowerSeries n boxSubmoduleZMod g e a a' ≠ 0 ∧
      logHeight₁ (normAlgebraMap D subringMvPowerSeries n boxSubmoduleZMod g e a a') ≤
        (2 + 2 * g * ((2 * d + 1) * (logInProof_82 d (max subalgebraInProof_5 0) * d + d)) +
          2 * ((e + g * 𝒞.k₁ + 1) * ((2 * d + 1) * d))) * (max C₀ 0 + 1) * (a + a' + 1) *
          (logHeightFinrank t + 1) := by
  have hd : finrank ℚ L' ≤ d := hgood.1
  have algebraMapInProof_150 : finrank ℚ L ≤ d := (finrankBound_35 L L').1.trans hd
  have hd0Impl : (0 : ℝ) ≤ d := d.cast_nonneg
  have hJImpl : 0 ≤ logHeightFinrank t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have hFinrankEqFinrankPos_8 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hAevalGtElim : 0 ≤ C₀ * (logHeightFinrank t + 1) := le_trans (div_nonneg (logHeight_nonneg _) hFinrankEqFinrankPos_8.le) intermediateFieldAdjoin_53
  obtain ⟨hP0, houseInProof_7⟩ := logHeightDistinct_2 (a := a) hd hAevalGtElim D hV intermediateFieldAdjoin_53 hG
    (carrierInProof_16 L algebraMapInProof_150 D.polynomialMvPolynomial hV.2.1)
  obtain ⟨hHadmissible_2, hHadmissible⟩ := logHeightDistinct_2 (a := a) hd hAevalGtElim subringMvPowerSeries hadmissible logHeightInProof_17 hBallMembership_3
    (carrierInProof_16 L algebraMapInProof_150 subringMvPowerSeries.polynomialMvPolynomial hadmissible.2.1)
  obtain ⟨hValueNonneg_23, hΛ⟩ := normNeLogHeight (L' := L') hd hAevalGtElim
    (div_ne_zero hadmissible.2.2.1 hV.2.2.1) hlam
  obtain ⟨hu, hvImpl⟩ := toNatBound (w := depthInProof_4 (𝒞 := 𝒞) g e a) (k := 𝒞.k₁) rfl
  have naturalInProof_40 : logHeight₁ (n : ℚ) ≤ C₀ * (logHeightFinrank t + 1) := by
    rw [logHeightEqLog hn.ne', abs_of_pos (by exact_mod_cast hn)]; exact hLogLeAdd_2
  have hLogHeightEqBy_7 : logHeight₁ (boxSubmoduleZMod : ℚ) ≤ C₀ * (logHeightFinrank t + 1) := by
    rw [logHeightEqLog hnS.ne', abs_of_pos (by exact_mod_cast hnS)]; exact hLogLeAdd_4
  generalize hB : logInProof_82 d (max subalgebraInProof_5 0) = B at houseInProof_7 hHadmissible ⊢
  have hB0 : 0 ≤ B := by
    rw [← hB]
    have := le_max_right subalgebraInProof_5 0
    have logInProof_152 : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith)
    unfold logInProof_82
    positivity
  generalize hQ : C₀ * (logHeightFinrank t + 1) = Q at hAevalGtElim houseInProof_7 hHadmissible hΛ naturalInProof_40 hLogHeightEqBy_7
  generalize hSubmodule_10 : Algebra.norm ℚ (algebraMap L L' (subringMvPowerSeries.s / D.s)) = Λ at hValueNonneg_23 hΛ
  have hAlgebraMapEqEval : normAlgebraMap D subringMvPowerSeries n boxSubmoduleZMod g e a a' =
      (n : ℚ) ^ a' * D.normAlgebraMap_2 g a * Λ ^ (-(depthInProof_4 (𝒞 := 𝒞) g e a)).toNat /
        ((boxSubmoduleZMod : ℚ) ^ a' * subringMvPowerSeries.normAlgebraMap_2 g a * Λ ^ (depthInProof_4 (𝒞 := 𝒞) g e a).toNat) := by
    rw [← hSubmodule_10]; rfl
  generalize D.normAlgebraMap_2 g a = P at hP0 houseInProof_7 hAlgebraMapEqEval
  generalize subringMvPowerSeries.normAlgebraMap_2 g a = submoduleInProof_10 at hHadmissible_2 hHadmissible hAlgebraMapEqEval
  generalize (-(depthInProof_4 (𝒞 := 𝒞) g e a)).toNat = u at hu hAlgebraMapEqEval
  generalize (depthInProof_4 (𝒞 := 𝒞) g e a).toNat = v at hvImpl hAlgebraMapEqEval
  rw [hAlgebraMapEqEval]
  have hn0Impl : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hNeDistinct_4 : (boxSubmoduleZMod : ℚ) ≠ 0 := by exact_mod_cast hnS.ne'
  refine ⟨div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn0Impl) hP0) (pow_ne_zero _ hValueNonneg_23))
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hNeDistinct_4) hHadmissible_2) (pow_ne_zero _ hValueNonneg_23)), ?_⟩
  set T : ℝ := (2 * d + 1) * (B * d * (Q + 1) + d * Q) with hT
  set FrameCondition : ℝ := (2 * d + 1) * (d * Q) with hLbImpl
  have nonnegativeLeMax : ∀ (m : ℤ) (R : ℚ) (j : ℕ), logHeight₁ (m : ℚ) ≤ Q → logHeight₁ R ≤ g * a * T →
      logHeight₁ ((m : ℚ) ^ a' * R * Λ ^ j) ≤ a' * Q + g * a * T + j * FrameCondition := by
    intro m R j hm hR
    calc logHeight₁ ((m : ℚ) ^ a' * R * Λ ^ j)
        ≤ logHeight₁ ((m : ℚ) ^ a' * R) + logHeight₁ (Λ ^ j) := logHeight₁_mul_le _ _
      _ ≤ logHeight₁ ((m : ℚ) ^ a') + logHeight₁ R + logHeight₁ (Λ ^ j) := by
          gcongr; exact logHeight₁_mul_le _ _
      _ = a' * logHeight₁ (m : ℚ) + logHeight₁ R + j * logHeight₁ Λ := by
          rw [logHeight₁_pow, logHeight₁_pow]
      _ ≤ a' * Q + g * a * T + j * FrameCondition := by gcongr
  have hnum := nonnegativeLeMax n P u naturalInProof_40 houseInProof_7
  have hden := nonnegativeLeMax boxSubmoduleZMod submoduleInProof_10 v hLogHeightEqBy_7 hHadmissible
  have hT0Impl : 0 ≤ T := by positivity
  have hEqInProof_35 : T ≤ (2 * d + 1) * (B * d + d) * (Q + 1) := by
    have h1 : (d : ℝ) * Q ≤ d * (Q + 1) := mul_le_mul_of_nonneg_left (by linarith) hd0Impl
    have : B * d * (Q + 1) + d * Q ≤ (B * d + d) * (Q + 1) := by
      calc B * d * (Q + 1) + d * Q ≤ B * d * (Q + 1) + d * (Q + 1) := by linarith only [h1]
        _ = _ := by ring
    calc T ≤ (2 * d + 1) * ((B * d + d) * (Q + 1)) := by rw [hT]; gcongr
      _ = _ := by ring
  have hFrameConditionEqBy : FrameCondition ≤ (2 * d + 1) * d * (Q + 1) := by
    calc FrameCondition ≤ (2 * d + 1) * (d * (Q + 1)) := by rw [hLbImpl]; gcongr; linarith
      _ = _ := by ring
  have harith := addBound_244 (a := a) (a' := a') (g := g) (e := e) (k := 𝒞.k₁) (d := d)
    (u := u) (v := v) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hAevalGtElim hT0Impl hEqInProof_35 (by positivity) hFrameConditionEqBy hu hvImpl
  have hQ1Impl : Q + 1 ≤ (max C₀ 0 + 1) * (logHeightFinrank t + 1) := by
    have : C₀ * (logHeightFinrank t + 1) ≤ max C₀ 0 * (logHeightFinrank t + 1) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    have hM1 : 1 ≤ logHeightFinrank t + 1 := by linarith
    rw [← hQ]
    linarith only [this, hM1]
  have hValueNonneg_22 : 0 ≤ 2 + 2 * (g : ℝ) * ((2 * d + 1) * (B * d + d)) +
      2 * ((e + g * 𝒞.k₁ + 1) * ((2 * d + 1) * d)) := by positivity
  rw [div_eq_mul_inv]
  calc _ ≤ logHeight₁ ((n : ℚ) ^ a' * P * Λ ^ u) +
        logHeight₁ (((boxSubmoduleZMod : ℚ) ^ a' * submoduleInProof_10 * Λ ^ v)⁻¹) := logHeight₁_mul_le _ _
    _ = logHeight₁ ((n : ℚ) ^ a' * P * Λ ^ u) + logHeight₁ ((boxSubmoduleZMod : ℚ) ^ a' * submoduleInProof_10 * Λ ^ v) := by
        rw [logHeight₁_inv]
    _ ≤ (a' * Q + g * a * T + u * FrameCondition) + (a' * Q + g * a * T + v * FrameCondition) := add_le_add hnum hden
    _ ≤ _ := harith
    _ ≤ _ := by
        have h2 : ((a : ℝ) + a' + 1) * (Q + 1) ≤
            (a + a' + 1) * ((max C₀ 0 + 1) * (logHeightFinrank t + 1)) :=
          mul_le_mul_of_nonneg_left hQ1Impl (by positivity)
        calc _ ≤ _ * ((a + a' + 1) * ((max C₀ 0 + 1) * (logHeightFinrank t + 1))) :=
              mul_le_mul_of_nonneg_left h2 hValueNonneg_22
          _ = _ := by ring

private def arithmeticAbelianHeights_268 (x : ℕ × ℕ) : ℕ :=
  (2 + 2 * x.1 * ((2 * x.1 + 1) *
    (((x.1 + 1) * (x.1 * (x.2 + x.1) + x.1) + x.1 * x.1) * x.1 + x.1)) +
    2 * ((x.1 + x.1 * x.1 + 1) * ((2 * x.1 + 1) * x.1))) * (x.1 + 1)

private lemma primrecInProof_68 : Primrec arithmeticAbelianHeights_268 := by
  unfold arithmeticAbelianHeights_268
  repeat' first
    | exact Primrec.fst
    | exact Primrec.snd
    | exact Primrec.const _
    | refine Primrec.nat_add.comp ?_ ?_
    | refine Primrec.nat_mul.comp ?_ ?_

private lemma logLeD (d : ℕ) : Real.log ((d : ℝ) + 1) ≤ d := by
  have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < d + 1)
  linarith

private lemma logBound_695 {g e d k C₀ N c : ℕ} (hg : g ≤ N) (he : e ≤ N)
    (hd : d ≤ N) (hk : k ≤ N) (hC₀ : C₀ ≤ N) :
    (2 + 2 * (g : ℝ) * ((2 * d + 1) * (logInProof_82 d (max (c : ℝ) 0) * d + d)) +
        2 * ((e + g * k + 1) * ((2 * d + 1) * d))) * (max (C₀ : ℝ) 0 + 1) ≤
      (arithmeticAbelianHeights_268 (N, c) : ℝ) := by
  have hMulBound_24 : (g : ℝ) ≤ N := by exact_mod_cast hg
  have heR : (e : ℝ) ≤ N := by exact_mod_cast he
  have hdR : (d : ℝ) ≤ N := by exact_mod_cast hd
  have hValueEqZero_15 : (k : ℝ) ≤ N := by exact_mod_cast hk
  have hLogHeight_7 : (C₀ : ℝ) ≤ N := by exact_mod_cast hC₀
  have hLogNonneg : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith [d.cast_nonneg (α := ℝ)])
  have differentiableOnEqExp : Real.log ((d : ℝ) + 1) ≤ N := (logLeD d).trans hdR
  have hB : logInProof_82 d (max (c : ℝ) 0) ≤
      ((N : ℝ) + 1) * (N * (c + N) + N) + N * N := by
    rw [max_eq_left (Nat.cast_nonneg c)]
    unfold logInProof_82
    gcongr
  have hB0 : 0 ≤ logInProof_82 d (max (c : ℝ) 0) := by
    rw [max_eq_left (Nat.cast_nonneg c)]
    unfold logInProof_82
    positivity
  rw [max_eq_left (Nat.cast_nonneg C₀)]
  unfold arithmeticAbelianHeights_268
  push_cast
  gcongr

theorem primrecToComp_3 : ComputableConditionCondition_20 := by
  rintro ⟨F, hFc, hF⟩
  refine ⟨fun N => arithmeticAbelianHeights_268 (N, F N),
    primrecInProof_68.to_comp.comp (Computable.id.pair hFc), ?_⟩
  intro 𝒞 N g e d K C₀ a₀ α hsize hg he hd hK hC₀ a a' L L' _ _ _ _ _ t y D subringMvPowerSeries n boxSubmoduleZMod hgood hV hadmissible
    intermediateFieldAdjoin_53 logHeightInProof_17 hG hBallMembership_3 hlam hn hnS hLogLeAdd_2 hLogLeAdd_4
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hk, -⟩ := hsize
  have carrierInProof_16 : ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d → ∀ θ : L,
      IntermediateField.adjoin ℚ {θ} = ⊤ → ∀ k, logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤
        (F N : ℝ) * (logHeight ![(1 : L), θ] + 1) := by
    intro L _ _ algebraMapInProof_150 θ hθ
    exact (hF N d hd L algebraMapInProof_150 θ hθ).1
  obtain ⟨h0, hle⟩ := logHeightDistinct_3 (e := e) carrierInProof_16 a a' hgood hV hadmissible intermediateFieldAdjoin_53 logHeightInProof_17 hG hBallMembership_3 hlam hn hnS
    hLogLeAdd_2 hLogLeAdd_4
  refine ⟨h0, hle.trans ?_⟩
  have hJImpl : 0 ≤ logHeightFinrank t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have hκ := logBound_695 (c := F N) hg he hd hk hC₀
  have ha : (0 : ℝ) ≤ a + a' + 1 := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ ha) (by linarith)

end Arithmetic.AbelianHeights
