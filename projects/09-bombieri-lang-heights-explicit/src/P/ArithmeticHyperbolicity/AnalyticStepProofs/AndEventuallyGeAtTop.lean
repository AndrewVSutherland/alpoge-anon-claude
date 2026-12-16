import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace Arithmetic.Hyperbolic

private lemma detIdentityNonneg_3 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ detIdentity v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma detIdentityLeCard_2 {ι : Type} [Fintype ι] (v : ι → ℂ) :
    detIdentity v ≤ Fintype.card ι * ‖v‖ ^ 2 := by
  unfold detIdentity
  calc ∑ k, ‖v k‖ ^ 2 ≤ ∑ _k : ι, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v k) 2
    _ = Fintype.card ι * ‖v‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma normLeDetIdentity {ι : Type} [Fintype ι] (v : ι → ℂ) : ‖v‖ ^ 2 ≤ detIdentity v := by
  have hle : ‖v‖ ≤ Real.sqrt (detIdentity v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun k => ?_
    rw [← Real.sqrt_sq (norm_nonneg (v k))]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k => ‖v k‖ ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ k))
  calc ‖v‖ ^ 2 ≤ Real.sqrt (detIdentity v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = detIdentity v := Real.sq_sqrt (detIdentityNonneg_3 v)

private lemma detIdentityLeCard_7 {ι : Type} [Fintype ι] (u v : ι → ℂ) (hvImpl : 1 ≤ ‖v‖)
    (huv : ‖v - u‖ ≤ 1 / 2) : detIdentity u ≤ 9 / 4 * Fintype.card ι * detIdentity v := by
  have hu : ‖u‖ ≤ 3 / 2 * ‖v‖ := by
    have := norm_sub_norm_le u v
    rw [norm_sub_rev] at this
    linarith
  have hcard : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  calc detIdentity u ≤ Fintype.card ι * ‖u‖ ^ 2 := detIdentityLeCard_2 u
    _ ≤ Fintype.card ι * (3 / 2 * ‖v‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) hcard
    _ = 9 / 4 * Fintype.card ι * ‖v‖ ^ 2 := by ring
    _ ≤ 9 / 4 * Fintype.card ι * detIdentity v :=
        mul_le_mul_of_nonneg_left (normLeDetIdentity v) (by positivity)

private lemma detIdentityBound_12 {n : ℕ} {ξ y : Space n} (h : dist ξ y < 1) :
    detIdentity ξ ≤ 2 * detIdentity y + 2 * n := by
  have hk : ∀ k, ‖ξ k‖ ^ 2 ≤ 2 * ‖y k‖ ^ 2 + 2 := by
    intro k
    have h1 : ‖ξ k - y k‖ < 1 :=
      calc ‖ξ k - y k‖ = ‖(ξ - y) k‖ := rfl
        _ ≤ ‖ξ - y‖ := norm_le_pi_norm _ k
        _ < 1 := by rwa [← dist_eq_norm]
    have h2 : ‖ξ k‖ ≤ ‖y k‖ + 1 := by
      have := norm_sub_norm_le (ξ k) (y k)
      linarith
    have h3 : ‖ξ k‖ ^ 2 ≤ (‖y k‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg (‖y k‖ - 1)]
  unfold detIdentity
  calc ∑ k, ‖ξ k‖ ^ 2 ≤ ∑ k, (2 * ‖y k‖ ^ 2 + 2) := Finset.sum_le_sum fun k _ => hk k
    _ = 2 * ∑ k, ‖y k‖ ^ 2 + 2 * n := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private lemma matrixIdentityEqOne_3 {n N e : ℕ} (Z : UniformlyEncardCondition n)
    (X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ)) (hX : X 0 = Polynomial.C (Z.metricStrictBound ^ e))
    {p : Space n × ℂ} (hp : p ∈ Z.pts) : Z.matrixIdentity_3 X e p 0 = 1 := by
  simp only [UniformlyEncardCondition.matrixIdentity_3, derivationInProof_2, hX]
  rw [Polynomial.eval₂_C, map_pow]
  exact div_self (pow_ne_zero _ hp.2)

private lemma oneLeDetIdentity_3 {n N e : ℕ} (Z : UniformlyEncardCondition n)
    (X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ)) (hX : X 0 = Polynomial.C (Z.metricStrictBound ^ e))
    {p : Space n × ℂ} (hp : p ∈ Z.pts) : 1 ≤ ‖Z.matrixIdentity_3 X e p‖ ∧ 1 ≤ detIdentity (Z.matrixIdentity_3 X e p) := by
  have h0 := norm_le_pi_norm (Z.matrixIdentity_3 X e p) 0
  rw [matrixIdentityEqOne_3 Z X hX hp, norm_one] at h0
  refine ⟨h0, ?_⟩
  calc (1 : ℝ) = 1 ^ 2 := (one_pow 2).symm
    _ ≤ ‖Z.matrixIdentity_3 X e p‖ ^ 2 := pow_le_pow_left₀ zero_le_one h0 2
    _ ≤ detIdentity (Z.matrixIdentity_3 X e p) := normLeDetIdentity _

private lemma oneLeCompletionIdentity {n : ℕ} (a : ℕ) (Z : UniformlyEncardCondition n) {ξ y : Space n} {c : ℝ} (hc : 0 < c)
    (hy : MvPolynomial.eval y Z.metricStrictBound ≠ 0)
    (hd : ‖MvPolynomial.eval y Z.metricStrictBound‖ ≤ 2 * ‖MvPolynomial.eval ξ Z.metricStrictBound‖)
    (hn : 2 + detIdentity ξ ≤ c * (2 + detIdentity y)) :
    1 ≤ Z.completionIdentity a ξ * (2 * c ^ a * (2 + detIdentity y) ^ a / ‖MvPolynomial.eval y Z.metricStrictBound‖) ^ a := by
  unfold UniformlyEncardCondition.completionIdentity
  rw [← mul_pow]
  apply one_le_pow₀
  have hδ : 0 < ‖MvPolynomial.eval y Z.metricStrictBound‖ := norm_pos_iff.2 hy
  have aevalInProof_89 : 0 < 2 + detIdentity ξ := by linarith [detIdentityNonneg_3 ξ]
  have hDy : 0 < 2 + detIdentity y := by linarith [detIdentityNonneg_3 y]
  rw [div_mul_div_comm, le_div_iff₀ (mul_pos (pow_pos aevalInProof_89 a) hδ), one_mul]
  calc (2 + detIdentity ξ) ^ a * ‖MvPolynomial.eval y Z.metricStrictBound‖
      ≤ (c * (2 + detIdentity y)) ^ a * (2 * ‖MvPolynomial.eval ξ Z.metricStrictBound‖) :=
        mul_le_mul (pow_le_pow_left₀ aevalInProof_89.le hn a) hd hδ.le (pow_nonneg (by positivity) a)
    _ = ‖MvPolynomial.eval ξ Z.metricStrictBound‖ * (2 * c ^ a * (2 + detIdentity y) ^ a) := by rw [mul_pow]; ring

private lemma expBound_85 {w A x y : ℝ} {i j : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hw : w ≤ A + j * Real.log x - i * Real.log y) : Real.exp w ≤ Real.exp A * x ^ j / y ^ i := by
  calc Real.exp w ≤ Real.exp (A + j * Real.log x - i * Real.log y) := Real.exp_le_exp.2 hw
    _ = Real.exp A * x ^ j / y ^ i := by
        rw [Real.exp_sub, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hx,
          Real.exp_log hy]

private lemma normLeMul_14 (reflInProof_11 : SpaceIsOpenCondition) {n : ℕ} {y : Space n} {r K : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K) {f : Space n → ℂ} (hf : DifferentiableOn ℂ f (ball y r))
    {g w : Space n → ℝ} {B : NNReal} (hB : eNNRealLeMetric (ball y r) (fun ξ => g ξ * ‖f ξ‖ ^ 2) w ≤ B)
    (hptImpl : ∀ ξ ∈ ball y r, ‖f ξ‖ ^ 2 ≤ K * (g ξ * ‖f ξ‖ ^ 2 * Real.exp (-w ξ))) :
    ‖f y‖ ^ 2 * (r ^ 2 * Real.pi) ^ n ≤ K * B := by
  have algebraMapInProof_147 := ((reflInProof_11 n (ball y r) isOpen_ball).1 f hf).2 y r hr subset_rfl
  have hvol : volume (ball y r) = ENNReal.ofReal ((r ^ 2 * Real.pi) ^ n) := by
    rw [volume_pi_ball y hr]
    simp only [Complex.volume_ball, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow hr.le, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  have hint : ∫⁻ z in ball y r, ENNReal.ofReal (‖f z‖ ^ 2) ≤ ENNReal.ofReal K * B := by
    calc ∫⁻ z in ball y r, ENNReal.ofReal (‖f z‖ ^ 2)
        ≤ ∫⁻ z in ball y r, ENNReal.ofReal K * ENNReal.ofReal (g z * ‖f z‖ ^ 2 * Real.exp (-w z)) := by
          refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
          rw [← ENNReal.ofReal_mul hK]
          exact ENNReal.ofReal_le_ofReal (hptImpl z hz)
      _ = ENNReal.ofReal K * eNNRealLeMetric (ball y r) (fun ξ => g ξ * ‖f ξ‖ ^ 2) w := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          rfl
      _ ≤ ENNReal.ofReal K * B := by gcongr
  have h1 := algebraMapInProof_147.trans hint
  rw [hvol, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul hK, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK B.coe_nonneg)] at h1
  exact h1

private lemma powBoundInProof_1757 {n a b i j : ℕ} {δ D S ρ c C r H K B eA : ℝ}
    (hδ : 0 < δ) (hD : 0 < D) (hDS : D ≤ 2 * S) (hρ : 0 < ρ) (hB : 0 ≤ B)
    (hr : r = (δ / D ^ b) ^ b) (hNormLeD : δ ≤ D ^ b)
    (hK : K = eA * (c * S) ^ j * (C / ρ) ^ i * (2 * c ^ a * D ^ a / δ) ^ a)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (germInProof_15 : 0 ≤ eA)
    (hmainImpl : H * (r ^ 2 * Real.pi) ^ n ≤ K * B) :
    (δ ^ (n * b + a)) ^ 2 * H * ρ ^ i ≤ B * eA * c ^ j * C ^ i * (2 * c ^ a) ^ a *
      2 ^ (a ^ 2 + 2 * n * b ^ 2 + a * b) / Real.pi ^ n * S ^ (j + (a ^ 2 + 2 * n * b ^ 2 + a * b)) := by
  have hS : 0 < S := by linarith
  have hQ : 0 < (r ^ 2 * Real.pi) ^ n := by
    rw [hr]; exact pow_pos (mul_pos (pow_pos (pow_pos (div_pos hδ (pow_pos hD b)) b) 2) Real.pi_pos) n
  have realInProof_55 : H ≤ K * B / (r ^ 2 * Real.pi) ^ n := (le_div_iff₀ hQ).2 hmainImpl
  have hidImpl : (δ ^ (n * b + a)) ^ 2 * (K * B / (r ^ 2 * Real.pi) ^ n) * ρ ^ i =
      B * eA * c ^ j * C ^ i * (2 * c ^ a) ^ a / Real.pi ^ n * S ^ j *
        (δ ^ a * D ^ (a ^ 2 + 2 * n * b ^ 2)) := by
    have integrableInProof_22 : ρ ^ i ≠ 0 := pow_ne_zero _ hρ.ne'
    have hAddStrictBound_2 : δ ^ a ≠ 0 := pow_ne_zero _ hδ.ne'
    have hDb : D ^ (b * b * 2 * n) ≠ 0 := pow_ne_zero _ hD.ne'
    have hπ : Real.pi ^ n ≠ 0 := pow_ne_zero _ Real.pi_pos.ne'
    rw [hK, hr]
    simp only [div_pow, ← pow_mul, mul_pow]
    rw [show δ ^ ((n * b + a) * 2) = δ ^ (b * 2 * n) * δ ^ a * δ ^ a by ring,
      show D ^ (a ^ 2 + 2 * n * b ^ 2) = D ^ (a * a) * D ^ (b * b * 2 * n) by ring]
    have hvImpl : δ ^ (b * 2 * n) ≠ 0 := pow_ne_zero _ hδ.ne'
    generalize δ ^ a = u at *
    generalize δ ^ (b * 2 * n) = v at *
    generalize D ^ (b * b * 2 * n) = R at *
    generalize ρ ^ i = s at *
    generalize Real.pi ^ n = q at *
    field_simp
  have hT : 0 ≤ B * eA * c ^ j * C ^ i * (2 * c ^ a) ^ a / Real.pi ^ n * S ^ j :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hB germInProof_15) (pow_nonneg hc j))
      (pow_nonneg hC i)) (pow_nonneg (mul_nonneg zero_le_two (pow_nonneg hc a)) a))
      (pow_nonneg Real.pi_pos.le n)) (pow_nonneg hS.le j)
  have hbound : δ ^ a * D ^ (a ^ 2 + 2 * n * b ^ 2) ≤ (2 * S) ^ (a ^ 2 + 2 * n * b ^ 2 + a * b) :=
    calc δ ^ a * D ^ (a ^ 2 + 2 * n * b ^ 2) ≤ (D ^ b) ^ a * D ^ (a ^ 2 + 2 * n * b ^ 2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le hNormLeD a) (pow_nonneg hD.le _)
      _ = D ^ (a ^ 2 + 2 * n * b ^ 2 + a * b) := by ring
      _ ≤ (2 * S) ^ (a ^ 2 + 2 * n * b ^ 2 + a * b) := pow_le_pow_left₀ hD.le hDS _
  calc (δ ^ (n * b + a)) ^ 2 * H * ρ ^ i
      ≤ (δ ^ (n * b + a)) ^ 2 * (K * B / (r ^ 2 * Real.pi) ^ n) * ρ ^ i :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left realInProof_55 (sq_nonneg _)) (pow_nonneg hρ.le i)
    _ = B * eA * c ^ j * C ^ i * (2 * c ^ a) ^ a / Real.pi ^ n * S ^ j *
        (δ ^ a * D ^ (a ^ 2 + 2 * n * b ^ 2)) := hidImpl
    _ ≤ B * eA * c ^ j * C ^ i * (2 * c ^ a) ^ a / Real.pi ^ n * S ^ j *
        (2 * S) ^ (a ^ 2 + 2 * n * b ^ 2 + a * b) := mul_le_mul_of_nonneg_left hbound hT
    _ = _ := by ring

theorem andEventuallyGeAtTop : ArithmeticHyperbolicCondition_15 := by
  intro reflInProof_11 depInProof_133 n N e a Z X hX
  obtain ⟨b, hb, hb1⟩ := ((depInProof_133 n (N + 1) e Z X).2.2.and (eventually_ge_atTop 1)).exists
  refine ⟨n * b + a, a ^ 2 + 2 * n * b ^ 2 + a * b, fun h w i j A hh ⟨B, hB⟩ hw => ?_⟩
  have hc0 : (0 : ℝ) < 2 * n + 2 := by positivity
  have hC0Impl : (0 : ℝ) ≤ 9 / 4 * (N + 1) := by positivity
  refine ⟨B * Real.exp A * (2 * n + 2) ^ j * (9 / 4 * (N + 1)) ^ i * (2 * (2 * n + 2) ^ a) ^ a *
    2 ^ (a ^ 2 + 2 * n * b ^ 2 + a * b) / Real.pi ^ n, fun p hp => ?_⟩
  obtain ⟨hHball_25, -, t, hU, htp, hball⟩ := hb p hp
  have hδ : 0 < ‖MvPolynomial.eval p.1 Z.metricStrictBound‖ := norm_pos_iff.2 hp.2
  have hnp := detIdentityNonneg_3 p.1
  have hD : (0 : ℝ) < 2 + detIdentity p.1 := by linarith
  obtain ⟨hLeTransIdentity_4, hρ⟩ := oneLeDetIdentity_3 Z X hX hp
  have hCompletionIdentityEqUnfold : 0 < Z.completionIdentity b p.1 := by unfold UniformlyEncardCondition.completionIdentity; exact pow_pos (div_pos hδ (pow_pos hD b)) b
  set K := Real.exp A * ((2 * n + 2) * (1 + detIdentity p.1)) ^ j * (9 / 4 * (N + 1) / detIdentity (Z.matrixIdentity_3 X e p)) ^ i *
    (2 * (2 * n + 2) ^ a * (2 + detIdentity p.1) ^ a / ‖MvPolynomial.eval p.1 Z.metricStrictBound‖) ^ a with hK
  have hByIdentity_281 : 0 ≤ K := by
    refine mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos A).le
      (pow_nonneg (mul_nonneg hc0.le (by linarith)) j)) (pow_nonneg (div_nonneg hC0Impl (by linarith)) i))
      (pow_nonneg (div_nonneg (mul_nonneg (by positivity) (pow_nonneg hD.le a)) hδ.le) a)
  have hptImpl : ∀ ξ ∈ ball p.1 (Z.completionIdentity b p.1), ‖h (ξ, t ξ)‖ ^ 2 ≤
      K * (Z.completionIdentity a ξ * ‖h (ξ, t ξ)‖ ^ 2 * Real.exp (-w (ξ, t ξ))) := by
    intro ξ hξ
    obtain ⟨hFderivIdentity_2, logHeightLeNum⟩ := hball ξ hξ
    have hq : (ξ, t ξ) ∈ Z.pts := hU.2.2 ξ hξ
    have hLtOfLtOfLeIdentity_8 := detIdentityBound_12 (lt_of_lt_of_le (mem_ball.1 hξ) hHball_25)
    have hPowNonneg_7 := detIdentityNonneg_3 ξ
    have hnn : (0 : ℝ) ≤ n * detIdentity p.1 := mul_nonneg (Nat.cast_nonneg n) hnp
    obtain ⟨hPowNonneg_10, hAevalIdentity_64⟩ := oneLeDetIdentity_3 Z X hX hq
    have hcmp : detIdentity (Z.matrixIdentity_3 X e p) ≤ 9 / 4 * (N + 1) * detIdentity (Z.matrixIdentity_3 X e (ξ, t ξ)) := by
      have := detIdentityLeCard_7 (Z.matrixIdentity_3 X e p) (Z.matrixIdentity_3 X e (ξ, t ξ)) hPowNonneg_10 logHeightLeNum
      rwa [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at this
    have hinv : (detIdentity (Z.matrixIdentity_3 X e (ξ, t ξ)))⁻¹ ≤ 9 / 4 * (N + 1) / detIdentity (Z.matrixIdentity_3 X e p) := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    have hx : 1 + detIdentity ξ ≤ (2 * n + 2) * (1 + detIdentity p.1) := by nlinarith
    have hexpImpl : Real.exp (w (ξ, t ξ)) ≤ Real.exp A * ((2 * n + 2) * (1 + detIdentity p.1)) ^ j *
        (9 / 4 * (N + 1) / detIdentity (Z.matrixIdentity_3 X e p)) ^ i :=
      calc Real.exp (w (ξ, t ξ)) ≤ Real.exp A * (1 + detIdentity ξ) ^ j / detIdentity (Z.matrixIdentity_3 X e (ξ, t ξ)) ^ i :=
            expBound_85 (by linarith) (by linarith) (hw _ hq)
        _ = Real.exp A * (1 + detIdentity ξ) ^ j * (detIdentity (Z.matrixIdentity_3 X e (ξ, t ξ)))⁻¹ ^ i := by
            rw [inv_pow, div_eq_mul_inv]
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hx j)
              (Real.exp_pos A).le) (pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) hinv i)
              (pow_nonneg (inv_nonneg.2 (by linarith)) i)
              (mul_nonneg (Real.exp_pos A).le (pow_nonneg (mul_nonneg hc0.le (by linarith)) j))
    have hPowNonneg_5 := oneLeCompletionIdentity a Z hc0 hp.2 hFderivIdentity_2 (by nlinarith)
    have h1 : 1 ≤ (Real.exp A * ((2 * n + 2) * (1 + detIdentity p.1)) ^ j *
        (9 / 4 * (N + 1) / detIdentity (Z.matrixIdentity_3 X e p)) ^ i) * Real.exp (-w (ξ, t ξ)) :=
      calc (1 : ℝ) = Real.exp (w (ξ, t ξ)) * Real.exp (-w (ξ, t ξ)) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_right hexpImpl (Real.exp_pos _).le
    have hreImpl : K * (Z.completionIdentity a ξ * ‖h (ξ, t ξ)‖ ^ 2 * Real.exp (-w (ξ, t ξ))) =
        ‖h (ξ, t ξ)‖ ^ 2 * (((Real.exp A * ((2 * n + 2) * (1 + detIdentity p.1)) ^ j *
          (9 / 4 * (N + 1) / detIdentity (Z.matrixIdentity_3 X e p)) ^ i) * Real.exp (-w (ξ, t ξ))) *
          (Z.completionIdentity a ξ * (2 * (2 * n + 2) ^ a * (2 + detIdentity p.1) ^ a /
            ‖MvPolynomial.eval p.1 Z.metricStrictBound‖) ^ a)) := by
      rw [hK]; ring
    rw [hreImpl]
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_mul_of_one_le_of_one_le h1 hPowNonneg_5)
  have key := normLeMul_14 reflInProof_11 hCompletionIdentityEqUnfold hByIdentity_281 (hh _ _ hU) (hB _ _ hU) hptImpl
  have hpeq : (p.1, t p.1) = p := by rw [htp]
  rw [hpeq] at key
  have hNormLeD : ‖MvPolynomial.eval p.1 Z.metricStrictBound‖ ≤ (2 + detIdentity p.1) ^ b := by
    have h' : (‖MvPolynomial.eval p.1 Z.metricStrictBound‖ / (2 + detIdentity p.1) ^ b) ^ b ≤ 1 := hHball_25
    rwa [pow_le_one_iff_of_nonneg (div_nonneg hδ.le (pow_nonneg hD.le b)) (by omega),
      div_le_one (pow_pos hD b)] at h'
  rw [norm_mul, norm_pow, mul_pow]
  exact powBoundInProof_1757 hδ hD (by linarith) (by linarith) B.coe_nonneg rfl hNormLeD hK
    hc0.le hC0Impl (Real.exp_pos A).le key

end Arithmetic.Hyperbolic
