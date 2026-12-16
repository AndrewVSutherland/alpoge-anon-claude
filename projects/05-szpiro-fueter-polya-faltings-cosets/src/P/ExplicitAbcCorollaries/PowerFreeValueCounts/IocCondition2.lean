module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.MinDiscrCondition

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
open Polynomial

private lemma sumLeCard_17 {s : Finset ℕ} {Z : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hs : s.card ≤ Z)
    (hsZ : ∀ d ∈ s, d ≤ Z) : ∑ d ∈ s, (d : ℝ) ^ ε ≤ (Z : ℝ) ^ (1 + ε) := by
  calc ∑ d ∈ s, (d : ℝ) ^ ε ≤ s.card • (Z : ℝ) ^ ε :=
        Finset.sum_le_card_nsmul _ _ _ fun d hd =>
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hsZ d hd) hε
    _ ≤ (Z : ℝ) * (Z : ℝ) ^ ε := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
    _ = (Z : ℝ) ^ (1 + ε) := by
        rw [Real.rpow_add' (Nat.cast_nonneg _) (by linarith), Real.rpow_one]

private lemma powBoundInProof_787 {X : ℝ} (hX : 1 ≤ X) {z : ℝ} (hz : z ≤ 0) :
    (⌊X ^ (1 / 4 : ℝ)⌋₊ : ℝ) ^ z ≤ 2 ^ (-z) * X ^ (z / 4) := by
  have coefficientNormInProof : 1 ≤ X ^ (1 / 4 : ℝ) := Real.one_le_rpow hX (by norm_num)
  have hHahnSeriesIdentity : (1 : ℝ) ≤ ⌊X ^ (1 / 4 : ℝ)⌋₊ := by exact_mod_cast Nat.le_floor (by simpa using coefficientNormInProof)
  have hlt := Nat.lt_floor_add_one (X ^ (1 / 4 : ℝ))
  calc (⌊X ^ (1 / 4 : ℝ)⌋₊ : ℝ) ^ z ≤ (X ^ (1 / 4 : ℝ) / 2) ^ z :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hz
    _ = 2 ^ (-z) * X ^ (z / 4) := by
        rw [Real.div_rpow (by linarith) (by norm_num), ← Real.rpow_mul (by linarith),
          Real.rpow_neg (by norm_num), show 1 / 4 * z = z / 4 by ring, div_eq_mul_inv, mul_comm]

private lemma powBoundInProof_452 {X a b : ℝ} (hX : 1 ≤ X) (h : 1 + a ≤ b) : X * X ^ a ≤ X ^ b := by
  calc X * X ^ a = X ^ (1 + a) := by rw [Real.rpow_add (by linarith), Real.rpow_one]
    _ ≤ X ^ b := Real.rpow_le_rpow_of_exponent_le hX h

theorem iocCondition_4 : ∀ (hT : IccArithmeticFunctionCondition_2) (hL : IccEvalCondition) (hS : IccArithmeticFunctionCondition)
    (hP : IccEvalCorollariesCondition) (hK : CastRingHomSeparableCondition_40) (hV : NatDegreeCoeffCondition_11) (hD : SquarefreeIccCondition)
    (hW : IocCondition_3), MinDiscrCondition := by
  intro hT hL hS hP hR hV hD hW f H k N Cb hf hr hH hk hN hUnivGtGood X
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (N : ℝ) := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / 100 := ⟨_, rfl⟩
  have hNDistinct : (8 : ℝ) ≤ N := by exact_mod_cast hN
  have hValueNonneg_21 : 0 < η := by rw [hη]; positivity
  have hOneBound_22 : η ≤ 1 / 8 := by rw [hη]; exact one_div_le_one_div_of_le (by norm_num) hNDistinct
  have hε0 : 0 < ε := by rw [hε]; norm_num
  have hMulEqDivDiv : 1 / ((100 : ℕ) : ℝ) = ε := by rw [hε]; norm_num
  obtain ⟨K, hLogIdentity_4⟩ : ∃ K : ℝ, K = ((minDiscr_2 f.natDegree H k * arithmeticExplicitInequalities_3 f.natDegree 100 : ℕ) : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨K₂, hMinDiscrNatDegree⟩ : ∃ K₂ : ℝ, K₂ = ((minDiscr_2 f.natDegree H 2 * arithmeticExplicitInequalities_3 f.natDegree 100 : ℕ) : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨A, hAEqAdd⟩ : ∃ A : ℝ, A = (arithmeticExplicitInequalities_15 f.natDegree H N : ℝ) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hLogIdentity_4 ▸ Nat.cast_nonneg _
  have hCastNonnegIdentity_19 : 0 ≤ K₂ := hMinDiscrNatDegree ▸ Nat.cast_nonneg _
  have hA0Impl : 0 ≤ A := hAEqAdd ▸ Nat.cast_nonneg _
  have hK : ∀ d : ℕ, Squarefree d → (rootCountMod f (d ^ k) : ℝ) ≤ K * (d : ℝ) ^ ε := by
    rw [hLogIdentity_4, hε]
    exact hR f H k hf hr hH (by omega)
  have hK₂ : ∀ d : ℕ, Squarefree d → (rootCountMod f (d ^ 2) : ℝ) ≤ K₂ * (d : ℝ) ^ ε := by
    rw [hMinDiscrNatDegree, hε]
    exact hR f H 2 hf hr hH (by norm_num)
  have hC' : ∀ Y : ℕ, 1 ≤ Y → |powerFreeDensity f k - ∑ d ∈ Finset.Icc 1 Y,
      (ArithmeticFunction.moebius d : ℝ) * rootCountMod f (d ^ k) / (d : ℝ) ^ k| ≤ 2 * K * (Y : ℝ) ^ (1 + ε - k) := by
    rw [hLogIdentity_4, ← hMulEqDivDiv]
    exact hD f k _ 100 hk (by norm_num) fun d hd => by rw [hMulEqDivDiv, ← hLogIdentity_4]; exact hK d hd
  have hCwImpl : ∀ Y Z : ℕ, 1 ≤ Y →
      ∑ d ∈ Finset.Ioc Y Z, (d : ℝ) ^ (-(2 - ε)) ≤ 2 * (Y : ℝ) ^ (1 - (2 - ε)) := by
    simpa only [Nat.cast_ofNat] using hW 2 (2 - ε) (by norm_num) (by rw [hε]; norm_num)
  have hA : ∀ m : ℕ, 1 ≤ m → m ≤ X → f.eval ((m : ℕ) : ℤ) ≠ 0 →
      (2 : ℝ) ^ (f.eval ((m : ℕ) : ℤ)).natAbs.primeFactors.card ≤ A * (X : ℝ) ^ (η / 4) := by
    intro m hm realInProof_58 h0
    rw [hAEqAdd, show η / 4 = 1 / (4 * (N : ℝ)) by rw [hη]; ring]
    exact hV f H N hr (by omega) hH m X hm realInProof_58 h0
  have hCB : ∀ X : ℕ, (heightOneSpectrumValuation_4 f X : ℝ) ≤ Cb * (X : ℝ) ^ (1 - η) := by
    rw [hη]
    exact hUnivGtGood
  have hexpImpl : (1 : ℝ) - 1 / ((2 * N : ℕ) : ℝ) = 1 - η / 2 := by
    rw [hη]
    push_cast
    ring
  rw [hexpImpl]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 ^ (-(ε - 1)) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hc2Impl : c ≤ 2 := by
    rw [hc]
    calc (2 : ℝ) ^ (-(ε - 1)) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hε]; norm_num)
      _ = 2 := Real.rpow_one 2
  obtain ⟨algebraMapInProof, hAlgebraMapLeT⟩ : ∃ algebraMapInProof : ℝ, algebraMapInProof = (Cb : ℝ) + K₂ * 2 * c + K₂ := ⟨_, rfl⟩
  have coeffInProof_52 : (f.natDegree : ℝ) + A * algebraMapInProof + K + 2 * K * c ≤ (minDiscr_3 f.natDegree H k N Cb : ℝ) := by
    have e : (minDiscr_3 f.natDegree H k N Cb : ℝ) = f.natDegree + A * (Cb + 5 * K₂) + 5 * K := by
      rw [hAEqAdd, hLogIdentity_4, hMinDiscrNatDegree]
      unfold minDiscr_3
      push_cast
      ring
    have h1 : A * algebraMapInProof ≤ A * (Cb + 5 * K₂) := mul_le_mul_of_nonneg_left (by rw [hAlgebraMapLeT]; nlinarith) hA0Impl
    rw [e]
    nlinarith
  clear hLogIdentity_4 hMinDiscrNatDegree hAEqAdd hR hV hD hW hUnivGtGood
  have hXe : (0 : ℝ) ≤ (X : ℝ) ^ (1 - η / 2) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right coeffInProof_52 hXe)
  clear coeffInProof_52
  rcases Nat.eq_zero_or_pos X with rfl | hX1
  · have h0 : (0 : ℝ) ^ (1 - η / 2) = 0 := Real.zero_rpow (by linarith)
    simp [powerFreeCount, h0]
  have rEqZero : f ≠ 0 := by
    rintro rfl
    simp at hr
  have hk2Impl : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hx0 : (0 : ℝ) < X := by linarith
  have hupImpl : ∀ a b : ℝ, a ≤ b → (X : ℝ) ^ a ≤ (X : ℝ) ^ b := fun a b h => Real.rpow_le_rpow_of_exponent_le hx1 h
  set Y : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
  have hStarIdentity_2 : (Y : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hHahnSeriesIdentity : 1 ≤ Y := Nat.le_floor (by simpa using Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 1 / 4))
  have hSquarefree : (1 : ℝ) ≤ Y := by exact_mod_cast hHahnSeriesIdentity
  have hPowEqBy_198 : (Y : ℝ) ^ (ε - 1) ≤ c * (X : ℝ) ^ ((ε - 1) / 4) := by
    rw [hc]
    exact powBoundInProof_787 hx1 (by linarith)
  have hPowEqPowPos : (Y : ℝ) ^ (1 + ε) ≤ (X : ℝ) ^ (1 / 4 * (1 + ε)) := by
    rw [Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow (by positivity) hStarIdentity_2 (by linarith)
  set S₁ := ∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * iccEval f (d ^ k) X
  set P := ∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * rootCountMod f (d ^ k) / (d : ℝ) ^ k
  have hsplit : |(powerFreeCount f k X : ℝ) - powerFreeDensity f k * X| ≤
      |(powerFreeCount f k X : ℝ) - S₁| + |S₁ - X * P| + X * |powerFreeDensity f k - P| := by
    have e : (powerFreeCount f k X : ℝ) - powerFreeDensity f k * X =
        ((powerFreeCount f k X : ℝ) - S₁) + (S₁ - X * P) + (X : ℝ) * (P - powerFreeDensity f k) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) X), abs_sub_comm P]
  have h1 := hT f k Y X (by omega) rEqZero
  have h2 := hS f k Y X (by omega)
  have h3 := hC' Y hHahnSeriesIdentity
  have h4 := hL f k Y X hk hHahnSeriesIdentity
  have hzeroImpl : (Y : ℝ) * f.natDegree ≤ f.natDegree * (X : ℝ) ^ (1 - η / 2) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hStarIdentity_2.trans (hupImpl _ _ (by linarith))) (Nat.cast_nonneg _)
  have hrem : ∑ d ∈ Finset.Icc 1 Y with Squarefree d, (rootCountMod f (d ^ k) : ℝ) ≤ K * (X : ℝ) ^ (1 - η / 2) := by
    calc ∑ d ∈ Finset.Icc 1 Y with Squarefree d, (rootCountMod f (d ^ k) : ℝ)
          ≤ ∑ d ∈ Finset.Icc 1 Y with Squarefree d, K * (d : ℝ) ^ ε :=
          Finset.sum_le_sum fun d hd => hK d (Finset.mem_filter.mp hd).2
      _ = K * ∑ d ∈ Finset.Icc 1 Y with Squarefree d, (d : ℝ) ^ ε := by rw [Finset.mul_sum]
      _ ≤ K * (Y : ℝ) ^ (1 + ε) := by
          refine mul_le_mul_of_nonneg_left (sumLeCard_17 hε0.le ?_ fun d hd => ?_) hK0
          · exact (Finset.card_filter_le _ _).trans (by simp)
          · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
      _ ≤ K * (X : ℝ) ^ (1 - η / 2) :=
          mul_le_mul_of_nonneg_left (hPowEqPowPos.trans (hupImpl _ _ (by linarith))) hK0
  have htail : (X : ℝ) * |powerFreeDensity f k - P| ≤ 2 * K * c * (X : ℝ) ^ (1 - η / 2) := by
    have hValuationEqBy_4 : (Y : ℝ) ^ (1 + ε - k) ≤ (Y : ℝ) ^ (ε - 1) := Real.rpow_le_rpow_of_exponent_le hSquarefree (by linarith)
    calc (X : ℝ) * |powerFreeDensity f k - P| ≤ X * (2 * K * (c * (X : ℝ) ^ ((ε - 1) / 4))) := by
          refine mul_le_mul_of_nonneg_left (h3.trans ?_) hx0.le
          exact mul_le_mul_of_nonneg_left (hValuationEqBy_4.trans hPowEqBy_198) (by positivity)
      _ = 2 * K * c * (X * (X : ℝ) ^ ((ε - 1) / 4)) := by ring
      _ ≤ 2 * K * c * (X : ℝ) ^ (1 - η / 2) :=
          mul_le_mul_of_nonneg_left (powBoundInProof_452 hx1 (by linarith)) (by positivity)
  have hdivImpl : ∀ e ∈ {e ∈ Finset.Ioc Y (Y * Nat.sqrt X) | Squarefree e},
      (iccEval f (e ^ 2) X : ℝ) ≤ X * K₂ * (e : ℝ) ^ (-(2 - ε)) + K₂ * (e : ℝ) ^ ε := by
    intro e he
    rw [Finset.mem_filter, Finset.mem_Ioc] at he
    have he0 : (0 : ℝ) < e := by exact_mod_cast (show 0 < e by omega)
    have hρ := hK₂ e he.2
    have hpc := (abs_le.mp (hP f (e ^ 2) X (Nat.one_le_pow _ _ (by omega)))).2
    have hq : (X : ℝ) * rootCountMod f (e ^ 2) / ((e ^ 2 : ℕ) : ℝ) ≤ X * K₂ * (e : ℝ) ^ (-(2 - ε)) := by
      calc (X : ℝ) * rootCountMod f (e ^ 2) / ((e ^ 2 : ℕ) : ℝ) ≤ X * (K₂ * (e : ℝ) ^ ε) / ((e ^ 2 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hρ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
        _ = X * K₂ * ((e : ℝ) ^ ε / (e : ℝ) ^ 2) := by push_cast; ring
        _ = X * K₂ * (e : ℝ) ^ (-(2 - ε)) := by
            rw [show -(2 - ε) = ε - 2 by ring, Real.rpow_sub he0, Real.rpow_two]
    linarith
  have hTensorProductEqAlgebraMap : ((Y * Nat.sqrt X : ℕ) : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) := by
    have hs : (Nat.sqrt X : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
      Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_eq_rpow _).le
    calc ((Y * Nat.sqrt X : ℕ) : ℝ) = Y * (Nat.sqrt X : ℝ) := by push_cast; ring
      _ ≤ (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul hStarIdentity_2 hs (by positivity) (by positivity)
      _ = (X : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
  have hF1Impl : ∑ e ∈ Finset.Ioc Y (Y * Nat.sqrt X) with Squarefree e, (e : ℝ) ^ (-(2 - ε)) ≤
      2 * (c * (X : ℝ) ^ ((ε - 1) / 4)) := by
    calc _ ≤ ∑ e ∈ Finset.Ioc Y (Y * Nat.sqrt X), (e : ℝ) ^ (-(2 - ε)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ 2 * (Y : ℝ) ^ (1 - (2 - ε)) := hCwImpl Y _ hHahnSeriesIdentity
      _ ≤ 2 * (c * (X : ℝ) ^ ((ε - 1) / 4)) := by
          rw [show 1 - (2 - ε) = ε - 1 by ring]
          exact mul_le_mul_of_nonneg_left hPowEqBy_198 (by norm_num)
  have hMap_2 : ∑ e ∈ Finset.Ioc Y (Y * Nat.sqrt X) with Squarefree e, (e : ℝ) ^ ε ≤
      (X : ℝ) ^ (3 / 4 * (1 + ε)) := by
    refine (sumLeCard_17 (Z := Y * Nat.sqrt X) hε0.le ?_ fun e he => ?_).trans ?_
    · exact (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
    · exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).2
    · rw [Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow (by positivity) hTensorProductEqAlgebraMap (by linarith)
  have hsdImpl := Finset.sum_le_sum hdivImpl
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsdImpl
  have hb : (heightOneSpectrumValuation_4 f X : ℝ) ≤ Cb * (X : ℝ) ^ (1 - 3 * η / 4) :=
    (hCB X).trans (mul_le_mul_of_nonneg_left (hupImpl _ _ (by linarith)) (Nat.cast_nonneg _))
  have hA1 : (X : ℝ) * K₂ * ∑ e ∈ Finset.Ioc Y (Y * Nat.sqrt X) with Squarefree e, (e : ℝ) ^ (-(2 - ε)) ≤
      K₂ * 2 * c * (X : ℝ) ^ (1 - 3 * η / 4) := by
    calc _ ≤ (X : ℝ) * K₂ * (2 * (c * (X : ℝ) ^ ((ε - 1) / 4))) :=
          mul_le_mul_of_nonneg_left hF1Impl (by positivity)
      _ = K₂ * 2 * c * ((X : ℝ) * (X : ℝ) ^ ((ε - 1) / 4)) := by ring
      _ ≤ K₂ * 2 * c * (X : ℝ) ^ (1 - 3 * η / 4) :=
          mul_le_mul_of_nonneg_left (powBoundInProof_452 hx1 (by linarith)) (by positivity)
  have hA2 : K₂ * ∑ e ∈ Finset.Ioc Y (Y * Nat.sqrt X) with Squarefree e, (e : ℝ) ^ ε ≤
      K₂ * (X : ℝ) ^ (1 - 3 * η / 4) :=
    mul_le_mul_of_nonneg_left (hMap_2.trans (hupImpl _ _ (by linarith))) hCastNonnegIdentity_19
  open scoped Classical in
  set s := {m ∈ Finset.Icc 1 X | f.eval ((m : ℕ) : ℤ) ≠ 0 ∧
    ∃ d : ℕ, Y < d ∧ Squarefree d ∧ (d : ℤ) ^ k ∣ f.eval ((m : ℕ) : ℤ)} with hs
  have h4Impl := (Nat.cast_le (α := ℝ)).mpr h4
  push_cast at h4Impl
  have hcard : (s.card : ℝ) ≤ algebraMapInProof * (X : ℝ) ^ (1 - 3 * η / 4) := by
    have e : algebraMapInProof * (X : ℝ) ^ (1 - 3 * η / 4) = Cb * (X : ℝ) ^ (1 - 3 * η / 4) +
        K₂ * 2 * c * (X : ℝ) ^ (1 - 3 * η / 4) + K₂ * (X : ℝ) ^ (1 - 3 * η / 4) := by rw [hAlgebraMapLeT]; ring
    linarith
  have hLEqLog : ∑ m ∈ s, (2 : ℝ) ^ (f.eval ((m : ℕ) : ℤ)).natAbs.primeFactors.card ≤
      A * algebraMapInProof * (X : ℝ) ^ (1 - η / 2) := by
    calc _ ≤ s.card • (A * (X : ℝ) ^ (η / 4)) := by
          refine Finset.sum_le_card_nsmul _ _ _ fun m hm => ?_
          rw [hs, Finset.mem_filter, Finset.mem_Icc] at hm
          exact hA m hm.1.1 hm.1.2 hm.2.1
      _ = s.card * (A * (X : ℝ) ^ (η / 4)) := nsmul_eq_mul _ _
      _ ≤ algebraMapInProof * (X : ℝ) ^ (1 - 3 * η / 4) * (A * (X : ℝ) ^ (η / 4)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = A * algebraMapInProof * (X : ℝ) ^ (1 - η / 2) := by
          rw [show (1 : ℝ) - η / 2 = (1 - 3 * η / 4) + η / 4 by ring, Real.rpow_add hx0]
          ring
  have e : ((f.natDegree : ℝ) + A * algebraMapInProof + K + 2 * K * c) * (X : ℝ) ^ (1 - η / 2) =
      f.natDegree * (X : ℝ) ^ (1 - η / 2) + A * algebraMapInProof * (X : ℝ) ^ (1 - η / 2) + K * (X : ℝ) ^ (1 - η / 2) +
        2 * K * c * (X : ℝ) ^ (1 - η / 2) := by ring
  linarith

end Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
