import P.EffectiveHeightBounds.LinearRecurrences.RangeSupFactorial
import P.EffectiveHeightBounds.LinearRecurrences.ExpLeEval
import P.EffectiveHeightBounds.LinearRecurrences.HeightIdentity2
import P.EffectiveHeightBounds.SkolemAndPositivity.HcoeffHlead
import P.EffectiveHeightBounds.LinearRecurrences.ConsInfinitePlace

namespace Arithmetic.Roth.Positivity

open Arithmetic.Roth.Subspace Polynomial

theorem evalInProof_29 {K : Type} [Field K] {k B : ℕ} (P : K[X])
    (hdegImpl : P.natDegree ≤ k) (hP : ∀ j, IsIntegralCondition ((B : ℝ) + 1) (P.coeff j)) (m : ℕ) :
    IsIntegralCondition ((k + 1) * ((B : ℝ) + 1) * ((m : ℝ) + 1) ^ k) (P.eval (m : K)) := by
  have hsum : P.eval (m : K) = ∑ j ∈ Finset.range (k + 1), P.coeff j * (m : K) ^ j :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdegImpl) _
  refine ⟨?_, fun σ => ?_⟩
  · rw [hsum]
    exact IsIntegral.sum _ fun j _ => (hP j).1.mul ((isIntegral_natCast m).pow j)
  · rw [hsum, map_sum]
    refine (norm_sum_le _ _).trans ?_
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have htermImpl : ∀ j ∈ Finset.range (k + 1),
        ‖σ (P.coeff j * (m : K) ^ j)‖ ≤ ((B : ℝ) + 1) * ((m : ℝ) + 1) ^ k := by
      intro j hj
      rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
      have h2 : (m : ℝ) ^ j ≤ ((m : ℝ) + 1) ^ k :=
        (pow_le_pow_left₀ hm0 (by linarith) j).trans
          (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      exact mul_le_mul ((hP j).2 σ) h2 (by positivity) (by positivity)
    refine (Finset.sum_le_sum htermImpl).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring

theorem finrankLeNorm_5 {K : Type} [Field K] [NumberField K]
    (σ : K →+* ℂ) {X : ℝ} {x : K} (hX : 1 ≤ X) (hx : IsIntegralCondition X x) (hx0 : x ≠ 0) :
    (X ^ Module.finrank ℚ K)⁻¹ ≤ ‖σ x‖ := by
  have hL := consInfinitePlace K σ x hx0
  have hH : formHeight ![x] ≤ Real.log X :=
    oneBoundNormEmbeddingEq K 1 X ![x] hX fun j => by fin_cases j; simpa using hx
  refine le_trans ?_ hL
  rw [← Real.exp_log (by positivity : (0 : ℝ) < X ^ Module.finrank ℚ K), ← Real.exp_neg,
    Real.log_pow]
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)))

theorem powLtExp {c K₀ E G m : ℕ} (hG : 0 < G)
    (hm : 4 * G * (K₀ * c * (4 * G) ^ E * E.factorial) + 1 ≤ m) :
    (K₀ : ℝ) * c * ((m : ℝ) + 1) ^ E < Real.exp (m / (2 * G)) := by
  have hG' : (0 : ℝ) < G := by exact_mod_cast hG
  set M : ℝ := (K₀ : ℝ) * c * (4 * G) ^ E * E.factorial with hMdefImpl
  have hM0Impl : 0 ≤ M := by positivity
  have hMultiplicityEqBy : 4 * G * M + 1 ≤ (m : ℝ) := by
    rw [hMdefImpl]
    exact_mod_cast hm
  have hx : 0 ≤ ((m : ℝ) + 1) / (4 * G) := by positivity
  have hpowImpl := Real.pow_div_factorial_le_exp _ hx E
  rw [div_pow, div_div, div_le_iff₀ (by positivity)] at hpowImpl
  have h1 : (K₀ : ℝ) * c * ((m : ℝ) + 1) ^ E ≤ M * Real.exp (((m : ℝ) + 1) / (4 * G)) := by
    have h0 : (0 : ℝ) ≤ (K₀ : ℝ) * c := by positivity
    calc (K₀ : ℝ) * c * ((m : ℝ) + 1) ^ E
        ≤ (K₀ : ℝ) * c * (Real.exp (((m : ℝ) + 1) / (4 * G)) * ((4 * G) ^ E * E.factorial)) :=
          mul_le_mul_of_nonneg_left hpowImpl h0
      _ = M * Real.exp (((m : ℝ) + 1) / (4 * G)) := by rw [hMdefImpl]; ring
  have h2 : M < Real.exp (((m : ℝ) - 1) / (4 * G)) := by
    have h3 : M ≤ ((m : ℝ) - 1) / (4 * G) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith [Real.add_one_le_exp (((m : ℝ) - 1) / (4 * G))]
  have h4 : Real.exp ((m : ℝ) / (2 * G)) =
      Real.exp (((m : ℝ) - 1) / (4 * G)) * Real.exp (((m : ℝ) + 1) / (4 * G)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [h4]
  exact h1.trans_lt (mul_lt_mul_of_pos_right h2 (Real.exp_pos _))

theorem addBound_557 {d k B : ℕ} (hd : d ≤ k.factorial) :
    arithmeticRoth_25 d (B + 1) ≤ factorialInProof_144 k B := by
  unfold factorialInProof_144 arithmeticRoth_25
  exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hd))

theorem valuePos_202 (k B : ℕ) : 0 < factorialInProof_144 k B := by
  unfold factorialInProof_144 arithmeticRoth_25
  positivity

theorem univStrictBound_2 {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : ComputableCondition_9 A) (hC : ComputableCondition_8 C) {K : Type} [Field K] [NumberField K]
    (σ : K →+* ℂ) (τ : K →+* K) (hστ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x)) {k B n : ℕ}
    (α : Fin n → K) (P : Fin n → K[X]) (hnk : n ≤ k) (hFinrankLeFactorial : Module.finrank ℚ K ≤ k.factorial)
    (hα : ArithmeticRothCondition α) (hP0 : ∀ i, P i ≠ 0) (hdegImpl : ∀ i, (P i).natDegree ≤ k)
    (realInProof_99 : ∀ i, IsIntegralCondition ((B : ℝ) + 1) (α i))
    (logHeightInProof_8 : ∀ i j, IsIntegralCondition ((B : ℝ) + 1) ((P i).coeff j)) {R : ℝ}
    (hR : ∃ i, ‖σ (α i)‖ = R) (factorialInProof_189 : ∀ i, ‖σ (α i)‖ ≤ R) (m : ℕ)
    (hm : rangeSupFactorial A C k B ≤ m) :
    ‖∑ i ∈ Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = R),
        σ ((P i).eval (m : K)) * σ (α i) ^ m‖ <
      ‖∑ i ∈ Finset.univ.filter (fun i => ‖σ (α i)‖ = R),
        σ ((P i).eval (m : K)) * σ (α i) ^ m‖ := by
  classical
  obtain ⟨i₀, hi₀⟩ := hR
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hB1 : (1 : ℝ) ≤ (B : ℝ) + 1 := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hR0Impl : 0 < R := hi₀ ▸ norm_pos_iff.mpr ((map_ne_zero σ).mpr (hα.1 i₀))
  set G := factorialInProof_144 k B with hGdef
  have hMatrixIdentity_2 : 0 < G := valuePos_202 k B
  have hG0Impl : (0 : ℝ) < G := by exact_mod_cast hMatrixIdentity_2
  set X : ℝ := (k + 1) * ((B : ℝ) + 1) * ((m : ℝ) + 1) ^ k with hAlgebraMapEqEval
  have hX1 : 1 ≤ X := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have h2 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 hB1) h2
  have singleInProof_50 : ∀ i, IsIntegralCondition X ((P i).eval (m : K)) := fun i =>
    evalInProof_29 (P i) (hdegImpl i) (logHeightInProof_8 i) m
  have hltInProof_2 : B + 4 ≤ m := le_trans (by unfold rangeSupFactorial; omega) hm
  have hSubringGtMvPolynomial : ∀ i, (P i).eval (m : K) ≠ 0 := by
    intro i h
    have oneLeExpExp := hcoeffHlead K ((B : ℝ) + 1) (P i) (hP0 i) hB1 (logHeightInProof_8 i) (m : ℤ)
      (by simpa using h)
    rw [Int.cast_natCast, abs_of_nonneg hm0] at oneLeExpExp
    have hMultiplicityEqBy : (B : ℝ) + 4 ≤ m := by exact_mod_cast hltInProof_2
    linarith
  have hFinrankIdentity : ∀ i, formHeightInProof (α i) ≤ ((B + 1 : ℕ) : ℝ) := by
    intro i
    have h := oneBoundNormEmbeddingEq K 1 ((B : ℝ) + 1) ![α i] hB1 fun j => by
      fin_cases j; simpa using realInProof_99 i
    have differentiableOnEqExp := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (B : ℝ) + 1)
    unfold formHeightInProof
    push_cast
    linarith
  have hDetEqBy : (arithmeticRoth_25 (Module.finrank ℚ K) (B + 1) : ℝ) ≤ G := by
    exact_mod_cast addBound_557 hFinrankLeFactorial
  have htermImpl : ∀ i ∈ Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = R),
      ‖σ ((P i).eval (m : K)) * σ (α i) ^ m‖ ≤ X * ((1 - 1 / (G : ℝ)) * R) ^ m := by
    intro i hi
    have hNeInProof : ¬ ‖σ (α i)‖ = R := (Finset.mem_filter.mp hi).2
    have hlt : ‖σ (α i)‖ < ‖σ (α i₀)‖ := hi₀ ▸ lt_of_le_of_ne (factorialInProof_189 i) hNeInProof
    have hMatrixBound := heightIdentity_11 K σ τ hστ (α i) (α i₀) (B + 1) (hα.1 i) (hα.1 i₀) (hFinrankIdentity i)
      (hFinrankIdentity i₀) hlt
    rw [hi₀] at hMatrixBound
    have hMatrixBound_10 : ‖σ (α i)‖ ≤ (1 - 1 / (G : ℝ)) * R :=
      hMatrixBound.trans (mul_le_mul_of_nonneg_right
        (sub_le_sub_left (one_div_le_one_div_of_le
          (Nat.cast_pos.mpr (by unfold arithmeticRoth_25; positivity)) hDetEqBy) 1) hR0Impl.le)
    rw [norm_mul, norm_pow]
    exact mul_le_mul ((singleInProof_50 i).2 σ) (pow_le_pow_left₀ (norm_nonneg _) hMatrixBound_10 m) (by positivity)
      (by linarith)
  have hG1Impl : 0 ≤ 1 - 1 / (G : ℝ) := by
    rw [sub_nonneg, div_le_one hG0Impl]
    exact_mod_cast hMatrixIdentity_2
  have hExpEqBy_57 : (1 - 1 / (G : ℝ)) ^ m ≤ Real.exp (-(m / G)) := by
    calc (1 - 1 / (G : ℝ)) ^ m ≤ Real.exp (-(1 / G)) ^ m :=
          pow_le_pow_left₀ hG1Impl (Real.one_sub_le_exp_neg _) m
      _ = Real.exp (-(m / G)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  have hrestImpl : ‖∑ i ∈ Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = R),
      σ ((P i).eval (m : K)) * σ (α i) ^ m‖ ≤ k * X * Real.exp (-(m / G)) * R ^ m := by
    have hcard : ((Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = R)).card : ℝ) ≤ k := by
      exact_mod_cast ((Finset.card_filter_le _ _).trans (by simp)).trans hnk
    calc _ ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = R),
            ‖σ ((P i).eval (m : K)) * σ (α i) ^ m‖ := norm_sum_le _ _
      _ ≤ (Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = R)).card •
            (X * ((1 - 1 / (G : ℝ)) * R) ^ m) := Finset.sum_le_card_nsmul _ _ _ htermImpl
      _ ≤ k * (X * ((1 - 1 / (G : ℝ)) * R) ^ m) := by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ k * (X * (Real.exp (-(m / G)) * R ^ m)) := by
          rw [mul_pow]
          gcongr
      _ = k * X * Real.exp (-(m / G)) * R ^ m := by ring
  have hkeyImpl : (k : ℝ) * X ^ (k.factorial + 1) < Real.exp (m / (2 * G)) := by
    have aevalEqEvalEval : 4 * G * (k * ((k + 1) * (B + 1)) ^ (k.factorial + 1) *
        (4 * G) ^ (k * (k.factorial + 1)) * (k * (k.factorial + 1)).factorial) + 1 ≤ m :=
      le_trans (by rw [hGdef]; unfold rangeSupFactorial factorialInProof_135; omega) hm
    have h := powLtExp (c := ((k + 1) * (B + 1)) ^ (k.factorial + 1)) (K₀ := k)
      (E := k * (k.factorial + 1)) hMatrixIdentity_2 aevalEqEvalEval
    have hMvPolynomialEqBy_4 : X ^ (k.factorial + 1) = (((k + 1) * (B + 1)) ^ (k.factorial + 1) : ℕ) *
        ((m : ℝ) + 1) ^ (k * (k.factorial + 1)) := by
      rw [hAlgebraMapEqEval, mul_pow, pow_mul]
      push_cast
      ring
    rw [hMvPolynomialEqBy_4, ← mul_assoc]
    exact h
  have hBoundedDegreeIdentity : X ≤ X ^ (k.factorial + 1) := le_self_pow₀ hX1 (by omega)
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hexpImpl : Real.exp (m / (2 * G)) * Real.exp (-(m / G)) = Real.exp (-(m / (2 * G))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  set I := Finset.univ.filter (fun i => ‖σ (α i)‖ = R) with hIdef
  have hmem : i₀ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
  have hcard1 : 1 ≤ I.card := Finset.card_pos.mpr ⟨i₀, hmem⟩
  refine lt_of_le_of_lt hrestImpl ?_
  rcases Nat.lt_or_ge 1 I.card with h2 | h1
  ·
    obtain ⟨ι, hι, hsum, j₀, hMulLeAdd⟩ : ∃ ι : Fin I.card → Fin n, Function.Injective ι ∧
        (∀ f : Fin n → ℂ, ∑ j, f (ι j) = ∑ i ∈ I, f i) ∧ ∃ j₀, ι j₀ = i₀ := by
      refine ⟨fun j => (I.equivFin.symm j : Fin n),
        fun i j hij => I.equivFin.symm.injective (Subtype.ext hij), fun f => ?_,
        I.equivFin ⟨i₀, hmem⟩, by simp⟩
      rw [← Finset.sum_coe_sort I f]
      exact Equiv.sum_comp I.equivFin.symm (fun x => f x)
    have hCardEqCardEqFintypeCard : I.card ≤ k := ((Finset.card_filter_le _ _).trans (by simp)).trans hnk
    have hFactorialBound : ∀ n' ≤ k, ∀ d ≤ k.factorial, A n' k d (2 * G * (B + 1)) ≤ rangeSup_9 A k B :=
      fun n' hn' d hd => (Finset.le_sup (f := fun d => A n' k d (2 * G * (B + 1)))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))).trans
          (Finset.le_sup (f := fun n' => (Finset.range (k.factorial + 1)).sup fun d =>
            A n' k d (2 * G * (B + 1))) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn')))
    have carrierInProof_16 : ∀ N ≤ k * (k + 2), ∀ d ≤ k.factorial, C N d ≤ rangeSup_7 C k :=
      fun N hN d hd => (Finset.le_sup (f := fun d => C N d)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))).trans
          (Finset.le_sup (f := fun N => (Finset.range (k.factorial + 1)).sup fun d => C N d)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hN)))
    have hmgImpl : ((rangeSup_9 A k B : ℕ) : ℝ) *
        (1 + (k + 1) * ((B : ℝ) + 1) + (rangeSup_7 C k : ℕ) * ((B : ℝ) + 2)) ≤ m := by
      have : rangeSup_9 A k B * (1 + (k + 1) * (B + 1) + rangeSup_7 C k * (B + 2)) ≤ m :=
        le_trans (by unfold rangeSupFactorial; omega) hm
      exact_mod_cast this
    have hnr : ArithmeticRothCondition fun j => α (ι j) :=
      ⟨fun j => hα.1 _, fun i j hij => hα.2 _ _ (hι.ne hij)⟩
    have hOneLeMul_4 := expLeEval hA hC σ (fun j => α (ι j)) (fun j => P (ι j)) h2
      hCardEqCardEqFintypeCard hFinrankLeFactorial hnr (fun j => hdegImpl _) (fun j => realInProof_99 _) (fun j l => logHeightInProof_8 _ l) hFactorialBound carrierInProof_16 m hmgImpl j₀
      (by rw [hMulLeAdd]; exact hSubringGtMvPolynomial i₀)
    have hs := hsum fun i => σ ((P i).eval (m : K)) * σ (α i) ^ m
    beta_reduce at hOneLeMul_4 hs
    rw [hMulLeAdd, hi₀, hs] at hOneLeMul_4
    refine lt_of_lt_of_le ?_ hOneLeMul_4
    have hq : 1 / (((2 * G * (B + 1) : ℕ) : ℝ) + 1) * Real.log ((B : ℝ) + 1) ≤ 1 / (2 * G) := by
      have differentiableOnEqExp := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (B : ℝ) + 1)
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left differentiableOnEqExp (by positivity : (0 : ℝ) ≤ 2 * G)]
    have hRingOfIntegersIdentity : Real.exp (-(m / (2 * G))) ≤
        Real.exp (-(1 / (((2 * G * (B + 1) : ℕ) : ℝ) + 1)) * m * Real.log ((B : ℝ) + 1)) := by
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hq hm0
      have e1 : -(1 / (((2 * G * (B + 1) : ℕ) : ℝ) + 1)) * m * Real.log ((B : ℝ) + 1) =
          -(m * (1 / (((2 * G * (B + 1) : ℕ) : ℝ) + 1) * Real.log ((B : ℝ) + 1))) := by ring
      rw [e1, neg_le_neg_iff]
      calc _ ≤ (m : ℝ) * (1 / (2 * G)) := this
        _ = m / (2 * G) := by ring
    have hlt : (k : ℝ) * X * Real.exp (-(m / G)) < Real.exp (-(m / (2 * G))) := by
      rw [← hexpImpl]
      refine mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)
      calc (k : ℝ) * X ≤ k * X ^ (k.factorial + 1) := mul_le_mul_of_nonneg_left hBoundedDegreeIdentity hk0Impl
        _ < _ := hkeyImpl
    calc (k : ℝ) * X * Real.exp (-(m / G)) * R ^ m < Real.exp (-(m / (2 * G))) * R ^ m :=
          mul_lt_mul_of_pos_right hlt (pow_pos hR0Impl m)
      _ ≤ Real.exp (-(1 / (((2 * G * (B + 1) : ℕ) : ℝ) + 1)) * m * Real.log ((B : ℝ) + 1)) *
            R ^ m := mul_le_mul_of_nonneg_right hRingOfIntegersIdentity (pow_nonneg hR0Impl.le m)
      _ = R ^ m *
            Real.exp (-(1 / (((2 * G * (B + 1) : ℕ) : ℝ) + 1)) * m * Real.log ((B : ℝ) + 1)) :=
          mul_comm _ _
  ·
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (le_antisymm h1 hcard1)
    have hasImpl : a = i₀ := by
      rw [ha] at hmem
      exact (Finset.mem_singleton.mp hmem).symm
    subst hasImpl
    rw [ha, Finset.sum_singleton, norm_mul, norm_pow, hi₀]
    have hlowImpl := finrankLeNorm_5 σ hX1 (singleInProof_50 a) (hSubringGtMvPolynomial a)
    have hDerivativeIdentity_3 : (X ^ k.factorial)⁻¹ ≤ (X ^ Module.finrank ℚ K)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ hX1 hFinrankLeFactorial)
    have hlt : (k : ℝ) * X * Real.exp (-(m / G)) < (X ^ k.factorial)⁻¹ := by
      have hUnderIdentity : 0 < X ^ k.factorial := by positivity
      rw [inv_eq_one_div, lt_div_iff₀ hUnderIdentity]
      have e1 : (k : ℝ) * X * Real.exp (-(m / G)) * X ^ k.factorial =
          (k * X ^ (k.factorial + 1)) * Real.exp (-(m / G)) := by ring
      rw [e1]
      calc _ < Real.exp (m / (2 * G)) * Real.exp (-(m / G)) :=
            mul_lt_mul_of_pos_right hkeyImpl (Real.exp_pos _)
        _ = Real.exp (-(m / (2 * G))) := hexpImpl
        _ ≤ 1 := Real.exp_le_one_iff.mpr (by rw [neg_nonpos]; positivity)
    calc (k : ℝ) * X * Real.exp (-(m / G)) * R ^ m < (X ^ k.factorial)⁻¹ * R ^ m :=
          mul_lt_mul_of_pos_right hlt (pow_pos hR0Impl m)
      _ ≤ ‖σ ((P a).eval (m : K))‖ * R ^ m :=
          mul_le_mul_of_nonneg_right (hDerivativeIdentity_3.trans hlowImpl) (pow_nonneg hR0Impl.le m)

end Arithmetic.Roth.Positivity
