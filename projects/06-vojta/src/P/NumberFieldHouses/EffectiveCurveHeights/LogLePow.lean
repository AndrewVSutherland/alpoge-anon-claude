import P.NumberFieldHouses.EffectiveCurveHeights.Factorial

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Polynomial Arithmetic.D

variable {F : Type} [Field F] [NumberField F]

theorem houseLeFactorial_5 {a N : ℕ} {G H : (MvPolynomial (Fin 2) (𝓞 F))[X]} {L : ℝ} (hL : 0 ≤ L)
    (hG : MvPolynomialMonicMonicWittVectorData a N G) (hHN : H.natDegree ≤ N) (coeffInProof_60 : ∀ i, (H.coeff i).totalDegree ≤ a * N)
    (logMax_19 : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ L)
    (hHL : ∀ i m, Real.log (max 1 (house (((H.coeff i).coeff m : 𝓞 F) : F))) ≤ L) (m : Fin 2 →₀ ℕ) :
    house (((mvPolynomialInProof_112 G H).coeff m : 𝓞 F) : F) ≤
      N.factorial * (((N + 1) * (N + 2) * ((a * N + 1) ^ 2 : ℕ) * Real.exp L) ^ (N + 1)) ^ N := by
  have monicInProof_33 : G.Monic := hG.monic
  have encodeInProof_9 : G.natDegree = N := hG.deg
  have hs1 : (1 : ℝ) ≤ ((a * N + 1) ^ 2 : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hE1 : 1 ≤ Real.exp L := Real.one_le_exp hL
  have hCoeffMemSubring : ∀ k, supportHouse (G.coeff k) ≤ ((a * N + 1) ^ 2 : ℕ) * Real.exp L := fun k =>
    supportHouseLeExp_4 _ (hG.coeffLeNatDegree_2 k) (logMax_19 k)
  have hHc : ∀ k, supportHouse (H.coeff k) ≤ ((a * N + 1) ^ 2 : ℕ) * Real.exp L := fun k =>
    supportHouseLeExp_4 _ (coeffInProof_60 k) (hHL k)
  obtain ⟨B, hBdefImpl⟩ : ∃ B : ℝ, B = 1 + ∑ k ∈ Finset.range (N + 1), supportHouse (G.coeff k) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hBdefImpl]
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => supportHouseNonneg _)
  have hBle : B ≤ 1 + (N + 1) * (((a * N + 1) ^ 2 : ℕ) * Real.exp L) := by
    have h := Finset.sum_le_sum (s := Finset.range (N + 1)) (fun k _ => hCoeffMemSubring k)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    push_cast at h ⊢
    rw [hBdefImpl]
    linarith
  have hM : ∀ i j, supportHouse
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' monicInProof_33).basis (AdjoinRoot.root G) i j) ≤ B := by
    intro i j
    rw [hBdefImpl, ← encodeInProof_9]
    exact supportHouseLeRange G monicInProof_33 i j
  have hcard : Fintype.card (Fin (AdjoinRoot.powerBasis' monicInProof_33).dim) = N := by
    rw [Fintype.card_fin, AdjoinRoot.powerBasis'_dim, encodeInProof_9]
  have hP : ∀ i j, supportHouse
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' monicInProof_33).basis (AdjoinRoot.mk G H) i j) ≤
      ∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k := by
    intro i j
    rw [← AdjoinRoot.aeval_eq, ← Polynomial.aeval_algHom_apply,
      Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hHN), Matrix.sum_apply]
    refine (supportHouseBound_3 _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul]
    refine (supportHouseBound _ _).trans (mul_le_mul (hHc k) ?_ (supportHouseNonneg _) (by positivity))
    have h := supportHouseLeCard_3 _ hB0 hM k i j
    rwa [hcard] at h
  have hdetImpl : supportHouse (mvPolynomialInProof_112 G H) ≤ N.factorial *
      (∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k) ^ N := by
    have h := supportHouseLeCard_2 _ hP
    rw [hcard, ← Algebra.norm_eq_matrix_det] at h
    exact h
  have hsum := rangeLePow_6 N hs1 hE1 hB0 hBle
  calc house (((mvPolynomialInProof_112 G H).coeff m : 𝓞 F) : F) ≤ supportHouse (mvPolynomialInProof_112 G H) := houseLeSupportHouse _ m
    _ ≤ N.factorial *
        (∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k) ^ N := hdetImpl
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hsum N) (Nat.cast_nonneg _)
        exact Finset.sum_nonneg fun k _ =>
          mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0) _)

theorem logLePow_43 {a N : ℕ} {G H : (MvPolynomial (Fin 2) (𝓞 F))[X]} {L : ℝ} (hL : 0 ≤ L)
    (hG : MvPolynomialMonicMonicWittVectorData a N G) (hHN : H.natDegree ≤ N) (coeffInProof_60 : ∀ i, (H.coeff i).totalDegree ≤ a * N)
    (logMax_19 : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ L)
    (hHL : ∀ i m, Real.log (max 1 (house (((H.coeff i).coeff m : 𝓞 F) : F))) ≤ L) (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house (((mvPolynomialInProof_112 G H).coeff m : 𝓞 F) : F))) ≤
      N * (N + 2) * ((((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) + L) := by
  set Q : ℝ := (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) with hQ
  have hQe : ((N : ℝ) + 1) * (N + 2) * ((a * N + 1) ^ 2 : ℕ) = Q := by
    rw [hQ]
    push_cast
    ring
  have h := houseLeFactorial_5 hL hG hHN coeffInProof_60 logMax_19 hHL m
  rw [hQe] at h
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have polynomialCondition_12 : (N : ℝ) ≤ Q := by
    rw [hQ]
    have : N ≤ (N + 1) * (N + 2) * (a * N + 1) ^ 2 := by
      have h1 : 1 ≤ (N + 2) * (a * N + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc N ≤ N + 1 := Nat.le_succ N
        _ = (N + 1) * 1 := (mul_one _).symm
        _ ≤ (N + 1) * ((N + 2) * (a * N + 1) ^ 2) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    exact_mod_cast this
  have hQ1Impl : (1 : ℝ) ≤ Q := by
    rw [hQ]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have hE1 : 1 ≤ Real.exp L := Real.one_le_exp hL
  set Y : ℝ := Q * Real.exp L with hY
  have hHahnSeriesIdentity : 1 ≤ Y := one_le_mul_of_one_le_of_one_le hQ1Impl hE1
  have hNLePow_3 : (N : ℝ) ≤ Y := polynomialCondition_12.trans (le_mul_of_one_le_right (by linarith) hE1)
  have hfac : (N.factorial : ℝ) ≤ Y ^ N := by
    have h1 : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    exact h1.trans (pow_le_pow_left₀ inlInr hNLePow_3 N)
  have hbound : house (((mvPolynomialInProof_112 G H).coeff m : 𝓞 F) : F) ≤ Y ^ (N * (N + 2)) := by
    refine h.trans ?_
    calc (N.factorial : ℝ) * (Y ^ (N + 1)) ^ N ≤ Y ^ N * (Y ^ (N + 1)) ^ N :=
          mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = Y ^ (N * (N + 2)) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
  have hmax : max 1 (house (((mvPolynomialInProof_112 G H).coeff m : 𝓞 F) : F)) ≤ Y ^ (N * (N + 2)) :=
    max_le (one_le_pow₀ hHahnSeriesIdentity) hbound
  have hLogLePow_12 : Real.log Q ≤ Q := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc Real.log (max 1 (house (((mvPolynomialInProof_112 G H).coeff m : 𝓞 F) : F))) ≤ Real.log (Y ^ (N * (N + 2))) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hmax
    _ = N * (N + 2) * (Real.log Q + L) := by
        rw [Real.log_pow, hY, Real.log_mul (by linarith) (Real.exp_pos L).ne', Real.log_exp]
        push_cast
        ring
    _ ≤ N * (N + 2) * (Q + L) := by
        have : (0 : ℝ) ≤ N * (N + 2) := by positivity
        nlinarith

end Arithmetic.AllDegreesForm
