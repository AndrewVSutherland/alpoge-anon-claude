import P.AbcPolynomialMethod.CurveHouseBounds.MvPolynomialAeval
import P.AbcPolynomialMethod.CurveHouseBounds.SupportHouse

noncomputable section

namespace ExplicitBounds.CurvesImpl

open NumberField Polynomial Arithmetic.D

def factorialInProof_14 (a N _d : ℕ) : ℕ :=
  2 * (N + 1) ^ 2 * (a * N + N + 1)

section htsInProof_4

variable {F : Type} [Field F] [NumberField F]

private theorem powLeCard_15 {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial (Fin 2) (𝓞 F))) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i j, supportHouse_5 (M i j) ≤ B) (k : ℕ) (i j : n) :
    supportHouse_5 ((M ^ k) i j) ≤ (Fintype.card n * B) ^ k := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply]
    split_ifs
    · exact supportHouseLeOne_6
    · simp [supportHouseEqZero_5]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    calc supportHouse_5 (∑ l, (M ^ k) i l * M l j)
        ≤ ∑ _l : n, (Fintype.card n * B) ^ k * B :=
          (supportHouseBound_25 _ _).trans <| Finset.sum_le_sum fun l _ =>
            (supportHouseBound_33 _ _).trans <|
              mul_le_mul (ih i l) (hB l j) (supportHouseNonneg_5 _) (by positivity)
      _ = (Fintype.card n * B) ^ (k + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
          ring

private theorem detLeCard_27 {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial (Fin 2) (𝓞 F))) {B : ℝ}
    (hB : ∀ i j, supportHouse_5 (M i j) ≤ B) :
    supportHouse_5 M.det ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  rw [Matrix.det_apply]
  calc supportHouse_5 (∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ _σ : Equiv.Perm n, B ^ Fintype.card n :=
        (supportHouseBound_25 _ _).trans <| Finset.sum_le_sum fun σ _ =>
          (supportHouseBound_23 _ _).trans <| (supportHouseBound_38 _ _).trans <| by
            rw [← Finset.card_univ, ← Finset.prod_const]
            exact Finset.prod_le_prod₀ (fun i _ => supportHouseNonneg_5 _) fun i _ => hB _ _
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

private theorem coeffLeRange_3 (G : (MvPolynomial (Fin 2) (𝓞 F))[X])
    (hG : G.Monic) {k i : ℕ} (hk : k ≤ G.natDegree) (hi : i < G.natDegree) :
    supportHouse_5 ((X ^ k %ₘ G).coeff i) ≤
      1 + ∑ l ∈ Finset.range (G.natDegree + 1), supportHouse_5 (G.coeff l) := by
  have hS : 0 ≤ ∑ l ∈ Finset.range (G.natDegree + 1), supportHouse_5 (G.coeff l) :=
    Finset.sum_nonneg fun l _ => supportHouseNonneg_5 _
  have hBoundedDegreeIdentity : supportHouse_5 ((X ^ k : (MvPolynomial (Fin 2) (𝓞 F))[X]).coeff i) ≤ 1 := by
    rw [coeff_X_pow]
    split_ifs
    · exact supportHouseLeOne_6
    · simp [supportHouseEqZero_5]
  rcases hk.lt_or_eq with hk | hk
  · rw [(modByMonic_eq_self_iff hG).2 (by
      rw [degree_X_pow, degree_eq_natDegree hG.ne_zero]
      exact_mod_cast hk)]
    linarith
  · have hMvPolynomialEqDegree : (X ^ k : (MvPolynomial (Fin 2) (𝓞 F))[X]).degree = G.degree := by
      rw [degree_X_pow, degree_eq_natDegree hG.ne_zero, hk]
    have hdegImpl : (X ^ k - G).degree < G.degree := hMvPolynomialEqDegree ▸
      degree_sub_lt_left hMvPolynomialEqDegree (monic_X_pow k).ne_zero
        (by rw [(monic_X_pow k).leadingCoeff, hG.leadingCoeff])
    rw [(div_modByMonic_unique 1 (X ^ k - G) hG ⟨by ring, hdegImpl⟩).2, coeff_sub, sub_eq_add_neg]
    refine (supportHouseBound_22 _ _).trans ?_
    rw [supportHouseIdentity_3]
    have := Finset.single_le_sum (f := fun l => supportHouse_5 (G.coeff l))
      (fun l _ => supportHouseNonneg_5 _) (Finset.mem_range.2 (by omega : i < G.natDegree + 1))
    linarith

private theorem leftMulMatrixLeRange (G : (MvPolynomial (Fin 2) (𝓞 F))[X])
    (hG : G.Monic) (i j : Fin (AdjoinRoot.powerBasis' hG).dim) :
    supportHouse_5
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.root G) i j) ≤
      1 + ∑ k ∈ Finset.range (G.natDegree + 1), supportHouse_5 (G.coeff k) := by
  have hj : (j : ℕ) + 1 ≤ G.natDegree := j.isLt
  rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen,
    ← pow_succ', ← AdjoinRoot.mk_X, ← map_pow]
  have hrepr : (AdjoinRoot.powerBasis' hG).basis.repr (AdjoinRoot.mk G (X ^ ((j : ℕ) + 1))) i =
      (X ^ ((j : ℕ) + 1) %ₘ G).coeff i :=
    (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hG _ i).trans (by rw [AdjoinRoot.modByMonicHom_mk])
  rw [hrepr]
  exact coeffLeRange_3 G hG hj i.isLt

end htsInProof_4

private theorem rangeLePow_6 (N : ℕ) {s B : ℝ} (hs : 1 ≤ s) (hB0 : 0 ≤ B)
    (hB : B ≤ 1 + (N + 1) * s) :
    ∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k ≤ ((N + 1) * (N + 2) * s) ^ (N + 1) := by
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  have hq1Impl : 1 ≤ (N + 1) * (N + 2) * s := by nlinarith
  have hNB : N * B ≤ (N + 1) * (N + 2) * s := by nlinarith
  calc ∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k
      ≤ ∑ _k ∈ Finset.range (N + 1), s * ((N + 1) * (N + 2) * s) ^ N :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (by positivity) hNB k).trans
            (pow_le_pow_right₀ hq1Impl (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))) (by linarith)
    _ = (N + 1) * s * ((N + 1) * (N + 2) * s) ^ N := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ((N + 1) * (N + 2) * s) * ((N + 1) * (N + 2) * s) ^ N :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := (pow_succ' _ _).symm

private theorem logLeFactorial_4 {x L : ℝ} (a N d : ℕ) (hL : 0 ≤ L)
    (hx : x ≤ ((N.factorial * ((N + 1) * (N + 2) * (a * N + 1) ^ 2) ^ (N * (N + 1)) : ℕ) : ℝ) *
      Real.exp L ^ (N * (N + 1))) :
    Real.log (max 1 x) ≤ factorialInProof_14 a N d * (1 + L) := by
  set Q : ℕ := (N + 1) * (N + 2) * (a * N + 1) ^ 2 with hQEqAdd
  set e : ℕ := N * (N + 1) with hedef
  have hF0 : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hAevalGtElim : (0 : ℝ) < Q := by rw [hQEqAdd]; positivity
  have hK0 : (0 : ℝ) < ((N.factorial * Q ^ e : ℕ) : ℝ) := by push_cast; positivity
  have hE : 1 ≤ Real.exp L ^ e := one_le_pow₀ (Real.one_le_exp hL)
  have h1 : max 1 x ≤ ((N.factorial * Q ^ e : ℕ) : ℝ) * Real.exp L ^ e := by
    refine max_le ?_ hx
    have hK1 : (1 : ℝ) ≤ ((N.factorial * Q ^ e : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (Nat.factorial_pos N) (by positivity))
    exact one_le_mul_of_one_le_of_one_le hK1 hE
  have h2 : Real.log (max 1 x) ≤ Real.log N.factorial + e * Real.log Q + e * L := by
    calc Real.log (max 1 x) ≤ Real.log (((N.factorial * Q ^ e : ℕ) : ℝ) * Real.exp L ^ e) :=
          Real.log_le_log (lt_max_of_lt_left one_pos) h1
      _ = Real.log N.factorial + e * Real.log Q + e * L := by
          push_cast
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hF0.ne' (by positivity),
            Real.log_pow, Real.log_pow, Real.log_exp]
  have differentiableOnEqExp : ∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ n := fun n => by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n + 1 by positivity)
    linarith
  have hfac : Real.log N.factorial ≤ (N : ℝ) * N := by
    have hle : N.factorial ≤ (N + 1) ^ N :=
      (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (Nat.le_succ N) N)
    calc Real.log N.factorial ≤ Real.log (((N + 1) ^ N : ℕ) : ℝ) :=
          Real.log_le_log hF0 (by exact_mod_cast hle)
      _ = N * Real.log ((N : ℝ) + 1) := by push_cast; rw [Real.log_pow]
      _ ≤ N * N := mul_le_mul_of_nonneg_left (differentiableOnEqExp N) (Nat.cast_nonneg N)
  have hleInProof : Real.log Q ≤ 2 * (a : ℝ) * N + 2 * N + 1 := by
    have h3 := differentiableOnEqExp N
    have h4 := differentiableOnEqExp (N + 1)
    have h5 := differentiableOnEqExp (a * N)
    rw [hQEqAdd]
    push_cast at h4 h5 ⊢
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    have h4Impl : Real.log ((N : ℝ) + 2) ≤ N + 1 := by
      rw [show (N : ℝ) + 2 = N + 1 + 1 by ring]
      exact h4
    push_cast
    linarith
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hA : Real.log N.factorial + e * Real.log Q ≤
      (N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1) := by
    have := mul_le_mul_of_nonneg_left hleInProof he0
    linarith
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hHedefIdentity : (e : ℝ) = N * (N + 1) := by rw [hedef]; push_cast; ring
  have hcrImpl : (factorialInProof_14 a N d : ℝ) = ((N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1)) +
      ((N + 1) * (2 * (a : ℝ) * N + 2 * N + 1) + 2 * N + 1) := by
    rw [hHedefIdentity]
    unfold factorialInProof_14
    push_cast
    ring
  have hR : (0 : ℝ) ≤ (N + 1) * (2 * (a : ℝ) * N + 2 * N + 1) + 2 * N + 1 := by positivity
  have germInProof_15 : (e : ℝ) ≤ (N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1) := by
    have h6Impl : (0 : ℝ) ≤ e * (2 * (a : ℝ) * N + 2 * N) := by positivity
    nlinarith
  rw [hcrImpl]
  nlinarith [mul_nonneg hR hL, mul_nonneg (sub_nonneg.2 germInProof_15) hL]

theorem natDegreeLeCoeff :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G H : (MvPolynomial (Fin 2) (𝓞 F))[X]) (L : ℝ), 0 ≤ L →
      MvPolynomialMonicMonicWittVectorData_2 a N G → H.natDegree ≤ N →
      (∀ i, (H.coeff i).totalDegree ≤ a * N) →
      (∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ L) →
      (∀ i m, Real.log (max 1 (house (((H.coeff i).coeff m : 𝓞 F) : F))) ≤ L) →
      ∀ m, Real.log (max 1 (house (((mvPolynomialInProof_260 G H).coeff m : 𝓞 F) : F))) ≤ factorialInProof_14 a
        N d * (1 + L) := by
  intro a N d F _ _ _ G H L hL hG hHN coeffInProof_60 logMax_19 hHL m
  have encodeInProof_9 : G.natDegree = N := hG.natDegree_eq
  set s : ℝ := ((a * N + 1) ^ 2 : ℕ) * Real.exp L with hs_defImpl
  have hs : 1 ≤ s := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_pow _ _ (by omega)) (Real.one_le_exp hL)
  have hCoeffMemSubring k : supportHouse_5 (G.coeff k) ≤ s :=
    supportHouseLeExp_9 _ (coeffLeMul_7 hG k) (logMax_19 k)
  have hHc k : supportHouse_5 (H.coeff k) ≤ s := supportHouseLeExp_9 _ (coeffInProof_60 k) (hHL k)
  set B : ℝ := 1 + ∑ k ∈ Finset.range (N + 1), supportHouse_5 (G.coeff k)
  have hB0 : 0 ≤ B :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => supportHouseNonneg_5 _)
  have hBle : B ≤ 1 + (N + 1) * s := by
    have h := Finset.sum_le_sum (s := Finset.range (N + 1)) fun k _ => hCoeffMemSubring k
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    push_cast at h
    linarith
  let P := AdjoinRoot.powerBasis' hG.monic
  have hcard : Fintype.card (Fin P.dim) = N := by
    rw [Fintype.card_fin, AdjoinRoot.powerBasis'_dim, encodeInProof_9]
  have hM i j : supportHouse_5 (Algebra.leftMulMatrix P.basis (AdjoinRoot.root G) i j) ≤ B := by
    simpa only [encodeInProof_9] using leftMulMatrixLeRange G hG.monic i j
  have hP i j : supportHouse_5 (Algebra.leftMulMatrix P.basis (AdjoinRoot.mk G H) i j) ≤
      ∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k := by
    rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply, aeval_eq_sum_range' (Nat.lt_succ_of_le hHN),
      Matrix.sum_apply]
    refine (supportHouseBound_25 _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul]
    refine (supportHouseBound_33 _ _).trans
      (mul_le_mul (hHc k) ?_ (supportHouseNonneg_5 _) (by positivity))
    simpa only [hcard] using powLeCard_15 _ hB0 hM k i j
  have hdetImpl : supportHouse_5 (mvPolynomialInProof_260 G H) ≤
      N.factorial * (∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k) ^ N := by
    simpa only [hcard, mvPolynomialInProof_260, ← Algebra.norm_eq_matrix_det] using
      detLeCard_27 _ hP
  refine logLeFactorial_4 a N d hL ?_
  calc house (((mvPolynomialInProof_260 G H).coeff m : 𝓞 F) : F)
      ≤ N.factorial * (∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k) ^ N :=
        (houseLeSupportHouse_4 _ m).trans hdetImpl
    _ ≤ N.factorial * (((N + 1) * (N + 2) * s) ^ (N + 1)) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (rangeLePow_6 N hs hB0 hBle) N) (by positivity)
    _ = _ := by
        have hq : ((N : ℝ) + 1) * (N + 2) * s =
            (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) * Real.exp L := by
          rw [hs_defImpl]
          push_cast
          ring
        rw [← pow_mul', hq, mul_pow, ← mul_assoc]
        norm_cast

end ExplicitBounds.CurvesImpl
