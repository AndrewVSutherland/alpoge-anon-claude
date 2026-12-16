import P.NumberFieldAbc.FixedDegreeInequality.FactorialConditionCondition

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm modularFormCard
open Arithmetic.AllDegreesForm Arithmetic.RelativeForm
open AbcStatement (ht)

variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

private theorem aLeAdd_6 {a l : ℝ} (ha : 0 ≤ a) (hl : 0 < l) :
    a ≤ (⌈a / l⌉₊ : ℝ) * l ∧ (⌈a / l⌉₊ : ℝ) * l ≤ a + l := by
  have h1 := Nat.le_ceil (a / l)
  have h2 := Nat.ceil_lt_add_one (div_nonneg ha hl.le)
  constructor
  · calc a = a / l * l := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hl.le
  · calc (⌈a / l⌉₊ : ℝ) * l ≤ (a / l + 1) * l := mul_le_mul_of_nonneg_right h2.le hl.le
      _ = a + l := by field_simp

private theorem logNonneg_28 (d : NumberFieldMatrixInfinitePlaceData F s r) (hx : 0 ≤ d.J / (10 * d.K * d.T)) :
    d.J / (10 * d.K * d.T) ≤ d.logEvalIff ∧ d.logEvalIff ≤ d.J / (10 * d.K * d.T) + 1 := by
  set x := d.J / (10 * d.K * d.T) with hxdef
  have hc : Real.exp x ≤ (⌈Real.exp x⌉₊ : ℝ) := Nat.le_ceil _
  have hc' : (⌈Real.exp x⌉₊ : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
  have he1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have he2Impl : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hupImpl : Real.exp x + 1 ≤ Real.exp (x + 1) := by
    rw [Real.exp_add]; nlinarith
  have hpos : 0 < (⌈Real.exp x⌉₊ : ℝ) := lt_of_lt_of_le (Real.exp_pos x) hc
  unfold NumberFieldMatrixInfinitePlaceData.logEvalIff NumberFieldMatrixInfinitePlaceData.evalIff
  rw [← hxdef]
  constructor
  · calc x = Real.log (Real.exp x) := (Real.log_exp x).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos x) hc
  · calc Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ Real.log (Real.exp (x + 1)) :=
          Real.log_le_log hpos (hc'.le.trans hupImpl)
      _ = x + 1 := Real.log_exp _

private def arithmeticFixedDegree_19 (d : NumberFieldMatrixInfinitePlaceData F s r) (n : ℕ) : ℝ := if h : n < s then d.L ⟨n, h⟩ else 0

private theorem sumEqRange_6 (f : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) :
    ∑ i : Fin n with i.val < m, f i = ∑ i ∈ Finset.range m, f i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < m then f i else 0) n,
    ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

private theorem sumEqRange_5 (d : NumberFieldMatrixInfinitePlaceData F s r) {j : ℕ} (hj : j ≤ s) :
    ∑ k : Fin s with k.val < j, d.L k = ∑ i ∈ Finset.range j, arithmeticFixedDegree_19 d i := by
  rw [← sumEqRange_6 (arithmeticFixedDegree_19 d) hj]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [arithmeticFixedDegree_19, k.2]

private theorem logLeSize (d : NumberFieldMatrixInfinitePlaceData F s r) (hl : 0 < d.logEvalIff) (hL : ∀ a, 0 < d.L a)
    {j : ℕ} (i : Fin (s + r)) (hij : i.val < j) (his : i.val < s) :
    d.L ⟨i, his⟩ + ((s + r) ^ 2 : ℕ) * Real.log 2 ≤ (d.size j i : ℝ) * d.logEvalIff ∧
      (d.size j i : ℝ) * d.logEvalIff ≤ d.L ⟨i, his⟩ +
          ((s + r) ^ 2 : ℕ) * Real.log 2 + d.logEvalIff := by
  have hN : 0 ≤ (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  unfold NumberFieldMatrixInfinitePlaceData.size
  rw [dite_eq_left ⟨hij, his⟩, max_eq_left (hL _).le]
  exact aLeAdd_6 (add_nonneg (hL _).le hN) hl

private theorem logLeSize_2 (d : NumberFieldMatrixInfinitePlaceData F s r) (hl : 0 < d.logEvalIff) {j : ℕ} (i : Fin (s + r))
    (hij : ¬ i.val < j) :
    ((s + r) ^ 2 : ℕ) * Real.log 2 ≤ (d.size j i : ℝ) * d.logEvalIff ∧
      (d.size j i : ℝ) * d.logEvalIff ≤ ((s + r) ^ 2 : ℕ) * Real.log 2 + d.logEvalIff := by
  have hN : 0 ≤ (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  unfold NumberFieldMatrixInfinitePlaceData.size
  rw [dite_eq_right (fun h => hij h.1)]
  exact aLeAdd_6 hN hl

private theorem cardLePow (d : NumberFieldMatrixInfinitePlaceData F s r) (hl : 0 < d.logEvalIff) (hL : ∀ a, 0 < d.L a)
    {j : ℕ} (hj : j ≤ s) (i : Fin (s + r)) :
    (d.size j i : ℝ) * d.logEvalIff ≤
      (if i.val < j then arithmeticFixedDegree_19 d i else 0) + (((s + r) ^ 2 : ℕ) * Real.log 2 + d.logEvalIff) := by
  by_cases hij : i.val < j
  · have his : i.val < s := by omega
    have := (logLeSize d hl hL    i hij his).2
    simp only [ite_eq_left hij, arithmeticFixedDegree_19, dite_eq_left his]
    linarith
  · have := (logLeSize_2 d hl i hij).2
    simp only [ite_eq_right hij]
    linarith

private theorem univLeM_2 (d : NumberFieldMatrixInfinitePlaceData F s r) (hmono : Monotone d.L) (c : ℝ) (m : Fin s)
    (h : c ≤ d.L m) : (Finset.univ.filter fun k : Fin s => d.L k < c).card ≤ m := by
  calc (Finset.univ.filter fun k : Fin s => d.L k < c).card ≤ (Finset.Iio m).card := by
        refine Finset.card_le_card fun k hk => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp only [Finset.mem_Iio]
        by_contra injRingHom
        exact absurd (h.trans (hmono (not_lt.mp injRingHom))) (not_le.mpr hk)
    _ = m := Fin.card_Iio m

private theorem addLeUniv (d : NumberFieldMatrixInfinitePlaceData F s r) (hmono : Monotone d.L) (c : ℝ) (m : Fin s)
    (h : d.L m < c) : m.val + 1 ≤ (Finset.univ.filter fun k : Fin s => d.L k < c).card := by
  calc m.val + 1 = (Finset.Iic m).card := (Fin.card_Iic m).symm
    _ ≤ _ := by
        refine Finset.card_le_card fun k hk => ?_
        simp only [Finset.mem_Iic] at hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact lt_of_le_of_lt (hmono hk) h

private theorem mulBoundInProof_183 (d : NumberFieldMatrixInfinitePlaceData F s r) (hmono : Monotone d.L) (m : Fin s)
    (hm : d.first ≤ m) : 2 * d.K * d.J ≤ d.L m := by
  by_contra h
  have h1 := addLeUniv d hmono _ m (not_le.mp h)
  have h2 : (Finset.univ.filter fun k : Fin s => d.L k < 2 * d.K * d.J).card ≤ d.first :=
    le_max_right _ _
  omega

private theorem mulEqZero_48 (d : NumberFieldMatrixInfinitePlaceData F s r) (hmono : Monotone d.L) (m : Fin s)
    (hm : m.val < d.first) : d.L m < 2 * d.K * d.J ∨ m.val = 0 := by
  by_cases h : d.L m < 2 * d.K * d.J
  · exact Or.inl h
  · right
    have h1 := univLeM_2 d hmono _ m (not_lt.mp h)
    have h2 : d.first ≤ max 1 m.val := max_le_max le_rfl h1
    have h3 : m.val < max 1 m.val := lt_of_lt_of_le hm h2
    rcases le_total 1 m.val with h4 | h4
    · rw [max_eq_right h4] at h3; omega
    · omega

private theorem addBound_286 (d : NumberFieldMatrixInfinitePlaceData F s r) (j : ℕ) : d.polynomialMvPolynomial_2 (j + 1) ≤ d.polynomialMvPolynomial_2 j := by
  conv_rhs => rw [NumberFieldMatrixInfinitePlaceData.polynomialMvPolynomial_2]
  split_ifs with h
  · rw [NumberFieldMatrixInfinitePlaceData.polynomialMvPolynomial_2, ite_eq_left (by omega)]
  · omega

private theorem subEqAdd_5 (d : NumberFieldMatrixInfinitePlaceData F s r) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ s) :
    d.polynomialMvPolynomial_2 (j - 1) = d.polynomialMvPolynomial_2 j + (2 * d.polynomialMvPolynomial_2 j + 1) * (j + 1) + 1 + 11 * (d.K + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel, NumberFieldMatrixInfinitePlaceData.polynomialMvPolynomial_2, ite_eq_right (by omega)]

private theorem addEqFactorial_2 (d : NumberFieldMatrixInfinitePlaceData F s r) (m : ℕ) : ∀ j, j + m = s →
    (j + 2).factorial * (d.polynomialMvPolynomial_2 j + 6 * (d.K + 1)) ≤
      2 ^ m * (s + 2).factorial * (d.y + 6 * (d.K + 1)) := by
  induction m with
  | zero =>
    intro j hj
    subst hj
    have : d.polynomialMvPolynomial_2 (j + 0) = d.y := by rw [NumberFieldMatrixInfinitePlaceData.polynomialMvPolynomial_2, ite_eq_left le_rfl]
    simp only [add_zero] at this ⊢
    rw [this]; simp
  | succ m ih =>
    intro j hj
    have h1 := ih (j + 1) (by omega)
    have hdefImpl : d.polynomialMvPolynomial_2 j = d.polynomialMvPolynomial_2 (j + 1) + (2 * d.polynomialMvPolynomial_2 (j + 1) + 1) * (j + 2) + 1 +
        11 * (d.K + 1) := by
      rw [NumberFieldMatrixInfinitePlaceData.polynomialMvPolynomial_2, ite_eq_right (by omega)]
    have hz : d.polynomialMvPolynomial_2 j + 6 * (d.K + 1) ≤ 2 * (j + 3) * (d.polynomialMvPolynomial_2 (j + 1) + 6 * (d.K + 1)) := by
      rw [hdefImpl]; nlinarith
    have hf : (j + 1 + 2).factorial = (j + 3) * (j + 2).factorial := by
      rw [show j + 1 + 2 = (j + 2) + 1 by ring, Nat.factorial_succ]
    calc (j + 2).factorial * (d.polynomialMvPolynomial_2 j + 6 * (d.K + 1))
        ≤ (j + 2).factorial * (2 * (j + 3) * (d.polynomialMvPolynomial_2 (j + 1) + 6 * (d.K + 1))) :=
          Nat.mul_le_mul_left _ hz
      _ = 2 * ((j + 1 + 2).factorial * (d.polynomialMvPolynomial_2 (j + 1) + 6 * (d.K + 1))) := by rw [hf]; ring
      _ ≤ 2 * (2 ^ m * (s + 2).factorial * (d.y + 6 * (d.K + 1))) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (m + 1) * (s + 2).factorial * (d.y + 6 * (d.K + 1)) := by ring

private theorem addLeFactorial_4 (d : NumberFieldMatrixInfinitePlaceData F s r) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ s) :
    6 * (d.polynomialMvPolynomial_2 j + 6 * (d.K + 1)) ≤ 2 ^ s * (s + 2).factorial * (d.y + 6 * (d.K + 1)) := by
  have h := addEqFactorial_2 d (s - j) j (by omega)
  have hf : 6 ≤ (j + 2).factorial := by
    calc 6 = (1 + 2).factorial := by decide
      _ ≤ _ := Nat.factorial_le (by omega)
  have hp : 2 ^ (s - j) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 6 * (d.polynomialMvPolynomial_2 j + 6 * (d.K + 1)) ≤ (j + 2).factorial * (d.polynomialMvPolynomial_2 j + 6 * (d.K + 1)) :=
        Nat.mul_le_mul_right _ hf
    _ ≤ _ := h
    _ ≤ _ := by gcongr

private theorem valueNonneg_165 (F : Type) [Field F] [NumberField F] : 0 ≤ cfInProof_2 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h2 : 0 ≤ cfInProof F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold cfInProof_2
  positivity

private theorem oneLeHeight {γ : Type} [Fintype γ] (c : γ → F) : 1 ≤ heightImpl c := by
  have h : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ =>
    div_nonneg (Height.zero_le_logHeight₁ (c k)) (Nat.cast_nonneg _)
  unfold heightImpl
  linarith

private theorem powBoundInProof_920 (hF : MonotoneConditionCondition) (g : ℕ) : 1000 * (g + 1) ^ 6 ≤ existsLogCard 0 2 g := by
  have h := ((hF 0).2.2 (arithmeticInProof 0) (hF 0).1).1 1 (9 ^ 2) g g (by norm_num) le_rfl
  rw [Function.iterate_one] at h
  refine le_trans ?_ h
  have h1 : (g + 1) ^ 6 ≤ (g + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
  have h2 : 1000 ≤ (g + 2) ^ 94 :=
    calc 1000 ≤ 2 ^ 94 := by norm_num
      _ ≤ (g + 2) ^ 94 := Nat.pow_le_pow_left (by omega) 94
  calc 1000 * (g + 1) ^ 6 ≤ (g + 2) ^ 94 * (g + 2) ^ 6 := Nat.mul_le_mul h2 h1
    _ = arithmeticInProof 0 g := by simp only [arithmeticInProof]; ring

private theorem addLeJ {T y K J l N2 submoduleInProof_35 n j ringHomEqMatrix G P E c : ℝ} (hc : c = N2 + l)
    (hE : E = N2 + 2 * (n + 1) ^ 2 * ringHomEqMatrix) (hN2 : 0 ≤ N2) (hN2LeSubmodule : N2 ≤ submoduleInProof_35) (hAlgebraMapNeZero : 0 ≤ l)
    (hl : 10 * K * T * l ≤ J + 10 * K * T) (hj : j ≤ K) (hn0Impl : 0 ≤ n) (hn : n ≤ K)
    (hy : 2 * y + 1 ≤ T) (hT : 2 ≤ T) (hK : 1 ≤ K)
    (hsmImpl : 3 * K * T * submoduleInProof_35 + 3 * K * T + T * submoduleInProof_35 ≤ 7 * P) (hsm2 : T * (n + 1) ^ 2 ≤ P)
    (hP : 1000 * P ≤ G) (hGLeJ : G ≤ J) (hMulLeJ_2 : G * ringHomEqMatrix ≤ J) (hfe : 0 ≤ ringHomEqMatrix) :
    T * j * c + (2 * y + 1) * n * c + (j + n) * c + T * E ≤ J := by
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  have hP0 : 0 ≤ P := le_trans (by positivity) hsm2
  have a1 : T * j ≤ T * K := mul_le_mul_of_nonneg_left hj (by linarith)
  have a2 : (2 * y + 1) * n ≤ T * K := mul_le_mul hy hn hn0Impl (by linarith)
  have a3 : 0 ≤ K * (T - 2) := mul_nonneg (by linarith) (by linarith)
  have hCc : T * j + (2 * y + 1) * n + (j + n) ≤ 3 * K * T := by nlinarith
  have e0 : (T * j + (2 * y + 1) * n + (j + n)) * c ≤ 3 * K * T * c :=
    mul_le_mul_of_nonneg_right hCc hc0
  have e1 : K * T * N2 ≤ K * T * submoduleInProof_35 := mul_le_mul_of_nonneg_left hN2LeSubmodule (by positivity)
  have e2 : T * N2 ≤ T * submoduleInProof_35 := mul_le_mul_of_nonneg_left hN2LeSubmodule (by linarith)
  have e3Impl : T * (n + 1) ^ 2 * ringHomEqMatrix ≤ P * ringHomEqMatrix := mul_le_mul_of_nonneg_right hsm2 hfe
  have e4 : 1000 * P * ringHomEqMatrix ≤ G * ringHomEqMatrix := mul_le_mul_of_nonneg_right hP hfe
  subst hc hE
  nlinarith

private theorem jLeMatrix {T y D K J R Γ SL U Q PrimrecConstCondition E c n j matrixInProof_25 matrixInProof_19 : ℝ}
    (hΓ : R + SL + U - E ≤ Γ) (hR0Impl : 0 ≤ R) (hR : R ≤ 2 * K * J) (hLLeM : 2 * K * J ≤ matrixInProof_25)
    (hSLImpl : SL ≤ j * matrixInProof_25) (hQ : Q ≤ SL + j * c) (hU : U ≤ n * c) (hAevalEqZero : PrimrecConstCondition ≤ Q + U)
    (isCoprimeAlgebraMap_2 : matrixInProof_25 ≤ matrixInProof_19) (hbalanced : D + 1 ≤ T) (hy0 : 0 ≤ y) (hM : 2 * y + 1 ≤ T) (hE : 0 ≤ E)
    (hj0 : 0 ≤ j) (hj : j ≤ K) (hK : 2 ≤ K)
    (hB : T * j * c + (2 * y + 1) * n * c + (j + n) * c + T * E ≤ J) (hJImpl : 0 ≤ J) :
    J ≤ (T - 2 * y - 1) * Γ - (D + 1) * R - 10 * (K + 1) ^ 2 * J -
      (T * (Q + U) + PrimrecConstCondition + y * matrixInProof_19 - (y + ((2 * y + 1) * (j + 1) + 1 + 11 * (K + 1))) * matrixInProof_19) := by
  have hMatrixEqLeTrans_2 : 0 ≤ matrixInProof_25 := le_trans (by positivity) hLLeM
  have p1 : (T - 2 * y - 1) * (R + SL + U - E) ≤ (T - 2 * y - 1) * Γ :=
    mul_le_mul_of_nonneg_left hΓ (by linarith)
  have p2 : T * Q ≤ T * (SL + j * c) := mul_le_mul_of_nonneg_left hQ (by linarith)
  have p3Impl : (2 * y + 1) * U ≤ (2 * y + 1) * (n * c) := mul_le_mul_of_nonneg_left hU (by linarith)
  have primrecGtPair : 0 ≤ (2 * y + 1) * E := mul_nonneg (by linarith) hE
  have primrecGt : 0 ≤ (T - D - 1) * R := mul_nonneg (by linarith) hR0Impl
  have mulVecAddMulVecSmul : (2 * y + 1) * R ≤ (2 * y + 1) * matrixInProof_25 :=
      mul_le_mul_of_nonneg_left (hR.trans hLLeM) (by linarith)
  have baseInProof : (2 * y + 2) * SL ≤ (2 * y + 2) * (j * matrixInProof_25) := mul_le_mul_of_nonneg_left hSLImpl (by linarith)
  have powBoundInProof_23 : ((2 * y + 1) * (j + 1) + 1 + 11 * (K + 1)) * matrixInProof_25 ≤
      ((2 * y + 1) * (j + 1) + 1 + 11 * (K + 1)) * matrixInProof_19 :=
          mul_le_mul_of_nonneg_left isCoprimeAlgebraMap_2 (by positivity)
  have hSqrtEqMulNonneg_2 : j * matrixInProof_25 ≤ K * matrixInProof_25 := mul_le_mul_of_nonneg_right hj hMatrixEqLeTrans_2
  have hLowerIdentity : (K + 1) * (2 * K * J) ≤ (K + 1) * matrixInProof_25 := mul_le_mul_of_nonneg_left hLLeM (by linarith)
  have p11 : 0 ≤ (K ^ 2 - 4) * J := mul_nonneg (by nlinarith) hJImpl
  linarith

private theorem powBoundInProof_690 {y K Y : ℝ} (hy0 : 0 ≤ y) (hK : 2 ≤ K)
    (hY : 6 * (y + 6 * (K + 1)) ≤ Y) :
    y + 3 + (2 * y + 2) * K + 2 * K * (2 * y + 1) + 4 * K ^ 2 * (y + 1) + 10 * (K + 1) ^ 2 + 2 ≤
      20 * (K + 1) ^ 2 * Y := by
  have h1 : (K + 1) ^ 2 * (6 * (y + 6 * (K + 1))) ≤ (K + 1) ^ 2 * Y :=
    mul_le_mul_of_nonneg_left hY (by positivity)
  have h2 : 0 ≤ y * K := mul_nonneg hy0 (by linarith)
  have h3 : 0 ≤ y * K ^ 2 := mul_nonneg hy0 (by positivity)
  have h4 : 0 ≤ K ^ 3 := by positivity
  nlinarith

private theorem jLePow_2 {T y D K J R Γ SL U Q PrimrecConstCondition E c n j hLNonneg A0Impl k Z : ℝ}
    (hΓ : R + SL + U - E ≤ Γ) (hR0Impl : 0 ≤ R) (hR : R ≤ 2 * K * J)
    (hSLImpl : SL ≤ K * (hLNonneg + 2 * K * J)) (hQ : Q ≤ SL + j * c) (hU : U ≤ n * c) (hAevalEqZero : PrimrecConstCondition ≤ Q + U)
    (hA0Impl : hLNonneg ≤ A0Impl) (hL0Impl : J ≤ k * hLNonneg) (hk : 1 ≤ k) (ncardInProof_5 : k * Z ≤ T)
    (hZImpl : y + 3 + (2 * y + 2) * K + 2 * K * (2 * y + 1) + 4 * K ^ 2 * (y + 1) + 10 *
             (K + 1) ^ 2 + 2 ≤ Z)
    (hbalanced : D + 1 ≤ T) (hy0 : 0 ≤ y) (hE : 0 ≤ E) (hK : 2 ≤ K)
    (hB : T * j * c + (2 * y + 1) * n * c + (j + n) * c + T * E ≤ J) (hJImpl : 0 ≤ J) :
    J ≤ (T - 2 * y - 1) * Γ - (D + 1) * R - 10 * (K + 1) ^ 2 * J -
      (T * (Q + U) + PrimrecConstCondition + (y + 3) * A0Impl - T * A0Impl) := by
  set w := y + 3 + (2 * y + 2) * K with hw
  have hw0 : 0 ≤ w := by positivity
  have hPointIdentity : w ≤ Z := by nlinarith
  have hZ0 : 0 ≤ Z := hw0.trans hPointIdentity
  have updateInProof_20 : Z ≤ T := le_trans (le_mul_of_one_le_left hZ0 hk) ncardInProof_5
  have hAddNonnegIdentity_2 : 0 ≤ hLNonneg := by nlinarith
  have p1 : (T - 2 * y - 1) * (R + SL + U - E) ≤ (T - 2 * y - 1) * Γ :=
    mul_le_mul_of_nonneg_left hΓ (by nlinarith)
  have p2 : T * Q ≤ T * (SL + j * c) := mul_le_mul_of_nonneg_left hQ (by linarith)
  have p3Impl : (2 * y + 1) * U ≤ (2 * y + 1) * (n * c) := mul_le_mul_of_nonneg_left hU (by linarith)
  have primrecGtPair : 0 ≤ (2 * y + 1) * E := mul_nonneg (by linarith) hE
  have primrecGt : 0 ≤ (T - D - 1) * R := mul_nonneg (by linarith) hR0Impl
  have mulVecAddMulVecSmul : (2 * y + 1) * R ≤ (2 * y + 1) * (2 * K * J) :=
      mul_le_mul_of_nonneg_left hR (by linarith)
  have baseInProof : (2 * y + 2) * SL ≤ (2 * y + 2) * (K * (hLNonneg + 2 * K * J)) :=
    mul_le_mul_of_nonneg_left hSLImpl (by linarith)
  have powBoundInProof_23 : (T - y - 3) * hLNonneg ≤ (T - y - 3) * A0Impl := mul_le_mul_of_nonneg_left hA0Impl (by nlinarith)
  have hSqrtEqMulNonneg_2 : 0 ≤ (T - w - k * (Z - w)) * hLNonneg := mul_nonneg (by nlinarith) hAddNonnegIdentity_2
  have hLowerIdentity : 0 ≤ (Z - w) * (k * hLNonneg - J) := mul_nonneg (by linarith) (by linarith)
  have p11 : 0 ≤ (Z - (w + 2 * K * (2 * y + 1) + 4 * K ^ 2 * (y + 1) + 10 * (K + 1) ^ 2 + 2)) * J :=
    mul_nonneg (by linarith) hJImpl
  nlinarith

theorem hbalancedHmono : ArithmeticFixedDegreeCondition_26 := by
  intro hF F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC j hj R Γ hR0Impl hR hΓ
  obtain ⟨hk, hs, hr, hHbalanced_3, hbalanced, hTSubsetIcc, hKW, -, logInProof_164, hTotalDegreeLeG, -, -, hHbalanced_2, -, -, -, -, hMin, fieldRangeInProof_3,
      -⟩ := hP
  have hmono : Monotone d.L := hMin.2.1
  have hK2 : 2 ≤ d.K := by omega
  have hGenusEqG : d.K ≤ g := by
    have : d.K + 1 ≤ (d.K + 1) ^ d.K := Nat.le_self_pow (by omega) _
    omega
  have hExpIdentity_3 : d.T ≤ g := hTSubsetIcc.trans hTotalDegreeLeG
  have hjs : j.val ≤ s := Nat.lt_succ_iff.mp j.2
  have hj1 : 1 ≤ j.val := le_trans (le_max_left _ _) hj
  set Y := 2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1)) with hY
  have hLeTransIdentity_22 : 6 * (d.polynomialMvPolynomial_2 j + 6 * (d.K + 1)) ≤ Y := by
    refine (addLeFactorial_4 d hj1 hjs).trans ?_
    rw [hY]; gcongr; omega
  have hRingHomIdentity_3 : k * (20 * (d.K + 1) ^ 2 * Y) ≤ d.T := by
    calc k * (20 * (d.K + 1) ^ 2 * Y) = 20 * k * (d.K + 1) ^ 2 * Y := by ring
      _ ≤ d.T := logInProof_164
  have hZY : Y ≤ 20 * (d.K + 1) ^ 2 * Y := Nat.le_mul_of_pos_left _ (by positivity)
  have hPowEqLeTrans_75 : 20 * (d.K + 1) ^ 2 * Y ≤ d.T := le_trans (Nat.le_mul_of_pos_left _ hk) hRingHomIdentity_3
  have hLogLePow_14 : 2 * d.polynomialMvPolynomial_2 j + 1 ≤ d.T := by omega
  have hG := powBoundInProof_920 hF g
  generalize existsLogCard 0 2 g = subgroupInProof_3 at hG hHbalanced_2
  have hOneLeMul_4 : 1000 * ((g : ℝ) + 1) ^ 6 ≤ (subgroupInProof_3 : ℝ) := by exact_mod_cast hG
  have hSubgroupEqCastNonneg : (0 : ℝ) ≤ subgroupInProof_3 := Nat.cast_nonneg _
  have hfe := valueNonneg_165 F
  have hh := oneLeHeight c
  have hGLeJ : (subgroupInProof_3 : ℝ) ≤ d.J := by nlinarith
  have hMulLeJ_2 : (subgroupInProof_3 : ℝ) * cfInProof_2 F ≤ d.J := by nlinarith
  have hIdealEqBy : 0 < d.J := lt_of_lt_of_le (lt_of_lt_of_le (by positivity) hOneLeMul_4) hGLeJ
  have hMulEqBy_99 : (0 : ℝ) < 10 * d.K * d.T := by
    have : 0 < d.T := by omega
    positivity
  have hx : 0 ≤ d.J / (10 * d.K * d.T) := (div_pos hIdealEqBy hMulEqBy_99).le
  obtain ⟨hl1Impl, hl2Impl⟩ := logNonneg_28 d hx
  have hLogEqMulPos : 0 < d.logEvalIff := lt_of_lt_of_le (div_pos hIdealEqBy hMulEqBy_99) hl1Impl
  have hl : 10 * (d.K : ℝ) * d.T * d.logEvalIff ≤ d.J + 10 * d.K * d.T := by
    have := mul_le_mul_of_nonneg_left hl2Impl hMulEqBy_99.le
    rwa [mul_add, mul_div_cancel₀ _ hMulEqBy_99.ne', mul_one] at this
  have hkInProof : (0 : ℝ) < k := by exact_mod_cast hk
  have hJLeLog : ∀ a, d.J ≤ k * d.L a := fun a => by
    have := fieldRangeInProof_3 a
    rw [div_lt_iff₀ hkInProof] at this
    linarith
  have hL : ∀ a, 0 < d.L a := fun a => lt_trans (div_pos hIdealEqBy hkInProof) (fieldRangeInProof_3 a)
  set l := d.logEvalIff with starInProof_9
  set N2 : ℝ := (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 with hN2
  set cc := N2 + l with hcc
  set SL := ∑ k : Fin s with k.val < j.val, d.L k with sizeInProof_17
  set Q := ∑ i : Fin (s + r) with i.val < j.val, (d.size j i : ℝ) * l with hQEqAdd
  set U := ∑ i : Fin (s + r) with j.val ≤ i.val, (d.size j i : ℝ) * l with hUdef
  have hsum : ∑ i, (d.size j i : ℝ) * l = Q + U := by
    rw [hQEqAdd, hUdef, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin (s + r) => i.val < j.val)]
    simp only [not_lt]
  have hSize_2 := sumEqRange_5 d hjs
  have hQ : Q ≤ SL + j.val * cc := by
    calc Q ≤ ∑ i : Fin (s + r) with i.val < j.val,
          ((if i.val < j.val then arithmeticFixedDegree_19 d i else 0) + cc) :=
          Finset.sum_le_sum fun i _ => cardLePow d hLogEqMulPos hL hjs i
      _ = ∑ n ∈ Finset.range j.val, ((if n < j.val then arithmeticFixedDegree_19 d n else 0) + cc) :=
          sumEqRange_6 (fun n => (if n < j.val then arithmeticFixedDegree_19 d n else 0) + cc) (by omega)
      _ = SL + j.val * cc := by
          rw [Finset.sum_add_distrib, sizeInProof_17, hSize_2, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul]
          congr 1
          exact Finset.sum_congr rfl fun n hn => ite_eq_left (Finset.mem_range.mp hn)
  have hU : U ≤ ((s + r : ℕ) : ℝ) * cc := by
    calc U ≤ (Finset.univ.filter fun i : Fin (s + r) => j.val ≤ i.val).card • cc :=
          Finset.sum_le_card_nsmul _ _ _ fun i hi =>
            (logLeSize_2 d hLogEqMulPos i (not_lt.mpr (Finset.mem_filter.mp hi).2)).2
      _ ≤ ((s + r : ℕ) : ℝ) * cc := by
          rw [nsmul_eq_mul]
          have hc0 : 0 ≤ cc := by positivity
          have : ((Finset.univ.filter fun i : Fin (s + r) => j.val ≤ i.val).card : ℝ) ≤
              (s + r : ℕ) := by
            exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
          exact mul_le_mul_of_nonneg_right this hc0
  have hAevalEqZero : ((Finset.univ.sup (d.size j) : ℕ) : ℝ) * l ≤ Q + U := by
    rw [← hsum, ← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ hLogEqMulPos.le
    exact_mod_cast Finset.sup_le fun i _ =>
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hSizeIdentity_8 : ∀ i, d.size j i ≤ ∑ i, d.size j i := fun i =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hB : d.T * (j.val : ℝ) * cc + (2 * (d.polynomialMvPolynomial_2 j : ℝ) + 1) * ((s + r : ℕ) : ℝ) * cc +
      ((j.val : ℝ) + ((s + r : ℕ) : ℝ)) * cc +
      d.T * (N2 + 2 * (((s + r : ℕ) : ℝ) + 1) ^ 2 * cfInProof_2 F) ≤ d.J := by
    have hN2LeSubmodule : N2 ≤ (((s + r) ^ 2 : ℕ) : ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg _) (by
        have := Real.log_two_lt_d9; linarith)
    have dotProductInProof : d.K ≤ g + 1 := by omega
    have dualNumberModel : d.T ≤ g + 1 := by omega
    have hAddIdentity_187 : s + r ≤ g + 1 := by omega
    have hAddIdentity_139 : s + r + 1 ≤ g + 1 := by omega
    have hsmImpl : 3 * d.K * d.T * (s + r) ^ 2 + 3 * d.K * d.T + d.T * (s + r) ^ 2 ≤
        7 * (g + 1) ^ 6 := by
      have h1 : d.K * d.T * (s + r) ^ 2 ≤ (g + 1) ^ 6 := by
        calc d.K * d.T * (s + r) ^ 2 ≤ (g + 1) * (g + 1) * (g + 1) ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul dotProductInProof dualNumberModel) (Nat.pow_le_pow_left hAddIdentity_187 2)
          _ ≤ (g + 1) ^ 6 := by rw [← pow_two, ← pow_add]; exact Nat.pow_le_pow_right (by omega)
                                  (by norm_num)
      have h2 : d.K * d.T ≤ (g + 1) ^ 6 := by
        calc d.K * d.T ≤ (g + 1) * (g + 1) := Nat.mul_le_mul dotProductInProof dualNumberModel
          _ ≤ (g + 1) ^ 6 := by rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      have h3 : d.T * (s + r) ^ 2 ≤ (g + 1) ^ 6 := by
        calc d.T * (s + r) ^ 2 ≤ (g + 1) * (g + 1) ^ 2 :=
              Nat.mul_le_mul dualNumberModel (Nat.pow_le_pow_left hAddIdentity_187 2)
          _ ≤ (g + 1) ^ 6 := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega)
                                  (by norm_num)
      nlinarith
    have hsm2 : d.T * (s + r + 1) ^ 2 ≤ (g + 1) ^ 6 := by
      calc d.T * (s + r + 1) ^ 2 ≤ (g + 1) * (g + 1) ^ 2 :=
            Nat.mul_le_mul dualNumberModel (Nat.pow_le_pow_left hAddIdentity_139 2)
        _ ≤ (g + 1) ^ 6 := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by norm_num)
    refine addLeJ (T := d.T) (y := d.polynomialMvPolynomial_2 j) (K := d.K) (l := l)
        (submoduleInProof_35 := (((s + r) ^ 2 : ℕ) : ℝ))
      (P := ((g : ℝ) + 1) ^ 6) (G := (subgroupInProof_3 : ℝ)) rfl rfl (by positivity) hN2LeSubmodule hLogEqMulPos.le hl
      (by exact_mod_cast (le_trans hjs (by omega) : j.val ≤ d.K)) (by positivity)
      (by exact_mod_cast hHbalanced_3) (by exact_mod_cast hLogLePow_14) (by exact_mod_cast (by omega : 2 ≤ d.T))
      (by exact_mod_cast (by omega : 1 ≤ d.K)) ?_ ?_ hOneLeMul_4 hGLeJ hMulLeJ_2 hfe
    · exact_mod_cast hsmImpl
    · exact_mod_cast hsm2
  have hAddIdentity_30 : ((d.T - 2 * d.polynomialMvPolynomial_2 j - 1 : ℕ) : ℝ) = d.T - 2 * d.polynomialMvPolynomial_2 j - 1 := by
    rw [Nat.sub_sub, Nat.cast_sub hLogLePow_14]; push_cast; ring
  rw [hAddIdentity_30]
  have hAddEqHbalanced : (d.D : ℝ) + 1 ≤ d.T := by exact_mod_cast hbalanced
  have hy0 : (0 : ℝ) ≤ d.polynomialMvPolynomial_2 j := Nat.cast_nonneg _
  have hAddIdentity_102 : 2 * (d.polynomialMvPolynomial_2 j : ℝ) + 1 ≤ d.T := by exact_mod_cast hLogLePow_14
  have hE : 0 ≤ N2 + 2 * ((s : ℝ) + r + 1) ^ 2 * cfInProof_2 F := by positivity
  have hSize_3 : (2 : ℝ) ≤ d.K := by exact_mod_cast hK2
  have hJLeK : (j.val : ℝ) ≤ d.K := by exact_mod_cast (by omega : j.val ≤ d.K)
  have hNBound_4 : 0 ≤ (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 := by positivity
  have hs0 : 0 < s + r := by omega
  push_cast at hU hB
  by_cases castGt_2 : j.val = d.first
  ·
    have hb : d.T * d.sizeInProof_6 j ≤ d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) +
        (d.polynomialMvPolynomial_2 j + 3) * d.sizeInProof_6 j := by
      have h1 : d.sizeInProof_6 j ≤ ∑ i, d.size j i := by
        unfold NumberFieldMatrixInfinitePlaceData.sizeInProof_6; rw [dite_eq_left hs0]; exact hSizeIdentity_8 _
      exact (Nat.mul_le_mul_left d.T h1).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    have hpowImpl : (d.existsSubalgebraAlgebraicIndependent j : ℝ) * l = d.T * (Q + U) + ((Finset.univ.sup (d.size j) : ℕ) : ℝ) * l +
        (d.polynomialMvPolynomial_2 j + 3) * ((d.sizeInProof_6 j : ℝ) * l) - d.T * ((d.sizeInProof_6 j : ℝ) * l) := by
      rw [NumberFieldMatrixInfinitePlaceData.existsSubalgebraAlgebraicIndependent, ite_eq_left castGt_2, Nat.cast_sub hb]
      push_cast
      rw [← hsum, ← Finset.sum_mul]
      ring
    have hA0Impl : d.L ⟨0, hs⟩ ≤ (d.sizeInProof_6 j : ℝ) * l := by
      unfold NumberFieldMatrixInfinitePlaceData.sizeInProof_6; rw [dite_eq_left hs0]
      have h0 : d.L ⟨0, hs⟩ + (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ (d.size j ⟨0, hs0⟩ : ℝ) * l :=
        (logLeSize d hLogEqMulPos hL (j := j.val) ⟨0, hs0⟩ (by show 0 < j.val; omega) hs).1
      linarith only [h0, hNBound_4]
    have hSLImpl : SL ≤ d.K * (d.L ⟨0, hs⟩ + 2 * d.K * d.J) := by
      have hL0Impl := hL ⟨0, hs⟩
      have hMulNonneg_4 : 0 ≤ 2 * (d.K : ℝ) * d.J := by positivity
      rw [sizeInProof_17, hSize_2]
      calc ∑ n ∈ Finset.range j.val, arithmeticFixedDegree_19 d n
          ≤ ∑ n ∈ Finset.range j.val, (d.L ⟨0, hs⟩ + 2 * d.K * d.J) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnj := Finset.mem_range.mp hn
            have hns : n < s := by omega
            unfold arithmeticFixedDegree_19; rw [dite_eq_left hns]
            rcases mulEqZero_48 d hmono ⟨n, hns⟩ (by show n < d.first; omega) with h | h
            · linarith
            · have : (⟨n, hns⟩ : Fin s) = ⟨0, hs⟩ := Fin.ext h
              rw [this]; linarith
        _ = j.val * (d.L ⟨0, hs⟩ + 2 * d.K * d.J) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ d.K * (d.L ⟨0, hs⟩ + 2 * d.K * d.J) := mul_le_mul_of_nonneg_right hJLeK (by positivity)
    have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have ncardInProof_5 : (k : ℝ) * (20 * ((d.K : ℝ) + 1) ^ 2 * (Y : ℝ)) ≤ d.T := by exact_mod_cast hRingHomIdentity_3
    have hElimEqBy : 6 * ((d.polynomialMvPolynomial_2 j : ℝ) + 6 * ((d.K : ℝ) + 1)) ≤ (Y : ℝ) := by exact_mod_cast hLeTransIdentity_22
    have key := jLePow_2 hΓ hR0Impl hR hSLImpl hQ hU hAevalEqZero hA0Impl (hJLeLog _) hk1Impl ncardInProof_5
      (powBoundInProof_690 hy0 hSize_3 hElimEqBy) hAddEqHbalanced hy0 hE hSize_3 hB hIdealEqBy.le
    rw [← hpowImpl] at key
    exact key
  ·
    have hlt : d.first < j.val := lt_of_le_of_ne hj (Ne.symm castGt_2)
    have hf1 : 1 ≤ d.first := le_max_left _ _
    have hAddIdentity_54 : j.val - 1 < s + r := by omega
    have hSubIdentity_19 : j.val - 1 < s := by omega
    have hlast : d.sizeInProof_7 j = d.size j ⟨j.val - 1, hAddIdentity_54⟩ := by
      unfold NumberFieldMatrixInfinitePlaceData.sizeInProof_7; rw [dite_eq_left hAddIdentity_54]
    have hYLeP : 6 * (d.polynomialMvPolynomial_2 (j.val - 1) + 6 * (d.K + 1)) ≤ Y := by
      refine (addLeFactorial_4 d (by omega) (by omega)).trans ?_
      rw [hY]; gcongr; omega
    have hdpImpl := subEqAdd_5 d hj1 hjs
    have hb : d.polynomialMvPolynomial_2 (j.val - 1) * d.sizeInProof_7 j ≤ d.T * ∑ i, d.size j i +
        Finset.univ.sup (d.size j) + d.polynomialMvPolynomial_2 j * d.sizeInProof_7 j := by
      have h1 : d.polynomialMvPolynomial_2 (j.val - 1) ≤ d.T := by omega
      have h2 : d.sizeInProof_7 j ≤ ∑ i, d.size j i := by rw [hlast]; exact hSizeIdentity_8 _
      exact (Nat.mul_le_mul h1 h2).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    have hpowImpl : (d.existsSubalgebraAlgebraicIndependent j : ℝ) * l = d.T * (Q + U) + ((Finset.univ.sup (d.size j) : ℕ) : ℝ) * l +
        d.polynomialMvPolynomial_2 j * ((d.sizeInProof_7 j : ℝ) * l) - (d.polynomialMvPolynomial_2 j +
            ((2 * d.polynomialMvPolynomial_2 j + 1) * (j.val + 1) + 1 +
          11 * (d.K + 1))) * ((d.sizeInProof_7 j : ℝ) * l) := by
      rw [NumberFieldMatrixInfinitePlaceData.existsSubalgebraAlgebraicIndependent, ite_eq_right castGt_2, Nat.cast_sub hb, hdpImpl]
      push_cast
      rw [← hsum, ← Finset.sum_mul]
      ring
    have hLLeM : 2 * d.K * d.J ≤ d.L ⟨j.val - 1, hSubIdentity_19⟩ :=
      mulBoundInProof_183 d hmono _ (by show d.first ≤ j.val - 1; omega)
    have isCoprimeAlgebraMap_2 : d.L ⟨j.val - 1, hSubIdentity_19⟩ ≤ (d.sizeInProof_7 j : ℝ) * l := by
      rw [hlast]
      have h0 : d.L ⟨j.val - 1, hSubIdentity_19⟩ + (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤
          (d.size j ⟨j.val - 1, hAddIdentity_54⟩ : ℝ) * l :=
        (logLeSize d hLogEqMulPos hL (j := j.val) ⟨j.val - 1, hAddIdentity_54⟩ (by show j.val - 1 < j.val; omega)
          hSubIdentity_19).1
      linarith only [h0, hNBound_4]
    have hSLImpl : SL ≤ j.val * d.L ⟨j.val - 1, hSubIdentity_19⟩ := by
      rw [sizeInProof_17, hSize_2]
      calc ∑ n ∈ Finset.range j.val, arithmeticFixedDegree_19 d n
          ≤ ∑ n ∈ Finset.range j.val, d.L ⟨j.val - 1, hSubIdentity_19⟩ := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnj := Finset.mem_range.mp hn
            have hns : n < s := by omega
            unfold arithmeticFixedDegree_19; rw [dite_eq_left hns]
            exact hmono (Fin.mk_le_mk.mpr (by omega))
        _ = j.val * d.L ⟨j.val - 1, hSubIdentity_19⟩ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have key := jLeMatrix hΓ hR0Impl hR hLLeM hSLImpl hQ hU hAevalEqZero isCoprimeAlgebraMap_2 hAddEqHbalanced hy0 hAddIdentity_102 hE
        (Nat.cast_nonneg _) hJLeK hSize_3 hB
      hIdealEqBy.le
    rw [← hpowImpl] at key
    exact key

end Arithmetic.FixedDegree
