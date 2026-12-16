import Mathlib
import P.EllipticTranscendence.DifferentialElimination.VarsCore

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.X.AdicAbvAddLeMaxMaxSynthPendingTheory

open MvPolynomial NumberField IsDedekindDomain IsogenyEstimates.G IsogenyEstimates.E

noncomputable section

variable {F : Type*} [Field F]

theorem aevalIdentity_623 (y q : Fin 5 → F) (i : Fin 5) : aeval (appendInProof y q) (mvPolynomialInProof_74 i) = y i := by
  simp [mvPolynomialInProof_74, appendInProof]

theorem aevalIdentity_887 (y q : Fin 5 → F) (i : Fin 5) : aeval (appendInProof y q) (mvPolynomialInProof_173 i) = q i := by
  simp only [mvPolynomialInProof_173, appendInProof, aeval_X]
  exact Fin.append_right y q i

theorem aevalIdentity_447 (y q : Fin 5 → F) (b : Y) : aeval (appendInProof y q) (bind₁ mvPolynomialInProof_74 b) = aeval y b := by
  simp only [aeval_bind₁, aevalIdentity_623]

theorem aevalIdentity_793 (y q : Fin 5 → F) (b : Y) : aeval (appendInProof y q) (bindMvPolynomial b) = aeval y b :=
  aevalIdentity_447 y q b

theorem aevalEqSub_2 (y q : Fin 5 → F) : aeval (appendInProof y q) mvPolynomialInProof_180 = q 0 - y 0 := by
  simp [mvPolynomialInProof_180, aevalIdentity_623, aevalIdentity_887]

theorem factorialNeZero_4 (F : Type*) [Field F] [CharZero F] (j : ℕ) : (j.factorial : F) ≠ 0 :=
  Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)

theorem aevalEqFactorial [CharZero F] (y q : Fin 5 → F) (μ : ℕ) (i : Fin 5) :
    aeval (appendInProof y q) (mvPolynomialInProof_156 μ i) = (μ.factorial : F) * q i -
      ∑ j ∈ Finset.range (μ + 1), ((μ.factorial : F) / (j.factorial : F)) *
        aeval y ((D ℤ)^[j] (X i)) * (q 0 - y 0) ^ j := by
  simp only [mvPolynomialInProof_156, map_sub, map_mul, map_natCast, map_sum, map_pow, aevalIdentity_887, aevalIdentity_623, aevalIdentity_447]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ μ := by simpa [Nat.lt_succ_iff] using hj
  rw [Nat.cast_div (Nat.factorial_dvd_factorial hj') (factorialNeZero_4 F j)]

theorem aevalEqFactorial_2 (y q : Fin 5 → F) (μ c : ℕ) :
    aeval (appendInProof y q) (factorialMvPolynomial_3 μ c) = (μ.factorial : F) * (q 0 - y 0) ^ (μ + 1) +
      ∑ i : Fin 3, (c : F) ^ (i.val + 1) * aeval (appendInProof y q) (mvPolynomialInProof_156 μ (IsogenyEstimates.M.powerSeries_7 i)) := by
  simp [factorialMvPolynomial_3, aevalEqSub_2]

theorem evalEqFactorial [CharZero F] (y q : Fin 5 → F) (μ T c : ℕ) (t : F) :
    (polynomialInProof_16 μ T c).eval₂ (ev (appendInProof y q)) t = (μ.factorial : F) * T.factorial +
      ∑ i : Fin 3, ∑ j ∈ Finset.Ioo μ T, (c : F) ^ (i.val + 1) * μ.factorial *
        ((T.factorial : F) / j.factorial) * aeval y ((D ℤ)^[j] (X (IsogenyEstimates.M.powerSeries_7 i))) * t ^ (j - μ - 1) := by
  simp only [polynomialInProof_16, Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_C,
    Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  congr 1
  · simp [ev]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ T := (Finset.mem_Ioo.1 hj).2.le
  simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_natCast, aevalIdentity_793, eq_intCast,
    Nat.cast_mul, Nat.cast_pow]
  rw [Nat.cast_div (Nat.factorial_dvd_factorial hj') (factorialNeZero_4 F j)]
  simp

theorem mulEqSupport_2 (μ T : ℕ) (h : μ < T) (f : ℕ → F) :
    ∑ j ∈ Finset.range T, f j = ∑ j ∈ Finset.range (μ + 1), f j + ∑ j ∈ Finset.Ioo μ T, f j := by
  rw [← Finset.sum_range_add_sum_Ico f (show μ + 1 ≤ T by omega)]
  congr 1

theorem factorialIdentity_31 [CharZero F] (μ T : ℕ) (h : μ < T) (t submoduleMatrix_20 : F) (a : ℕ → F) :
    (T.factorial : F) * ((μ.factorial : F) * submoduleMatrix_20 - ∑ j ∈ Finset.range (μ + 1),
        ((μ.factorial : F) / (j.factorial : F)) * a j * t ^ j) -
      t ^ (μ + 1) * ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) * ((T.factorial : F) / j.factorial) *
        a j * t ^ (j - μ - 1) =
    (μ.factorial : F) * ((T.factorial : F) * (submoduleMatrix_20 - ∑ j ∈ Finset.range T, a j * t ^ j / (j.factorial : F))) := by
  have e1 : (T.factorial : F) * ∑ j ∈ Finset.range (μ + 1), ((μ.factorial : F) / (j.factorial : F)) * a j * t ^ j =
      ∑ j ∈ Finset.range (μ + 1), (μ.factorial : F) * (T.factorial : F) * (a j * t ^ j / (j.factorial : F)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : t ^ (μ + 1) * ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) * ((T.factorial : F) / j.factorial) *
        a j * t ^ (j - μ - 1) =
      ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) * (T.factorial : F) * (a j * t ^ j / (j.factorial : F)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj : μ + 1 ≤ j := (Finset.mem_Ioo.1 hj).1
    have : t ^ j = t ^ (μ + 1) * t ^ (j - μ - 1) := by rw [← pow_add]; congr 1; omega
    rw [this]; ring
  rw [mulEqSupport_2 μ T h, mul_sub, e1, e2, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem factorialIdentity_13 [CharZero F] (y q : Fin 5 → F) (μ T c : ℕ) (h : μ < T) (ht : q 0 - y 0 ≠ 0) :
    (T.factorial : F) * aeval (appendInProof y q) (factorialMvPolynomial_3 μ c) / (q 0 - y 0) ^ μ -
        (q 0 - y 0) * (polynomialInProof_16 μ T c).eval₂ (ev (appendInProof y q)) (q 0 - y 0) =
      ∑ i : Fin 3, (c : F) ^ (i.val + 1) * (μ.factorial : F) *
        ((T.factorial : F) * (q (IsogenyEstimates.M.powerSeries_7 i) - ∑ j ∈ Finset.range T,
          aeval y ((D ℤ)^[j] (X (IsogenyEstimates.M.powerSeries_7 i))) * (q 0 - y 0) ^ j / (j.factorial : F))) / (q 0 - y 0) ^ μ := by
  have htm : (q 0 - y 0) ^ μ ≠ 0 := pow_ne_zero _ ht
  set t := q 0 - y 0 with adicAbvAddLeMax_2
  have hB : (polynomialInProof_16 μ T c).eval₂ (ev (appendInProof y q)) t = (μ.factorial : F) * T.factorial +
      ∑ i : Fin 3, (c : F) ^ (i.val + 1) * ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) *
        ((T.factorial : F) / j.factorial) * aeval y ((D ℤ)^[j] (X (IsogenyEstimates.M.powerSeries_7 i))) * t ^ (j - μ - 1) := by
    rw [evalEqFactorial]; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [← Finset.sum_div, eq_div_iff htm]
  calc _ = (T.factorial : F) * aeval (appendInProof y q) (factorialMvPolynomial_3 μ c) - t ^ (μ + 1) *
        (polynomialInProof_16 μ T c).eval₂ (ev (appendInProof y q)) t := by rw [sub_mul, div_mul_cancel₀ _ htm]; ring
    _ = (T.factorial : F) * ∑ i : Fin 3, (c : F) ^ (i.val + 1) * aeval (appendInProof y q) (mvPolynomialInProof_156 μ (IsogenyEstimates.M.powerSeries_7 i)) -
        t ^ (μ + 1) * ∑ i : Fin 3, (c : F) ^ (i.val + 1) * ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) *
        ((T.factorial : F) / j.factorial) * aeval y ((D ℤ)^[j] (X (IsogenyEstimates.M.powerSeries_7 i))) * t ^ (j - μ - 1) := by
      rw [aevalEqFactorial_2, hB]; ring
    _ = _ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [aevalEqFactorial]
      linear_combination (c : F) ^ (i.val + 1) *
        factorialIdentity_31 μ T h t (q (IsogenyEstimates.M.powerSeries_7 i)) (fun j => aeval y ((D ℤ)^[j] (X (IsogenyEstimates.M.powerSeries_7 i))))

section Abs
variable {F : Type*} [Field F] [NumberField F]

theorem coreLeB (w : HeightOneSpectrum (𝓞 F)) {ι : Type*} (s : Finset ι) (f : ι → F) (b : ℝ)
    (hb : 0 ≤ b) (h : ∀ i ∈ s, Core.numberFieldHeightOneSpectrum w (f i) ≤ b) : Core.numberFieldHeightOneSpectrum w (∑ i ∈ s, f i) ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (NumberField.HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

theorem coreLeOne_4 (w : HeightOneSpectrum (𝓞 F)) (n : ℕ) : Core.numberFieldHeightOneSpectrum w (n : F) ≤ 1 :=
  NumberField.HeightOneSpectrum.adicAbv_natCast_le_one F w n

theorem coreLeOne_6 (w : HeightOneSpectrum (𝓞 F)) (n : ℤ) : Core.numberFieldHeightOneSpectrum w (n : F) ≤ 1 :=
  NumberField.HeightOneSpectrum.adicAbv_intCast_le_one F w n

theorem coreIdentity_4 (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.numberFieldHeightOneSpectrum w (a * b) = Core.numberFieldHeightOneSpectrum w a * Core.numberFieldHeightOneSpectrum w b := AbsoluteValue.map_mul _ a b

theorem coreIdentity_15 (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.numberFieldHeightOneSpectrum w (a / b) = Core.numberFieldHeightOneSpectrum w a / Core.numberFieldHeightOneSpectrum w b := map_div₀ (NumberField.HeightOneSpectrum.adicAbv F w) a b

theorem coreIdentity_7 (w : HeightOneSpectrum (𝓞 F)) (a : F) (n : ℕ) :
    Core.numberFieldHeightOneSpectrum w (a ^ n) = Core.numberFieldHeightOneSpectrum w a ^ n := AbsoluteValue.map_pow _ a n

theorem coreIdentity_13 (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.numberFieldHeightOneSpectrum w (a - b) = Core.numberFieldHeightOneSpectrum w (b - a) := AbsoluteValue.map_sub _ a b

end Abs

theorem hTFactorialIdentity : NumberFieldHeightOneSpectrum_34 := by
  intro F _ _ w y q μ T' c hT' ht wittVector_119
  rw [factorialIdentity_13 y q μ (T' + μ) c (by omega) ht]
  refine coreLeB w _ _ _ (by positivity) fun i _ => ?_
  obtain ⟨-, -, -, hE⟩ := wittVector_119
  have hEi := hE (IsogenyEstimates.M.powerSeries_7 i) (by fin_cases i <;> simp [IsogenyEstimates.M.powerSeries_7])
  have addBoundCls : 0 < Core.numberFieldHeightOneSpectrum w (q 0 - y 0) := AbsoluteValue.pos _ ht
  rw [coreIdentity_15, coreIdentity_4, coreIdentity_7, div_le_iff₀ (pow_pos addBoundCls _), ← pow_add]
  have hc : Core.numberFieldHeightOneSpectrum w ((c : F) ^ (i.val + 1) * (μ.factorial : F)) ≤ 1 := by
    have : (c : F) ^ (i.val + 1) * (μ.factorial : F) = ((c ^ (i.val + 1) * μ.factorial : ℕ) : F) := by
      push_cast; ring
    rw [this]; exact coreLeOne_4 w _
  calc _ ≤ 1 * Core.numberFieldHeightOneSpectrum w (q 0 - y 0) ^ (T' + μ) :=
        mul_le_mul hc hEi (AbsoluteValue.nonneg _ _) zero_le_one
    _ = _ := one_mul _

section adicAbvAddLeMax_3
variable {F : Type*} [Field F] [NumberField F]

theorem coreLeOne (w : HeightOneSpectrum (𝓞 F)) (x : F) (h : w.valuation F x ≤ 1) :
    Core.numberFieldHeightOneSpectrum w x ≤ 1 := by
  have h1 := (WithZeroMulInt.toNNReal_le_one_iff
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)).2 h
  show (NumberField.HeightOneSpectrum.adicAbv F w) x ≤ 1
  rw [NumberField.HeightOneSpectrum.adicAbv_def]
  exact_mod_cast h1

theorem coreLeOne_2 (w : HeightOneSpectrum (𝓞 F)) (z : Fin 10 → F) (hz : ∀ i, Core.numberFieldHeightOneSpectrum w (z i) ≤ 1)
    (P : MvPolynomialCarrier_2) : Core.numberFieldHeightOneSpectrum w (aeval z P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using coreLeOne_6 w a
  | add p r hp hr =>
    rw [map_add]
    exact (NumberField.HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le hp hr)
  | mul_X p i hp =>
    rw [map_mul, aeval_X, coreIdentity_4]
    exact mul_le_one₀ hp (AbsoluteValue.nonneg _ _) (hz i)

theorem coreLeOne_3 (w : HeightOneSpectrum (𝓞 F)) (z : Fin 10 → F) (hz : ∀ i, Core.numberFieldHeightOneSpectrum w (z i) ≤ 1)
    (p : Polynomial MvPolynomialCarrier_2) (t : F) (ht : Core.numberFieldHeightOneSpectrum w t ≤ 1) : Core.numberFieldHeightOneSpectrum w (p.eval₂ (ev z) t) ≤ 1 := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine coreLeB w _ _ _ zero_le_one fun n _ => ?_
  rw [coreIdentity_4, coreIdentity_7]
  exact mul_le_one₀ (coreLeOne_2 w z hz _) (pow_nonneg (AbsoluteValue.nonneg _ _) _) (pow_le_one₀ (AbsoluteValue.nonneg _ _) ht)

theorem coreBound_3 (w : HeightOneSpectrum (𝓞 F)) (a b : F) (ha : Core.numberFieldHeightOneSpectrum w a ≤ 1)
    (hb : Core.numberFieldHeightOneSpectrum w b ≤ 1) (i : ℕ) : Core.numberFieldHeightOneSpectrum w (a ^ i - b ^ i) ≤ Core.numberFieldHeightOneSpectrum w (a - b) := by
  rw [← geom_sum₂_mul, coreIdentity_4]
  have : Core.numberFieldHeightOneSpectrum w (∑ j ∈ Finset.range i, a ^ j * b ^ (i - 1 - j)) ≤ 1 := by
    refine coreLeB w _ _ _ zero_le_one fun j _ => ?_
    rw [coreIdentity_4, coreIdentity_7, coreIdentity_7]
    exact mul_le_one₀ (pow_le_one₀ (AbsoluteValue.nonneg _ _) ha) (pow_nonneg (AbsoluteValue.nonneg _ _) _)
      (pow_le_one₀ (AbsoluteValue.nonneg _ _) hb)
  calc _ ≤ 1 * Core.numberFieldHeightOneSpectrum w (a - b) := mul_le_mul_of_nonneg_right this (AbsoluteValue.nonneg _ _)
    _ = _ := one_mul _

end adicAbvAddLeMax_3

section AlgImpl
variable {F : Type*} [Field F]

theorem rangeEqZero_31 (k : ℕ) (b : ℕ → F) (AddSubgroupMatrixWIdentityData V s : F) (hs : s ≠ 0)
    (h : ∑ n ∈ Finset.range (k + 1), b n * s ^ n * V ^ (k - n) = 0) :
    ∑ i ∈ Finset.range (k + 1), b (k - i) * AddSubgroupMatrixWIdentityData ^ (k - i) * (AddSubgroupMatrixWIdentityData * V / s) ^ i = 0 := by
  have hsk : s ^ k ≠ 0 := pow_ne_zero _ hs
  have key : s ^ k * ∑ i ∈ Finset.range (k + 1), b (k - i) * AddSubgroupMatrixWIdentityData ^ (k - i) * (AddSubgroupMatrixWIdentityData * V / s) ^ i =
      AddSubgroupMatrixWIdentityData ^ k * ∑ n ∈ Finset.range (k + 1), b n * s ^ n * V ^ (k - n) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_range_reflect (fun n => AddSubgroupMatrixWIdentityData ^ k * (b n * s ^ n * V ^ (k - n)))]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
    have e1 : k + 1 - 1 - i = k - i := by omega
    have e2 : k - (k - i) = i := by omega
    have e3Impl : s ^ k = s ^ (k - i) * s ^ i := by rw [← pow_add]; congr 1; omega
    have e4 : AddSubgroupMatrixWIdentityData ^ k = AddSubgroupMatrixWIdentityData ^ (k - i) * AddSubgroupMatrixWIdentityData ^ i := by rw [← pow_add]; congr 1; omega
    simp only [e1, e2]
    rw [e3Impl, e4, div_pow, mul_pow]
    field_simp
  rw [h, mul_zero] at key
  exact (mul_eq_zero.1 key).resolve_left hsk

theorem bindIdentity_6 (ξ x : Fin 10 → F) (lam : Fin 10 → MvPolynomialCarrier_2) (hx : ∀ i, aeval ξ (lam i) = x i) :
    (ev ξ).comp (bind₁ lam : MvPolynomialCarrier_2 →ₐ[ℤ] MvPolynomialCarrier_2).toRingHom = ev x := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [ev]
  · intro i; simp [ev, hx]

theorem lamEqFactorial_3 (ξ x : Fin 10 → F) (lam : Fin 10 → MvPolynomialCarrier_2) (hx : ∀ i, aeval ξ (lam i) = x i)
    (μ T' c : ℕ) (N PpImpl : Polynomial MvPolynomialCarrier_2) (α β' : MvPolynomialCarrier_2) (t : F) :
    ((polynomialInProof_12 lam μ T' c N PpImpl α β').map (ev ξ)).eval t =
      (((T' + μ).factorial : F) ^ PpImpl.natDegree) * aeval ξ α * (N.map (ev ξ)).eval t +
        aeval ξ β' * ∑ i ∈ Finset.range (PpImpl.natDegree + 1), aeval ξ (PpImpl.coeff (PpImpl.natDegree - i)) *
          ((T' + μ).factorial : F) ^ (PpImpl.natDegree - i) *
          (t * (polynomialInProof_16 μ (T' + μ) c).eval₂ (ev x) t) ^ i := by
  have hb : ((polynomialInProof_16 μ (T' + μ) c).map (bind₁ lam)).map (ev ξ) = (polynomialInProof_16 μ (T' + μ) c).map (ev x) := by
    rw [Polynomial.map_map]
    congr 1
    exact bindIdentity_6 ξ x lam hx
  simp only [polynomialInProof_12, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sum,
    Polynomial.map_pow, Polynomial.map_X, hb, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_map]
  simp [ev]

end AlgImpl

theorem lamHcong_2 : NumberFieldHeightOneSpectrum_54 := by
  intro F _ _ w y q ξ lam hx hξ μ T' c N PpImpl α β' ht hN hP hcong
  have hCoreIdentity_2 : ∀ i, Core.numberFieldHeightOneSpectrum w (ξ i) ≤ 1 := fun i => coreLeOne w _ (hξ i)
  have hxa : ∀ i, Core.numberFieldHeightOneSpectrum w (appendInProof y q i) ≤ 1 := fun i => by rw [← hx i]; exact coreLeOne_2 w ξ hCoreIdentity_2 _
  have addBoundCls : Core.numberFieldHeightOneSpectrum w (q 0 - y 0) ≤ 1 := by rw [← aevalEqSub_2 y q]; exact coreLeOne_2 w _ hxa _
  set t := q 0 - y 0 with adicAbvAddLeMax_2
  set B := (polynomialInProof_16 μ (T' + μ) c).eval₂ (ev (appendInProof y q)) t with maxInProof_117
  set V := aeval (appendInProof y q) (factorialMvPolynomial_3 μ c) with aevalAppend
  set k := PpImpl.natDegree with hk
  set AddSubgroupMatrixWIdentityData : F := ((T' + μ).factorial : F) with supportInProof_11
  have hOneLePow : Core.numberFieldHeightOneSpectrum w (t * B) ≤ 1 := by
    rw [coreIdentity_4]
    exact mul_le_one₀ addBoundCls (AbsoluteValue.nonneg _ _) (coreLeOne_3 w _ hxa _ t addBoundCls)
  have htT : Core.numberFieldHeightOneSpectrum w t ^ T' ≤ 1 := pow_le_one₀ (AbsoluteValue.nonneg _ _) addBoundCls
  have hua : Core.numberFieldHeightOneSpectrum w (AddSubgroupMatrixWIdentityData * V / t ^ μ) ≤ 1 := by
    have : AddSubgroupMatrixWIdentityData * V / t ^ μ = (AddSubgroupMatrixWIdentityData * V / t ^ μ - t * B) + t * B := by ring
    rw [this]
    exact (NumberField.HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le (hcong.trans htT) hOneLePow)
  have hS0 := rangeEqZero_31 k (fun n => aeval ξ (PpImpl.coeff n)) AddSubgroupMatrixWIdentityData V (t ^ μ) (pow_ne_zero _ ht) hP
  rw [lamEqFactorial_3 ξ (appendInProof y q) lam hx, hN, mul_zero, zero_add, coreIdentity_4]
  refine (mul_le_of_le_one_left (AbsoluteValue.nonneg _ _) (coreLeOne_2 w ξ hCoreIdentity_2 β')).trans ?_
  rw [← sub_zero (∑ i ∈ Finset.range (k + 1), _), ← hS0, ← Finset.sum_sub_distrib]
  refine coreLeB w _ _ _ (pow_nonneg (AbsoluteValue.nonneg _ _) _) fun i _ => ?_
  rw [← mul_sub, coreIdentity_4]
  have h1 : Core.numberFieldHeightOneSpectrum w (aeval ξ (PpImpl.coeff (k - i)) * AddSubgroupMatrixWIdentityData ^ (k - i)) ≤ 1 := by
    rw [coreIdentity_4, coreIdentity_7]
    exact mul_le_one₀ (coreLeOne_2 w ξ hCoreIdentity_2 _) (pow_nonneg (AbsoluteValue.nonneg _ _) _)
      (pow_le_one₀ (AbsoluteValue.nonneg _ _) (coreLeOne_4 w _))
  have h2 : Core.numberFieldHeightOneSpectrum w ((t * B) ^ i - (AddSubgroupMatrixWIdentityData * V / t ^ μ) ^ i) ≤ Core.numberFieldHeightOneSpectrum w t ^ T' := by
    refine (coreBound_3 w _ _ hOneLePow hua i).trans ?_
    rw [coreIdentity_13]
    exact hcong
  calc _ ≤ 1 * Core.numberFieldHeightOneSpectrum w t ^ T' := mul_le_mul h1 h2 (AbsoluteValue.nonneg _ _) zero_le_one
    _ = _ := one_mul _

end
end IsogenyEstimates.X.AdicAbvAddLeMaxMaxSynthPendingTheory

namespace IsogenyEstimates.X

theorem adicAbvAddLeMax : IsogenyEstimates.X.NumberFieldHeightOneSpectrum_34 := IsogenyEstimates.X.AdicAbvAddLeMaxMaxSynthPendingTheory.hTFactorialIdentity

theorem lamHcong : IsogenyEstimates.X.NumberFieldHeightOneSpectrum_54 := IsogenyEstimates.X.AdicAbvAddLeMaxMaxSynthPendingTheory.lamHcong_2

end IsogenyEstimates.X
