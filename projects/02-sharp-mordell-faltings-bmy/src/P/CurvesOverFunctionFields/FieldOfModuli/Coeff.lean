import P.CurvesOverFunctionFields.FieldOfModuli.TrdegFrame
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

noncomputable section

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli

namespace TDerivativeEqUTRealCosTheory

open Polynomial.Chebyshev Real

theorem dvdAddRightDvdMulRightEq {a b i j : ℕ} (ha : 1 ≤ a) (hab : a.Coprime b) (hj : j ≤ a)
    (h : a * i + b * j = a * b) : (i = b ∧ j = 0) ∨ (i = 0 ∧ j = a) := by
  have h1 : a ∣ b * j := (Nat.dvd_add_right (dvd_mul_right a i)).mp (h ▸ dvd_mul_right a b)
  obtain ⟨m, rfl⟩ := hab.dvd_of_dvd_mul_left h1
  have hm : m ≤ 1 := by
    by_contra hm
    have : a * 2 ≤ a * m := Nat.mul_le_mul_left a (by omega)
    omega
  interval_cases m
  · left
    rw [mul_zero, mul_zero, add_zero] at h
    exact ⟨Nat.eq_of_mul_eq_mul_left (by omega) h, rfl⟩
  · right
    have e : b * (a * 1) = a * b := by ring
    have : a * i = 0 := by omega
    rcases Nat.mul_eq_zero.mp this with h0 | h0
    · omega
    · exact ⟨h0, by ring⟩

theorem cardEqAdd_15 {a b : ℕ} (ha : 1 ≤ a) (hab : a.Coprime b) :
    2 * (finitePlaceEqFinrank a b).card = (a + 1) * (b + 1) := by
  classical
  set S := Finset.range (b + 1) ×ˢ Finset.range (a + 1) with hS
  set L := S.filter fun p => a * p.1 + b * p.2 < a * b with hL
  set G := S.filter fun p => a * b < a * p.1 + b * p.2 with hG
  set E := S.filter fun p => a * p.1 + b * p.2 = a * b with hE
  have hEcImpl : E.card = 2 := by
    have : E = {(b, 0), (0, a)} := by
      ext ⟨i, j⟩
      simp only [hE, hS, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hi, hj⟩, h⟩
        exact dvdAddRightDvdMulRightEq ha hab (by omega) h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, by ring⟩
        · exact ⟨⟨by omega, by omega⟩, by ring⟩
    rw [this, Finset.card_insert_of_notMem, Finset.card_singleton]
    simp only [Finset.mem_singleton, Prod.mk.injEq, not_and]
    intro _
    omega
  have hs : ∀ i j, i ≤ b → j ≤ a → a * (b - i) + a * i = a * b ∧ b * (a - j) + b * j = a * b := by
    intro i j hi hj
    constructor
    · rw [← Nat.mul_add, Nat.sub_add_cancel hi]
    · rw [← Nat.mul_add, Nat.sub_add_cancel hj, mul_comm]
  have monicInProof_37 : L.card = G.card := by
    apply Finset.card_nbij' (fun p => (b - p.1, a - p.2)) (fun p => (b - p.1, a - p.2))
    · intro p hp
      simp only [hL, hG, hS, Finset.coe_filter, Finset.mem_product, Finset.mem_range,
        Set.mem_ofPred_eq] at hp ⊢
      obtain ⟨h1, h2⟩ := hs p.1 p.2 (by omega) (by omega)
      omega
    · intro p hp
      simp only [hL, hG, hS, Finset.coe_filter, Finset.mem_product, Finset.mem_range,
        Set.mem_ofPred_eq] at hp ⊢
      obtain ⟨h1, h2⟩ := hs p.1 p.2 (by omega) (by omega)
      omega
    · intro p hp
      simp only [hL, hS, Finset.coe_filter, Finset.mem_product, Finset.mem_range,
        Set.mem_ofPred_eq] at hp
      exact Prod.ext (by simp only; omega) (by simp only; omega)
    · intro p hp
      simp only [hG, hS, Finset.coe_filter, Finset.mem_product, Finset.mem_range,
        Set.mem_ofPred_eq] at hp
      exact Prod.ext (by simp only; omega) (by simp only; omega)
  have hsplit : S.card = L.card + G.card + E.card := by
    have h1 : L.card + (S.filter fun p : ℕ × ℕ => ¬ a * p.1 + b * p.2 < a * b).card = S.card :=
      Finset.card_filter_add_card_filter_not _
    have h2 := Finset.card_filter_add_card_filter_not
      (s := S.filter fun p : ℕ × ℕ => ¬ a * p.1 + b * p.2 < a * b)
      (fun p : ℕ × ℕ => a * b < a * p.1 + b * p.2)
    rw [Finset.filter_filter, Finset.filter_filter] at h2
    have e1 : (S.filter fun p : ℕ × ℕ => ¬ a * p.1 + b * p.2 < a * b ∧
        a * b < a * p.1 + b * p.2) = G :=
      Finset.filter_congr fun p _ => by omega
    have e2 : (S.filter fun p : ℕ × ℕ => ¬ a * p.1 + b * p.2 < a * b ∧
        ¬ a * b < a * p.1 + b * p.2) = E :=
      Finset.filter_congr fun p _ => by omega
    rw [e1, e2] at h2
    omega
  have hbelow : finitePlaceEqFinrank a b = insert (b, 0) L := by
    ext ⟨i, j⟩
    simp only [finitePlaceEqFinrank, hL, hS, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_insert, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hi, hj⟩, h⟩
      rcases Nat.lt_or_ge (a * i + b * j) (a * b) with h' | h'
      · exact Or.inr ⟨⟨hi, by omega⟩, h'⟩
      · left
        rcases dvdAddRightDvdMulRightEq ha hab (i := i) (j := j) (by omega) (by omega) with h'' | h''
        · exact h''
        · omega
    · rintro (⟨rfl, rfl⟩ | ⟨⟨hi, hj⟩, h⟩)
      · exact ⟨⟨by omega, by omega⟩, by simp⟩
      · refine ⟨⟨hi, ?_⟩, h.le⟩
        by_contra hjaImpl
        have e : j = a := by omega
        subst e
        have : b * j = j * b := mul_comm _ _
        omega
  have hnot : (b, 0) ∉ L := by simp [hL]
  have hSc : S.card = (b + 1) * (a + 1) := by simp [hS]
  rw [hbelow, Finset.card_insert_of_notMem hnot, mul_comm (a + 1)]
  omega

def coeffInProof_33 (a b : ℕ) (p : ℕ × ℕ) : ℂ :=
  ((2 : ℂ) ^ (a - 1))⁻¹ * ((if p.1 = 0 then (T ℂ (a : ℤ)).coeff p.2 else 0) -
    (if p.2 = 0 then (T ℂ (b : ℤ)).coeff p.1 else 0))

theorem coeffEqPow_7 (n : ℕ) : (T ℂ (n : ℤ)).coeff n = 2 ^ (n - 1) := by
  have h := leadingCoeff_T ℂ (n : ℤ)
  rw [Polynomial.leadingCoeff, natDegree_T] at h
  simpa using h

theorem sumEqRange_8 (a b : ℕ) (f : ℕ → MvPolynomial (Fin 2) ℂ) :
    ∑ p ∈ finitePlaceEqFinrank a b, (if p.1 = 0 then f p.2 else 0) = ∑ j ∈ Finset.range a, f j := by
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (fun p => p.2) (fun j => (0, j))
  · intro p hp
    simp only [finitePlaceEqFinrank, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    simpa using hp.1.1.2
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [finitePlaceEqFinrank, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨⟨by omega, hj⟩, ?_⟩, by simp⟩
    have : b * j ≤ b * a := Nat.mul_le_mul_left b hj.le
    rw [mul_comm b a] at this
    simpa using this
  · intro p hp
    simp only [finitePlaceEqFinrank, Finset.mem_filter] at hp
    exact Prod.ext hp.2.symm rfl
  · intro j _
    rfl
  · intro p _
    rfl

theorem sumEqRange_7 {a b : ℕ} (ha : 1 ≤ a) (f : ℕ → MvPolynomial (Fin 2) ℂ) :
    ∑ p ∈ finitePlaceEqFinrank a b, (if p.2 = 0 then f p.1 else 0) = ∑ i ∈ Finset.range (b + 1), f i := by
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (fun p => p.1) (fun i => (i, 0))
  · intro p hp
    simp only [finitePlaceEqFinrank, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    simpa using hp.1.1.1
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp only [finitePlaceEqFinrank, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨⟨hi, by omega⟩, ?_⟩, by simp⟩
    have : a * i ≤ a * b := Nat.mul_le_mul_left a (by omega)
    simpa using this
  · intro p hp
    simp only [finitePlaceEqFinrank, Finset.mem_filter] at hp
    exact Prod.ext rfl hp.2.symm
  · intro i _
    rfl
  · intro p _
    rfl

theorem coeffEqMvPolynomial_12 {a b : ℕ} (ha : 1 ≤ a) :
    finsuppEqAdd a b (coeffInProof_33 a b) = MvPolynomial.C ((2 : ℂ) ^ (a - 1))⁻¹ *
      (Polynomial.aeval (MvPolynomial.X 1) (T ℂ (a : ℤ)) -
        Polynomial.aeval (MvPolynomial.X 0) (T ℂ (b : ℤ))) := by
  have hsum : finsuppEqAdd a b (coeffInProof_33 a b) =
      MvPolynomial.X 1 ^ a + MvPolynomial.C ((2 : ℂ) ^ (a - 1))⁻¹ *
      (∑ j ∈ Finset.range a, MvPolynomial.C ((T ℂ (a : ℤ)).coeff j) * MvPolynomial.X 1 ^ j -
        ∑ i ∈ Finset.range (b + 1),
          MvPolynomial.C ((T ℂ (b : ℤ)).coeff i) * MvPolynomial.X 0 ^ i) := by
    rw [finsuppEqAdd]
    congr 1
    have e1 := sumEqRange_8 a b
      (fun j => MvPolynomial.C ((T ℂ (a : ℤ)).coeff j) * MvPolynomial.X 1 ^ j)
    have e2 := sumEqRange_7 (b := b) ha
      (fun i => MvPolynomial.C ((T ℂ (b : ℤ)).coeff i) * MvPolynomial.X 0 ^ i)
    rw [← e1, ← e2, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    obtain ⟨i, j⟩ := p
    simp only [coeffInProof_33]
    split_ifs with h1 h2 h2 <;> simp only [h1, h2, map_sub, map_mul, map_zero, pow_zero] <;> ring
  have hEqInProof_37 : Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) (T ℂ (a : ℤ)) =
      ∑ j ∈ Finset.range a, MvPolynomial.C ((T ℂ (a : ℤ)).coeff j) * MvPolynomial.X 1 ^ j +
        MvPolynomial.C ((2 : ℂ) ^ (a - 1)) * MvPolynomial.X 1 ^ a := by
    rw [Polynomial.aeval_eq_sum_range, natDegree_T, Int.natAbs_natCast, Finset.sum_range_succ,
      coeffEqPow_7]
    simp only [MvPolynomial.smul_eq_C_mul]
  have hEqInProof_35 : Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) (T ℂ (b : ℤ)) =
      ∑ i ∈ Finset.range (b + 1),
        MvPolynomial.C ((T ℂ (b : ℤ)).coeff i) * MvPolynomial.X 0 ^ i := by
    rw [Polynomial.aeval_eq_sum_range, natDegree_T, Int.natAbs_natCast]
    simp only [MvPolynomial.smul_eq_C_mul]
  have hk : ((2 : ℂ) ^ (a - 1))⁻¹ * 2 ^ (a - 1) = 1 := inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)
  have hlead : MvPolynomial.C ((2 : ℂ) ^ (a - 1))⁻¹ *
      (MvPolynomial.C ((2 : ℂ) ^ (a - 1)) * MvPolynomial.X 1 ^ a) =
        (MvPolynomial.X 1 ^ a : MvPolynomial (Fin 2) ℂ) := by
    rw [← mul_assoc, ← MvPolynomial.C_mul, hk, MvPolynomial.C_1, one_mul]
  rw [hsum, hEqInProof_37, hEqInProof_35]
  simp only [mul_sub, mul_add, hlead]
  ring

theorem evalEqPolynomial_4 {n i : ℕ} (hi : 0 < i) (hinImpl : i < n) :
    (T ℂ (n : ℤ)).eval ((Real.cos (i * π / n) : ℝ) : ℂ) = (-1) ^ i ∧
      (Polynomial.derivative (T ℂ (n : ℤ))).eval ((Real.cos (i * π / n) : ℝ) : ℂ) = 0 := by
  have hn0Impl : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn : (n : ℝ) ≠ 0 := hn0Impl.ne'
  have hθ : 0 < (i : ℝ) * π / n := div_pos (mul_pos (by exact_mod_cast hi) Real.pi_pos) hn0Impl
  have hMulEqFieldSimp_6 : (n : ℝ) * (i * π / n) = i * π := by field_simp
  have hmapImpl : T ℂ (n : ℤ) = (T ℝ (n : ℤ)).map (algebraMap ℝ ℂ) := (map_T _ _).symm
  have hlt : (i : ℝ) * π / n < π := by
    rw [div_lt_iff₀ hn0Impl]
    have : (i : ℝ) < n := by exact_mod_cast hinImpl
    nlinarith [Real.pi_pos]
  have sinInProof_5 : Real.sin (i * π / n) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ hlt).ne'
  constructor
  · rw [hmapImpl, Polynomial.eval_map, ← Complex.coe_algebraMap, Polynomial.eval₂_at_apply,
      T_real_cos]
    push_cast
    rw [hMulEqFieldSimp_6, Real.cos_nat_mul_pi]
    simp
  · rw [hmapImpl, Polynomial.derivative_map, Polynomial.eval_map, ← Complex.coe_algebraMap,
      Polynomial.eval₂_at_apply, T_derivative_eq_U]
    have hU := U_real_cos (i * π / n) ((n : ℤ) - 1)
    push_cast at hU
    rw [sub_add_cancel, hMulEqFieldSimp_6, Real.sin_nat_mul_pi] at hU
    have hU0Impl := (mul_eq_zero.mp hU).resolve_right sinInProof_5
    simp [hU0Impl]

theorem mvPolynomialEqEval_8 (p : Fin 2 → ℂ) (i : Fin 2) (q : Polynomial ℂ) :
    MvPolynomial.eval p (Polynomial.aeval (MvPolynomial.X i) q) = q.eval (p i) := by
  rw [← MvPolynomial.aeval_eq_eval, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X,
    Polynomial.coe_aeval_eq_eval]

theorem mvPolynomialEqPolynomial_29 (i j : Fin 2) (q : Polynomial ℂ) :
    MvPolynomial.pderiv i (Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin 2) ℂ) q) =
      Polynomial.aeval (MvPolynomial.X j) (Polynomial.derivative q) *
        MvPolynomial.pderiv i (MvPolynomial.X j) := by
  rw [Derivation.map_aeval, smul_eq_mul]

theorem coeffCos {a b i j : ℕ} (ha : 1 ≤ a) (hi : 0 < i) (hib : i < b) (hj : 0 < j)
    (hjaImpl : j < a) (hij : i % 2 = j % 2) :
    MvPolynomialEvalCondition_17 (finsuppEqAdd a b (coeffInProof_33 a b))
      ![((Real.cos (i * π / b) : ℝ) : ℂ), ((Real.cos (j * π / a) : ℝ) : ℂ)] := by
  obtain ⟨hEqInProof_35, hEdges_2⟩ := evalEqPolynomial_4 hi hib
  obtain ⟨hEqInProof_37, hHaIdentity_3⟩ := evalEqPolynomial_4 hj hjaImpl
  have hpowImpl : ((-1 : ℂ)) ^ i = (-1) ^ j := by
    rw [← Nat.mod_add_div i 2, ← Nat.mod_add_div j 2, hij, pow_add, pow_add, pow_mul, pow_mul]
    simp
  rw [coeffEqMvPolynomial_12 ha]
  refine ⟨?_, fun k => ?_⟩
  · simp only [map_mul, map_sub, mvPolynomialEqEval_8, Matrix.cons_val_zero, Matrix.cons_val_one,
      hEqInProof_37, hEqInProof_35, hpowImpl, sub_self, mul_zero]
  · have h01Impl : MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) = 0 :=
      MvPolynomial.pderiv_X_of_ne (by decide)
    have h10Impl : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) = 0 :=
      MvPolynomial.pderiv_X_of_ne (by decide)
    rw [MvPolynomial.pderiv_C_mul, map_sub, mvPolynomialEqPolynomial_29, mvPolynomialEqPolynomial_29]
    fin_cases k
    · simp only [Fin.zero_eta, h01Impl, MvPolynomial.pderiv_X_self, mul_zero, mul_one, zero_sub,
        map_mul, map_neg, mvPolynomialEqEval_8, Matrix.cons_val_zero, hEdges_2, neg_zero]
    · simp only [Fin.mk_one, h10Impl, MvPolynomial.pderiv_X_self, mul_zero, mul_one, sub_zero,
        map_mul, mvPolynomialEqEval_8, Matrix.cons_val_one, Matrix.cons_val_zero, hHaIdentity_3]

theorem iIdentity_26 {n i i' : ℕ} (hn : 0 < n) (hi : i ≤ n) (hi' : i' ≤ n)
    (h : Real.cos (i * π / n) = Real.cos (i' * π / n)) : i = i' := by
  have hn0Impl : (0 : ℝ) < n := by exact_mod_cast hn
  have hn' : (n : ℝ) ≠ 0 := hn0Impl.ne'
  have hmem : ∀ m : ℕ, m ≤ n → (m : ℝ) * π / n ∈ Set.Icc 0 π := by
    intro m hm
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hn0Impl]
    have : (m : ℝ) ≤ n := by exact_mod_cast hm
    nlinarith [Real.pi_pos]
  have e := Real.injOn_cos (hmem i hi) (hmem i' hi') h
  rw [div_left_inj' hn', mul_left_inj' Real.pi_ne_zero] at e
  exact_mod_cast e

theorem mulLeIcc {a b : ℕ} (hab : a.Coprime b) :
    (a - 1) * (b - 1) ≤ 2 * ((Finset.Icc 1 (b - 1) ×ˢ Finset.Icc 1 (a - 1)).filter
      fun q : ℕ × ℕ => q.1 % 2 = q.2 % 2).card := by
  set Q := Finset.Icc 1 (b - 1) ×ˢ Finset.Icc 1 (a - 1) with hQEqAdd
  have hQ : Q.card = (b - 1) * (a - 1) := by
    rw [hQEqAdd, Finset.card_product, Nat.card_Icc, Nat.card_Icc]
    congr 1
  have h1 := Finset.card_filter_add_card_filter_not (s := Q)
    (fun q : ℕ × ℕ => q.1 % 2 = q.2 % 2)
  have h2 : (Q.filter fun q : ℕ × ℕ => ¬ q.1 % 2 = q.2 % 2).card ≤
      (Q.filter fun q : ℕ × ℕ => q.1 % 2 = q.2 % 2).card := by
    rcases Nat.even_or_odd a with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hb : b % 2 = 1 := by
        by_contra hb
        have h2aImpl : 2 ∣ a := ⟨r, by omega⟩
        have h2b : 2 ∣ b := ⟨b / 2, by omega⟩
        have := Nat.dvd_gcd h2aImpl h2b
        rw [hab.gcd_eq_one] at this
        omega
      apply Finset.card_le_card_of_injOn (fun q => (b - q.1, q.2))
      · intro q hq
        simp only [hQEqAdd, Finset.coe_filter, Finset.mem_product, Finset.mem_Icc,
          Set.mem_ofPred_eq] at hq ⊢
        omega
      · intro q hq q' hq' h
        simp only [hQEqAdd, Finset.coe_filter, Finset.mem_product, Finset.mem_Icc,
          Set.mem_ofPred_eq, Prod.mk.injEq] at hq hq' h
        exact Prod.ext (by omega) h.2
    · apply Finset.card_le_card_of_injOn (fun q => (q.1, a - q.2))
      · intro q hq
        simp only [hQEqAdd, Finset.coe_filter, Finset.mem_product, Finset.mem_Icc,
          Set.mem_ofPred_eq] at hq ⊢
        omega
      · intro q hq q' hq' h
        simp only [hQEqAdd, Finset.coe_filter, Finset.mem_product, Finset.mem_Icc,
          Set.mem_ofPred_eq, Prod.mk.injEq] at hq hq' h
        exact Prod.ext h.1 (by omega)
  rw [mul_comm]
  omega

end TDerivativeEqUTRealCosTheory

open TDerivativeEqUTRealCosTheory Real in
theorem onePointZMod_22 : ArithmeticSubringConditionCondition_10 := by
  unfold ArithmeticSubringConditionCondition_10 CoprimeCardCondition
  intro a b ha hb hab
  refine ⟨?_, ?_⟩
  · rw [cardEqAdd_15 (by omega) hab]
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  · classical
    set P := (Finset.Icc 1 (b - 1) ×ˢ Finset.Icc 1 (a - 1)).filter
      fun q : ℕ × ℕ => q.1 % 2 = q.2 % 2 with hP
    let pt : ℕ × ℕ → Fin 2 → ℂ := fun q =>
      ![((Real.cos (q.1 * π / b) : ℝ) : ℂ), ((Real.cos (q.2 * π / a) : ℝ) : ℂ)]
    have hinj : Set.InjOn pt P := by
      intro q hq q' hq' h
      simp only [hP, Finset.coe_filter, Finset.mem_product, Finset.mem_Icc,
        Set.mem_ofPred_eq] at hq hq'
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_inj] at h0 h1
      exact Prod.ext (iIdentity_26 (by omega) (by omega) (by omega) h0)
        (iIdentity_26 (by omega) (by omega) (by omega) h1)
    refine ⟨coeffInProof_33 a b, P.image pt, ?_, ?_, ?_⟩
    · have hb0Impl : b ≠ 0 := by omega
      simp only [coeffInProof_33, hb0Impl, ↓reduceIte, coeffEqPow_7]
      exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ two_ne_zero))
        (by simp)
    · rw [Finset.card_image_of_injOn hinj]
      exact mulLeIcc hab
    · intro z hz
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
      simp only [hP, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
      exact coeffCos (by omega) (by omega) (by omega) (by omega) (by omega) hq.2

end Arithmetic.FunctionFieldCurves.FieldOfModuli
