import Mathlib.LinearAlgebra.Lagrange
import P.EffectiveHeightBounds.LinearRecurrences.ValueNonnegLogBound
import P.EffectiveHeightBounds.LinearRecurrences.AddDivDivLeDivOfNonnegRight
import P.EffectiveHeightBounds.LinearRecurrences.HeightIdentity
import P.EffectiveHeightBounds.LinearRecurrences.HeightLogHeight

noncomputable section

namespace Arithmetic.Roth.Positivity

open Arithmetic.Roth.Subspace Polynomial

private theorem logLeOne_7 : Real.log 2 ≤ 1 :=
  Real.log_two_lt_d9.le.trans (by norm_num)

private theorem logLeSubOneOfPosLe {K : Type} [Field K] [NumberField K] (z : ℤ) :
    formHeightInProof (z : K) ≤ |(z : ℝ)| := by
  have h1 := (valueNonnegLogBound K).2.2.2.1 z
  have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < |(z : ℝ)| + 1)
  linarith

private theorem formHeightLeM {K : Type} [Field K] [NumberField K] (m : ℕ) :
    formHeightInProof (m : K) ≤ m := by
  have h := logLeSubOneOfPosLe (K := K) (m : ℤ)
  simpa using h

private theorem formHeightLeM_2 {K : Type} [Field K] [NumberField K] (m : ℕ) :
    formHeightInProof (-(m : K)) ≤ m := by
  have h := logLeSubOneOfPosLe (K := K) (-(m : ℤ))
  simpa using h

private theorem mulLeAdd_69 {K : Type} [Field K] [NumberField K] (a b : K) :
    formHeightInProof (a * b) ≤ formHeightInProof a + formHeightInProof b :=
  (addDivDivLeDivOfNonnegRight heightIdentity_3 K a b).1

private theorem addLeLog_24 {K : Type} [Field K] [NumberField K] (a b : K) :
    formHeightInProof (a + b) ≤ formHeightInProof a + formHeightInProof b + Real.log 2 :=
  (addDivDivLeDivOfNonnegRight heightIdentity_3 K a b).2

private theorem powEqMul_87 {K : Type} [Field K] [NumberField K] (a : K) (l : ℕ) :
    formHeightInProof (a ^ l) = l * formHeightInProof a := by
  have h := heightLogHeight_3 heightIdentity_3 K a (l : ℤ)
  simpa using h

private theorem heightIdentityEq {K : Type} [Field K] [NumberField K] (a : K) :
    formHeightInProof a⁻¹ = formHeightInProof a := by
  simpa using heightLogHeight_3 heightIdentity_3 K a (-1)

def arithmeticRoth_67 (E h n : ℕ) : ℕ := (E + 1) * (h + E * n + 1)

theorem evalBoundInProof_14 {K : Type} [Field K] [NumberField K] {p : K[X]} {E h n j : ℕ}
    (hdegImpl : p.natDegree ≤ E) (hh : ∀ l, formHeightInProof (p.coeff l) ≤ h) (hj : j ≤ n) :
    formHeightInProof (p.eval (j : K)) ≤ arithmeticRoth_67 E h n := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdegImpl)]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  have htermImpl : ∀ l ∈ Finset.range (E + 1),
      formHeightInProof (p.coeff l * (j : K) ^ l) ≤ (h : ℝ) + E * n := by
    intro l hl
    have hl' : (l : ℝ) ≤ E := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h1 := mulLeAdd_69 (p.coeff l) ((j : K) ^ l)
    rw [powEqMul_87] at h1
    have h2 := formHeightLeM (K := K) j
    have h3 : (l : ℝ) * formHeightInProof (j : K) ≤ E * n :=
      mul_le_mul hl' (h2.trans hj') ((valueNonnegLogBound K).2.2.1 _) (Nat.cast_nonneg E)
    linarith [hh l]
  have hsum := (valueNonnegLogBound K).1 ℕ (Finset.range (E + 1))
    (fun l => p.coeff l * (j : K) ^ l)
  have hle := Finset.sum_le_sum htermImpl
  beta_reduce at hsum hle
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle hsum
  have differentiableOnEqExp : ((E : ℝ) + 1) * Real.log 2 ≤ (E : ℝ) + 1 :=
    mul_le_of_le_one_right (by positivity) logLeOne_7
  unfold arithmeticRoth_67
  push_cast at hle hsum ⊢
  linarith

private theorem coeffLeCard_5 {K : Type} [Field K] [NumberField K]
    (n : ℕ) (S : Finset ℕ) :
    (∀ l ∈ S, l ≤ n) → ∀ t, formHeightInProof ((∏ l ∈ S, (X - C (l : K))).coeff t) ≤
      3 ^ S.card * ((n : ℝ) + 1) := by
  have h0 : formHeightInProof (0 : K) ≤ 0 := by
    simpa using (valueNonnegLogBound K).1 Unit ∅ fun _ => (0 : K)
  induction S using Finset.induction_on with
  | empty =>
    intro _ t
    have h1 : formHeightInProof (1 : K) ≤ 0 := by
      simpa using (valueNonnegLogBound K).2.1 Unit ∅ fun _ => (0 : K)
    have hn : (0 : ℝ) ≤ 3 ^ (∅ : Finset ℕ).card * ((n : ℝ) + 1) := by positivity
    rw [Finset.prod_empty, coeff_one]
    split_ifs
    · linarith
    · linarith
  | insert a S ha ih =>
    intro hS t
    have hS' : ∀ l ∈ S, l ≤ n := fun l hl => hS l (Finset.mem_insert_of_mem hl)
    have han : (a : ℝ) ≤ n := by exact_mod_cast hS a (Finset.mem_insert_self a S)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have hF : 0 ≤ (3 : ℝ) ^ S.card * ((n : ℝ) + 1) := by positivity
    have hF1Impl : (n : ℝ) + 1 ≤ 3 ^ S.card * ((n : ℝ) + 1) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    have polynomialInProof_119 : formHeightInProof ((X * ∏ l ∈ S, (X - C (l : K))).coeff t) ≤
        3 ^ S.card * ((n : ℝ) + 1) := by
      cases t with
      | zero => rw [coeff_X_mul_zero]; exact h0.trans hF
      | succ t => rw [coeff_X_mul]; exact ih hS' t
    have hcoImpl : ((X - C (a : K)) * ∏ l ∈ S, (X - C (l : K))).coeff t =
        (X * ∏ l ∈ S, (X - C (l : K))).coeff t +
          (-(a : K)) * (∏ l ∈ S, (X - C (l : K))).coeff t := by
      rw [sub_mul, coeff_sub, coeff_C_mul]
      ring
    rw [hcoImpl]
    have h1 := addLeLog_24 ((X * ∏ l ∈ S, (X - C (l : K))).coeff t)
      ((-(a : K)) * (∏ l ∈ S, (X - C (l : K))).coeff t)
    have h2 := mulLeAdd_69 (-(a : K)) ((∏ l ∈ S, (X - C (l : K))).coeff t)
    have h3 := formHeightLeM_2 (K := K) a
    have h4 := ih hS' t
    have differentiableOnEqExp := logLeOne_7
    linarith

def arithmeticRoth_75 (n H : ℕ) : ℕ :=
  (n + 1) * (H + (n + 1) * n + 3 ^ (n + 1) * (n + 1) + 1)

theorem coeffBound_17 {K : Type} [Field K] [NumberField K] {q : K[X]} {n H : ℕ}
    (hdegImpl : q.natDegree ≤ n) (hvalImpl : ∀ j ≤ n, formHeightInProof (q.eval (j : K)) ≤ H) (t : ℕ) :
    formHeightInProof (q.coeff t) ≤ arithmeticRoth_75 n H := by
  classical
  have hinj : Set.InjOn (fun j : ℕ => (j : K)) (Finset.range (n + 1) : Set ℕ) :=
    fun a _ b _ hab => Nat.cast_injective hab
  have coeffInProof_54 : q.degree < (Finset.range (n + 1)).card := by
    rw [Finset.card_range, degree_lt_iff_coeff_zero]
    intro m hm
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hq := Lagrange.eq_interpolate hinj coeffInProof_54
  have hbasis : ∀ j, Lagrange.basis (Finset.range (n + 1)) (fun j : ℕ => (j : K)) j =
      C (∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) *
        ∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K)) := by
    intro j
    simp only [Lagrange.basis, Lagrange.basisDivisor, Finset.prod_mul_distrib, map_prod]
  have hcoeff : q.coeff t = ∑ j ∈ Finset.range (n + 1), q.eval (j : K) *
      ((∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) *
        (∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t) := by
    conv_lhs => rw [hq]
    rw [Lagrange.interpolate_apply, finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hbasis j, coeff_C_mul, coeff_C_mul]
  rw [hcoeff]
  have htermImpl : ∀ j ∈ Finset.range (n + 1), formHeightInProof (q.eval (j : K) *
      ((∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) *
        (∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t)) ≤
      (H : ℝ) + (n + 1) * n + 3 ^ (n + 1) * (n + 1) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hjn
    have hmem : ∀ l ∈ (Finset.range (n + 1)).erase j, l ≤ n := fun l hl =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hl))
    have hcard : ((Finset.range (n + 1)).erase j).card ≤ n + 1 :=
      Finset.card_erase_le.trans (Finset.card_range _).le
    have hcardImpl : (((Finset.range (n + 1)).erase j).card : ℝ) ≤ n + 1 := by exact_mod_cast hcard
    have hc : formHeightInProof (∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) ≤
        (n + 1) * n := by
      have hp := (valueNonnegLogBound K).2.1 ℕ ((Finset.range (n + 1)).erase j)
        (fun l => ((j : K) - l)⁻¹)
      have hl : ∀ l ∈ (Finset.range (n + 1)).erase j, formHeightInProof (((j : K) - l)⁻¹) ≤ n := by
        intro l hl
        rw [heightIdentityEq]
        have h1 := logLeSubOneOfPosLe (K := K) ((j : ℤ) - l)
        push_cast at h1
        have hl' : (l : ℝ) ≤ n := by exact_mod_cast hmem l hl
        have hab : |(j : ℝ) - l| ≤ n :=
          abs_sub_le_iff.mpr ⟨by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)],
            by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]⟩
        linarith
      have hs2Impl := Finset.sum_le_sum hl
      beta_reduce at hp hs2Impl
      rw [Finset.sum_const, nsmul_eq_mul] at hs2Impl
      have h3 : (((Finset.range (n + 1)).erase j).card : ℝ) * n ≤ (n + 1) * n :=
        mul_le_mul_of_nonneg_right hcardImpl (Nat.cast_nonneg n)
      linarith
    have hP := coeffLeCard_5 (K := K) n ((Finset.range (n + 1)).erase j)
      hmem t
    have hpowImpl : (3 : ℝ) ^ ((Finset.range (n + 1)).erase j).card ≤ 3 ^ (n + 1) :=
      pow_le_pow_right₀ (by norm_num) hcard
    have hP' : formHeightInProof ((∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t) ≤
        3 ^ (n + 1) * ((n : ℝ) + 1) :=
      hP.trans (mul_le_mul_of_nonneg_right hpowImpl (by positivity))
    have h1 := mulLeAdd_69 (q.eval (j : K))
      ((∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) *
        (∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t)
    have h2 := mulLeAdd_69 (∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹)
      ((∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t)
    have h3 := hvalImpl j hjn
    linarith
  have hsum := (valueNonnegLogBound K).1 ℕ (Finset.range (n + 1)) (fun j => q.eval (j : K) *
      ((∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) *
        (∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t))
  have hle := Finset.sum_le_sum htermImpl
  beta_reduce at hsum hle
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle hsum
  have differentiableOnEqExp : ((n : ℝ) + 1) * Real.log 2 ≤ (n : ℝ) + 1 :=
    mul_le_of_le_one_right (by positivity) logLeOne_7
  unfold arithmeticRoth_75
  push_cast at hle hsum ⊢
  linarith

end Arithmetic.Roth.Positivity
