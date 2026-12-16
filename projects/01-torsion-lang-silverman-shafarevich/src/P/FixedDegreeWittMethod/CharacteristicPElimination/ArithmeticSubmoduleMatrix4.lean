module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.ArithmeticSubmoduleMatrixCondition2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity

@[expose] public section

open Complex Finset
open scoped Real
open Arithmetic.WittVectorMethod.Core

namespace Arithmetic.WittVectorMethod.ModelSubmoduleCondition

variable {ι : Type} [Fintype ι] {Λ : AddSubgroup (ι → ℤ)} {U B : ℕ}

open scoped Classical in
noncomputable def piFinsetIco (Λ : AddSubgroup (ι → ℤ)) (U : ℕ) : Finset (ι → ℤ) :=
  (Fintype.piFinset fun _ : ι => Finset.Ico (0 : ℤ) U).filter (· ∈ Λ)

theorem iffMemPiFinset {v : ι → ℤ} :
    v ∈ piFinsetIco Λ U ↔ (∀ i, 0 ≤ v i ∧ v i < U) ∧ v ∈ Λ := by
  classical
  simp [piFinsetIco, Fintype.mem_piFinset]

def arithmeticSubmoduleMatrix_62 (U : ℕ) (w v : ι → ℤ) : ι → ℤ := fun i => (v i + w i) % U

omit [Fintype ι] in
theorem addIdentity_444 (U : ℕ) (w v : ι → ℤ) :
    arithmeticSubmoduleMatrix_62 U w v = v + w - (U : ℤ) • fun i => (v i + w i) / U := by
  funext i
  simp [arithmeticSubmoduleMatrix_62, Int.emod_def]

theorem hUEmodNonnegMem (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) {w v : ι → ℤ} (hw : w ∈ Λ)
    (hvImpl : v ∈ piFinsetIco Λ U) : arithmeticSubmoduleMatrix_62 U w v ∈ piFinsetIco Λ U := by
  rw [iffMemPiFinset] at hvImpl ⊢
  have hU' : (0 : ℤ) < U := by exact_mod_cast hU
  refine ⟨fun i => ⟨Int.emod_nonneg _ hU'.ne', Int.emod_lt_of_pos _ hU'⟩, ?_⟩
  rw [addIdentity_444]
  exact Λ.sub_mem (Λ.add_mem hvImpl.2 hw) (hΛ _)

theorem vIdentity_79 {w v : ι → ℤ} (hvImpl : v ∈ piFinsetIco Λ U) :
    arithmeticSubmoduleMatrix_62 U (-w) (arithmeticSubmoduleMatrix_62 U w v) = v := by
  rw [iffMemPiFinset] at hvImpl
  funext i
  simp only [arithmeticSubmoduleMatrix_62, Pi.neg_apply]
  rw [Int.emod_add_emod, add_neg_cancel_right, Int.emod_eq_of_lt (hvImpl.1 i).1 (hvImpl.1 i).2]

theorem vIdentity_62 {w v : ι → ℤ} (hvImpl : v ∈ piFinsetIco Λ U) :
    arithmeticSubmoduleMatrix_62 U w (arithmeticSubmoduleMatrix_62 U (-w) v) = v := by
  rw [iffMemPiFinset] at hvImpl
  funext i
  simp only [arithmeticSubmoduleMatrix_62, Pi.neg_apply]
  rw [Int.emod_add_emod, neg_add_cancel_right, Int.emod_eq_of_lt (hvImpl.1 i).1 (hvImpl.1 i).2]

noncomputable def expInProof_96 (U : ℕ) (n : ℤ) : ℂ := Complex.exp (2 * π * I * n / U)

theorem expIdentity_133 (U : ℕ) (a b : ℤ) : expInProof_96 U (a + b) = expInProof_96 U a * expInProof_96 U b := by
  simp only [expInProof_96, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem expIdentity_77 (hU : U ≠ 0) (a q : ℤ) : expInProof_96 U (a - U * q) = expInProof_96 U a := by
  have hU' : (U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hU
  have h : 2 * π * I * ((a - U * q : ℤ) : ℂ) / U = 2 * π * I * a / U + ((-q : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    field_simp
    ring
  rw [expInProof_96, h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, expInProof_96]

theorem mDivisibility_5 (hU : U ≠ 0) {m : ℤ} (h : expInProof_96 U m = 1) : (U : ℤ) ∣ m := by
  have hU' : (U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hU
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  rw [div_eq_iff hU'] at hn
  have h2 : (2 * π * I) * ((m : ℂ) - n * U) = 0 := by linear_combination hn
  have h3 : (m : ℂ) = n * U := by
    have := (mul_eq_zero.mp h2).resolve_left Complex.two_pi_I_ne_zero
    linear_combination this
  have h4 : m = n * U := by exact_mod_cast h3
  exact ⟨n, by rw [h4, mul_comm]⟩

theorem expEqZero (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) (μ w : ι → ℤ)
    (hw : w ∈ Λ) (finsuppWeight_36 : ¬ (U : ℤ) ∣ ∑ i, μ i * w i) :
    ∑ v ∈ piFinsetIco Λ U, expInProof_96 U (∑ i, μ i * v i) = 0 := by
  set S := ∑ v ∈ piFinsetIco Λ U, expInProof_96 U (∑ i, μ i * v i) with hS
  have h1 : ∑ v ∈ piFinsetIco Λ U, expInProof_96 U (∑ i, μ i * arithmeticSubmoduleMatrix_62 U w v i) = S :=
    Finset.sum_nbij' (arithmeticSubmoduleMatrix_62 U w) (arithmeticSubmoduleMatrix_62 U (-w)) (fun v hvImpl => hUEmodNonnegMem hU hΛ hw hvImpl)
      (fun v hvImpl => hUEmodNonnegMem hU hΛ (neg_mem hw) hvImpl) (fun v hvImpl => vIdentity_79 hvImpl)
      (fun v hvImpl => vIdentity_62 hvImpl) (fun v _ => rfl)
  have hshift : S = expInProof_96 U (∑ i, μ i * w i) * S := by
    conv_lhs => rw [← h1]
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have e : ∑ i, μ i * arithmeticSubmoduleMatrix_62 U w v i
        = (∑ i, μ i * v i + ∑ i, μ i * w i) - U * ∑ i, μ i * ((v i + w i) / U) := by
      rw [addIdentity_444, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, expIdentity_77 hU.ne', expIdentity_133, mul_comm]
  have hNeInProof : expInProof_96 U (∑ i, μ i * w i) ≠ 1 := fun h => finsuppWeight_36 (mDivisibility_5 hU.ne' h)
  have h0 : (1 - expInProof_96 U (∑ i, μ i * w i)) * S = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (Ne.symm hNeInProof))

noncomputable def icc_9 (U : ℕ) (c : ι → ℝ) (v : ι → ℤ) (i : ι) : ℂ :=
  Complex.exp (↑(2 * π * ((v i : ℝ) / U - c i)) * I)

theorem iccEqExp (U : ℕ) (c : ι → ℝ) (v μ : ι → ℤ) :
    ∏ i, icc_9 U c v i ^ μ i
      = expInProof_96 U (∑ i, μ i * v i) * Complex.exp (-(2 * π * I * ∑ i, (μ i : ℂ) * c i)) := by
  simp only [icc_9, ← Complex.exp_int_mul, ← Complex.exp_sum, expInProof_96, ← Complex.exp_add]
  congr 1
  push_cast
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem iccEqCard_4 (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ)
    (hSpanGtWithLp : ArithmeticSubmoduleMatrixCondition_5 Λ U B) (c : ι → ℝ) (μ : ι → ℤ) (hμ : ∀ i, |μ i| ≤ B) :
    ∑ v ∈ piFinsetIco Λ U, ∏ i, icc_9 U c v i ^ μ i
      = if μ = 0 then ((piFinsetIco Λ U).card : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp
  · obtain ⟨w, hw, hnd⟩ : ∃ w ∈ Λ, ¬ (U : ℤ) ∣ ∑ i, μ i * w i := by
      by_contra hcon
      push Not at hcon
      exact h (hSpanGtWithLp μ hμ hcon)
    simp only [iccEqExp, ← Finset.sum_mul, expEqZero hU hΛ μ w hw hnd, zero_mul]

theorem iccEqCard {α : Type} (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ)
    (hSpanGtWithLp : ArithmeticSubmoduleMatrixCondition_5 Λ U B) (c : ι → ℝ) (T : ι → Finset α) (a : ι → α → ℂ) (d : α → ℤ)
    (hd : ∀ i, ∀ p ∈ T i, |d p| ≤ B) :
    ∑ v ∈ piFinsetIco Λ U, ∏ i, ∑ p ∈ T i, a i p * icc_9 U c v i ^ d p
      = (piFinsetIco Λ U).card * ∏ i, ∑ p ∈ T i, if d p = 0 then a i p else 0 := by
  classical
  simp_rw [Finset.prod_univ_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp_rw [Finset.prod_mul_distrib]
  rw [← Finset.mul_sum]
  have hx' : ∀ i, |d (x i)| ≤ B := fun i => hd i _ (Fintype.mem_piFinset.mp hx i)
  have h := iccEqCard_4 hU hΛ hSpanGtWithLp c (fun i => d (x i)) hx'
  rw [h, Finset.prod_ite_zero]
  have hiff : ((fun i => d (x i)) = 0) ↔ ∀ i ∈ Finset.univ, d (x i) = 0 := by
    simp [funext_iff]
  split_ifs with h1 h2 h2
  · ring
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · ring

omit [Fintype ι] in
theorem starRingEndEqIcc (U : ℕ) (c : ι → ℝ) (v : ι → ℤ) (i : ι) :
    (starRingEnd ℂ) (icc_9 U c v i) = (icc_9 U c v i)⁻¹ := by
  rw [icc_9, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    Complex.exp_neg]

omit [Fintype ι] in
theorem iccNeZero (U : ℕ) (c : ι → ℝ) (v : ι → ℤ) (i : ι) : icc_9 U c v i ≠ 0 :=
  Complex.exp_ne_zero _

def arithmeticSubmoduleMatrix_61 (p : ℕ × ℕ) : ℤ := p.1 - p.2

theorem bBound_22 {p : ℕ × ℕ} (hp : p ∈ range B ×ˢ range B) : |arithmeticSubmoduleMatrix_61 p| ≤ B := by
  simp only [Finset.mem_product, Finset.mem_range] at hp
  simp only [arithmeticSubmoduleMatrix_61]
  exact abs_le.mpr ⟨by omega, by omega⟩

theorem normSqEqRange {w : ℂ} (hw : (starRingEnd ℂ) w = w⁻¹) (hw0 : w ≠ 0) (B : ℕ) :
    (normSq (∑ k ∈ range B, w ^ k) : ℂ) = ∑ p ∈ range B ×ˢ range B, w ^ arithmeticSubmoduleMatrix_61 p := by
  rw [← Complex.mul_conj, map_sum, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [map_pow, hw, arithmeticSubmoduleMatrix_61, zpow_sub₀ hw0, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]

theorem rangeEqB (B : ℕ) :
    (∑ p ∈ range B ×ˢ range B, if arithmeticSubmoduleMatrix_61 p = 0 then (1 : ℂ) else 0) = B := by
  rw [Finset.sum_product, Finset.sum_congr rfl (g := fun _ => (1 : ℂ))]
  · simp
  · intro k hk
    simp [arithmeticSubmoduleMatrix_61, sub_eq_zero, Finset.sum_ite_eq, hk]

def arithmeticSubmoduleMatrix_64 (B : ℕ) : Finset (ℕ × ℕ) := {(0, 0), (B, 0), (0, B)}

def arithmeticSubmoduleMatrix_65 (p : ℕ × ℕ) : ℂ := if p = (0, 0) then 2 else -1

theorem memInsertMemSingleton_2 {p : ℕ × ℕ} (hp : p ∈ arithmeticSubmoduleMatrix_64 B) :
    |arithmeticSubmoduleMatrix_61 p| ≤ B := by
  simp only [arithmeticSubmoduleMatrix_64, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> simp [arithmeticSubmoduleMatrix_61]

theorem sumEqPow_19 (hB : 0 < B) (w : ℂ) :
    ∑ p ∈ arithmeticSubmoduleMatrix_64 B, arithmeticSubmoduleMatrix_65 p * w ^ arithmeticSubmoduleMatrix_61 p = 2 - w ^ B - w⁻¹ ^ B := by
  have h1 : ((0 : ℕ), (0 : ℕ)) ∉ ({(B, 0), (0, B)} : Finset (ℕ × ℕ)) := by simp [hB.ne]
  have h2 : ((B : ℕ), (0 : ℕ)) ∉ ({(0, B)} : Finset (ℕ × ℕ)) := by simp [hB.ne', hB.ne]
  rw [arithmeticSubmoduleMatrix_64, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  simp [arithmeticSubmoduleMatrix_65, arithmeticSubmoduleMatrix_61, hB.ne', zpow_neg, zpow_natCast, inv_pow]
  ring

theorem sumIdentity_244 (hB : 0 < B) :
    (∑ p ∈ arithmeticSubmoduleMatrix_64 B, if arithmeticSubmoduleMatrix_61 p = 0 then arithmeticSubmoduleMatrix_65 p else 0) = 2 := by
  have h1 : ((0 : ℕ), (0 : ℕ)) ∉ ({(B, 0), (0, B)} : Finset (ℕ × ℕ)) := by simp [hB.ne]
  have h2 : ((B : ℕ), (0 : ℕ)) ∉ ({(0, B)} : Finset (ℕ × ℕ)) := by simp [hB.ne', hB.ne]
  rw [arithmeticSubmoduleMatrix_64, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  simp [arithmeticSubmoduleMatrix_65, arithmeticSubmoduleMatrix_61, hB.ne']

theorem normSqEqPow {w : ℂ} (hw : (starRingEnd ℂ) w = w⁻¹) (hw0 : w ≠ 0) (B : ℕ) :
    ((normSq (∑ k ∈ range B, w ^ k) * normSq (1 - w) : ℝ) : ℂ) = 2 - w ^ B - w⁻¹ ^ B := by
  have h1 : (∑ k ∈ range B, w ^ k) * (1 - w) = 1 - w ^ B := by
    have := geom_sum_mul w B
    linear_combination -this
  have h2 : w ^ B * w⁻¹ ^ B = 1 := by rw [← mul_pow, mul_inv_cancel₀ hw0, one_pow]
  rw [← Complex.normSq_mul, h1, ← Complex.mul_conj, map_sub, map_one, map_pow, hw]
  linear_combination h2

theorem normSqEqCard (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) (hSpanGtWithLp : ArithmeticSubmoduleMatrixCondition_5 Λ U B)
    (c : ι → ℝ) :
    ∑ v ∈ piFinsetIco Λ U, ∏ i, normSq (∑ k ∈ range B, icc_9 U c v i ^ k)
      = (piFinsetIco Λ U).card * (B : ℝ) ^ Fintype.card ι := by
  have h := iccEqCard hU hΛ hSpanGtWithLp c (fun _ => range B ×ˢ range B) (fun _ _ => (1 : ℂ))
    arithmeticSubmoduleMatrix_61 (fun _ _ hp => bBound_22 hp)
  simp only [one_mul] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_prod,
    normSqEqRange (starRingEndEqIcc U c _ _) (iccNeZero U c _ _)]
  rw [h, rangeEqB, Finset.prod_const, Finset.card_univ]
  push_cast
  rfl

theorem normSqEqCard_2 (hU : 0 < U) (hB : 0 < B) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ)
    (hSpanGtWithLp : ArithmeticSubmoduleMatrixCondition_5 Λ U B) (c : ι → ℝ) (j : ι) [DecidableEq ι] :
    ∑ v ∈ piFinsetIco Λ U,
        (∏ i, normSq (∑ k ∈ range B, icc_9 U c v i ^ k)) * normSq (1 - icc_9 U c v j)
      = (piFinsetIco Λ U).card * ∏ i, (if i = j then (2 : ℝ) else B) := by
  let T : ι → Finset (ℕ × ℕ) := fun i => if i = j then arithmeticSubmoduleMatrix_64 B else range B ×ˢ range B
  let a : ι → ℕ × ℕ → ℂ := fun i p => if i = j then arithmeticSubmoduleMatrix_65 p else 1
  have hd : ∀ i, ∀ p ∈ T i, |arithmeticSubmoduleMatrix_61 p| ≤ B := by
    intro i p hp
    by_cases hij : i = j
    · simp only [T, hij, ↓reduceIte] at hp
      exact memInsertMemSingleton_2 hp
    · simp only [T, hij, ↓reduceIte] at hp
      exact bBound_22 hp
  have h := iccEqCard hU hΛ hSpanGtWithLp c T a arithmeticSubmoduleMatrix_61 hd
  have split : ∀ v, (∏ i, normSq (∑ k ∈ range B, icc_9 U c v i ^ k)) * normSq (1 - icc_9 U c v j)
      = ∏ i, (if i = j then normSq (∑ k ∈ range B, icc_9 U c v i ^ k) * normSq (1 - icc_9 U c v i)
          else normSq (∑ k ∈ range B, icc_9 U c v i ^ k)) := by
    intro v
    have e : ∏ i, (if i = j then normSq (1 - icc_9 U c v i) else 1) = normSq (1 - icc_9 U c v j) := by
      simp
    rw [← e, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have factor : ∀ v i, (((if i = j then normSq (∑ k ∈ range B, icc_9 U c v i ^ k) * normSq (1 - icc_9 U c v i)
          else normSq (∑ k ∈ range B, icc_9 U c v i ^ k)) : ℝ) : ℂ)
        = ∑ p ∈ T i, a i p * icc_9 U c v i ^ arithmeticSubmoduleMatrix_61 p := by
    intro v i
    by_cases hij : i = j
    · simp only [T, a, hij, ↓reduceIte]
      rw [normSqEqPow (starRingEndEqIcc U c _ _) (iccNeZero U c _ _),
        sumEqPow_19 hB]
    · simp only [T, a, hij, ↓reduceIte, one_mul]
      exact normSqEqRange (starRingEndEqIcc U c _ _) (iccNeZero U c _ _) B
  apply Complex.ofReal_injective
  simp_rw [split]
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_prod, factor]
  rw [h, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hij : i = j
  · simp only [T, a, hij, ↓reduceIte]
    rw [sumIdentity_244 hB]
    norm_num
  · simp only [T, a, hij, ↓reduceIte]
    rw [rangeEqB]
    norm_num

theorem roundLeNormSq (t : ℝ) :
    16 * (t - round t) ^ 2 ≤ normSq (1 - Complex.exp (↑(2 * π * t) * I)) := by
  have hs : |t - round t| ≤ 1 / 2 := abs_sub_round t
  have hnorm : normSq (1 - Complex.exp (↑(2 * π * t) * I)) = 2 - 2 * Real.cos (2 * π * t) := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination Real.sin_sq_add_cos_sq (2 * π * t)
  have hcos : Real.cos (2 * π * t) = Real.cos (2 * π * (t - round t)) := by
    have e : 2 * π * t = 2 * π * (t - round t) + ((round t : ℤ) : ℝ) * (2 * π) := by ring
    rw [e, Real.cos_add_int_mul_two_pi]
  have hCosEqSin : Real.cos (2 * π * (t - round t)) = 1 - 2 * Real.sin (π * (t - round t)) ^ 2 := by
    rw [show 2 * π * (t - round t) = 2 * (π * (t - round t)) by ring, Real.cos_two_mul]
    linear_combination 2 * Real.sin_sq_add_cos_sq (π * (t - round t))
  have hsq : Real.sin (π * (t - round t)) ^ 2 = Real.sin (π * |t - round t|) ^ 2 := by
    rcases abs_choice (t - round t) with h | h
    · rw [h]
    · rw [h, mul_neg, Real.sin_neg, neg_sq]
  have hRoundEqBy : 2 * |t - round t| ≤ Real.sin (π * |t - round t|) := by
    have h1 := Real.mul_le_sin (x := π * |t - round t|) (by positivity)
      (by nlinarith [Real.pi_pos, abs_nonneg (t - round t)])
    have h2 : 2 / π * (π * |t - round t|) = 2 * |t - round t| := by
      field_simp
    linarith
  have h0 : 0 ≤ 2 * |t - round t| := by positivity
  rw [hnorm, hcos, hCosEqSin, hsq]
  nlinarith [mul_le_mul hRoundEqBy hRoundEqBy h0 (h0.trans hRoundEqBy), sq_abs (t - round t)]

theorem tBound_15 {β : Type} (s : Finset β) (P f : β → ℝ) (t : ℝ)
    (hP : ∀ v ∈ s, 0 ≤ P v) (hpos : 0 < ∑ v ∈ s, P v) (h : ∑ v ∈ s, P v * f v ≤ t * ∑ v ∈ s, P v) :
    ∃ v ∈ s, f v ≤ t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨v₀, hv₀, hNormSq⟩ : ∃ v ∈ s, 0 < P v := by
    by_contra h'
    push Not at h'
    exact absurd hpos (not_lt.mpr (Finset.sum_nonpos h'))
  have hlt : 0 < ∑ v ∈ s, P v * (f v - t) :=
    Finset.sum_pos' (fun v hvImpl => mul_nonneg (hP v hvImpl) (sub_pos.mpr (hcon v hvImpl)).le)
      ⟨v₀, hv₀, mul_pos hNormSq (sub_pos.mpr (hcon v₀ hv₀))⟩
  have e : ∑ v ∈ s, P v * (f v - t) = ∑ v ∈ s, P v * f v - t * ∑ v ∈ s, P v := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  linarith

theorem prodEqCard_3 [DecidableEq ι] (B : ℝ) (j : ι) :
    B * ∏ i, (if i = j then (2 : ℝ) else B) = 2 * B ^ Fintype.card ι := by
  have e1 : ∏ i, (if i = j then (2 : ℝ) else B) = 2 * ∏ i ∈ Finset.univ.erase j, B := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => if i = j then (2 : ℝ) else B) (Finset.mem_univ j)]
    congr 1
    · simp
    · exact Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
  have e2 : B ^ Fintype.card ι = B * ∏ i ∈ Finset.univ.erase j, B := by
    rw [Finset.mul_prod_erase Finset.univ (fun _ => B) (Finset.mem_univ j), Finset.prod_const,
      Finset.card_univ]
  rw [e1, e2]
  ring

end Arithmetic.WittVectorMethod.ModelSubmoduleCondition

theorem Arithmetic.WittVectorMethod.ModelSubmoduleCondition.arithmeticSubmoduleMatrix_8 : Arithmetic.WittVectorMethod.Core.AddSubgroupCardCondition_2 := by
  intro ι _ Λ U B hU hB hΛ hSpanGtWithLp c
  classical
  have hIdealEqPosOfNeZero : 0 < (piFinsetIco Λ U).card :=
    Finset.card_pos.mpr ⟨0, iffMemPiFinset.mpr ⟨fun _ => ⟨le_rfl, by simp only [Pi.zero_apply]; exact_mod_cast hU⟩, Λ.zero_mem⟩⟩
  have hToRealEqENNReal_2 : (0 : ℝ) < B := by exact_mod_cast hB
  have hInfinitePlaceIdentity_2 : (0 : ℝ) < U := by exact_mod_cast hU
  have hA := normSqEqCard (ι := ι) (B := B) hU hΛ hSpanGtWithLp c
  have hdInProof : ∑ v ∈ piFinsetIco Λ U, (∏ i, normSq (∑ k ∈ range B, icc_9 U c v i ^ k)) *
        ∑ j, normSq (1 - icc_9 U c v j)
      = ∑ j : ι, ((piFinsetIco Λ U).card : ℝ) * ∏ i, (if i = j then (2 : ℝ) else B) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => normSqEqCard_2 hU hB hΛ hSpanGtWithLp c j
  have hsum : ∑ v ∈ piFinsetIco Λ U, (∏ i, normSq (∑ k ∈ range B, icc_9 U c v i ^ k)) *
        ∑ j, normSq (1 - icc_9 U c v j)
      ≤ (2 * Fintype.card ι / B) *
        ∑ v ∈ piFinsetIco Λ U, ∏ i, normSq (∑ k ∈ range B, icc_9 U c v i ^ k) := by
    rw [hdInProof, hA]
    have hmul : (B : ℝ) * ∑ j : ι, ((piFinsetIco Λ U).card : ℝ) * ∏ i, (if i = j then (2 : ℝ) else B)
        = 2 * Fintype.card ι * ((piFinsetIco Λ U).card * (B : ℝ) ^ Fintype.card ι) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl
        (g := fun _ => 2 * ((piFinsetIco Λ U).card : ℝ) * (B : ℝ) ^ Fintype.card ι)
        (fun j _ => by linear_combination ((piFinsetIco Λ U).card : ℝ) * prodEqCard_3 (B : ℝ) j)]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    apply le_of_eq
    rw [div_mul_eq_mul_div, eq_div_iff hToRealEqENNReal_2.ne']
    linarith [hmul]
  obtain ⟨v, aevalPderiv_4, hvImpl⟩ := tBound_15 (piFinsetIco Λ U)
    (fun v => ∏ i, normSq (∑ k ∈ range B, icc_9 U c v i ^ k))
    (fun v => ∑ j, normSq (1 - icc_9 U c v j)) (2 * Fintype.card ι / B)
    (fun v _ => Finset.prod_nonneg fun i _ => normSq_nonneg _)
    (by rw [hA]; exact mul_pos (by exact_mod_cast hIdealEqPosOfNeZero) (pow_pos hToRealEqENNReal_2 _)) hsum
  rw [iffMemPiFinset] at aevalPderiv_4
  refine ⟨v - (U : ℤ) • fun i => round ((v i : ℝ) / U - c i), Λ.sub_mem aevalPderiv_4.2 (hΛ _), fun i => ?_⟩
  have hle : normSq (1 - icc_9 U c v i) ≤ ∑ j, normSq (1 - icc_9 U c v j) :=
    Finset.single_le_sum (f := fun j => normSq (1 - icc_9 U c v j)) (fun j _ => normSq_nonneg _)
      (Finset.mem_univ i)
  have expInProof_148 : 16 * ((v i : ℝ) / U - c i - round ((v i : ℝ) / U - c i)) ^ 2 ≤ 2 * Fintype.card ι / B :=
    le_trans (roundLeNormSq ((v i : ℝ) / U - c i)) (hle.trans hvImpl)
  have extInProof_2 : (0 : ℝ) ≤ Fintype.card ι / B := by positivity
  have habs : |2 * ((v i : ℝ) / U - c i - round ((v i : ℝ) / U - c i))| ≤ √(Fintype.card ι / B) := by
    apply Real.abs_le_sqrt
    have e : 2 * (Fintype.card ι : ℝ) / B = 2 * (Fintype.card ι / B) := by ring
    nlinarith
  rw [abs_mul, abs_two] at habs
  calc |((v - (U : ℤ) • fun i => round ((v i : ℝ) / U - c i)) i : ℝ) - U * c i|
      = |(U : ℝ) * ((v i : ℝ) / U - c i - round ((v i : ℝ) / U - c i))| := by
        congr 1
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
        ring
    _ = U * |(v i : ℝ) / U - c i - round ((v i : ℝ) / U - c i)| := by
        rw [abs_mul, abs_of_pos hInfinitePlaceIdentity_2]
    _ ≤ U * (√(Fintype.card ι / B) / 2) := by
        gcongr
        linarith

