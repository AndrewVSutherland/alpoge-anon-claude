import P.AbcPolynomialMethod.Specialization.ArithmeticSubmoduleMatrixCondition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

open Complex Finset
open scoped Real

namespace ExplicitBounds

variable {ι : Type} [Fintype ι] {Λ : AddSubgroup (ι → ℤ)} {U B : ℕ}

open scoped Classical in
private noncomputable def piFinsetIco (Λ : AddSubgroup (ι → ℤ)) (U : ℕ) : Finset (ι → ℤ) :=
  (Fintype.piFinset fun _ : ι => Ico (0 : ℤ) U).filter (· ∈ Λ)

private theorem iffMemPiFinset {v : ι → ℤ} :
    v ∈ piFinsetIco Λ U ↔ (∀ i, 0 ≤ v i ∧ v i < U) ∧ v ∈ Λ := by
  classical
  simp [piFinsetIco, Fintype.mem_piFinset]

private def arithmeticSubmoduleMatrix_62 (U : ℕ) (w v : ι → ℤ) : ι → ℤ := fun i => (v i + w i) % U

omit [Fintype ι] in
private theorem addIdentity_444 (U : ℕ) (w v : ι → ℤ) :
    arithmeticSubmoduleMatrix_62 U w v = v + w - (U : ℤ) • fun i => (v i + w i) / U := by
  funext i
  simp [arithmeticSubmoduleMatrix_62, Int.emod_def]

private theorem hUEmodNonnegMem (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) {w v : ι → ℤ}
    (hw : w ∈ Λ) (hvImpl : v ∈ piFinsetIco Λ U) : arithmeticSubmoduleMatrix_62 U w v ∈ piFinsetIco Λ U := by
  rw [iffMemPiFinset] at hvImpl ⊢
  have hU' : (0 : ℤ) < U := by exact_mod_cast hU
  refine ⟨fun i => ⟨Int.emod_nonneg _ hU'.ne', Int.emod_lt_of_pos _ hU'⟩, ?_⟩
  rw [addIdentity_444]
  exact Λ.sub_mem (Λ.add_mem hvImpl.2 hw) (hΛ _)

private theorem vIdentity_74 {w w' v : ι → ℤ} (h : w + w' = 0) (hvImpl : v ∈ piFinsetIco Λ U) :
    arithmeticSubmoduleMatrix_62 U w' (arithmeticSubmoduleMatrix_62 U w v) = v := by
  rw [iffMemPiFinset] at hvImpl
  funext i
  have hi : w i + w' i = 0 := congrFun h i
  simp only [arithmeticSubmoduleMatrix_62]
  rw [Int.emod_add_emod, add_assoc, hi, add_zero, Int.emod_eq_of_lt (hvImpl.1 i).1 (hvImpl.1 i).2]

private noncomputable def expInProof_96 (U : ℕ) (n : ℤ) : ℂ := exp (2 * π * I * n / U)

private theorem expIdentity_133 (U : ℕ) (a b : ℤ) : expInProof_96 U (a + b) = expInProof_96 U a * expInProof_96 U b := by
  simp only [expInProof_96, ← exp_add]
  congr 1
  push_cast
  ring

private theorem expIdentity_77 (hU : U ≠ 0) (a q : ℤ) : expInProof_96 U (a - U * q) = expInProof_96 U a := by
  have hU' : (U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hU
  have h : 2 * π * I * ((a - U * q : ℤ) : ℂ) / U
      = 2 * π * I * a / U + ((-q : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    field_simp
    ring
  rw [expInProof_96, h, exp_add, exp_int_mul_two_pi_mul_I, mul_one, expInProof_96]

private theorem mDivisibility_5 (hU : U ≠ 0) {m : ℤ} (h : expInProof_96 U m = 1) : (U : ℤ) ∣ m := by
  have hU' : (U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hU
  obtain ⟨n, hn⟩ := exp_eq_one_iff.mp h
  rw [div_eq_iff hU'] at hn
  have h2 : (2 * π * I) * ((m : ℂ) - n * U) = 0 := by linear_combination hn
  have h3 : (m : ℂ) = n * U := by
    linear_combination (mul_eq_zero.mp h2).resolve_left two_pi_I_ne_zero
  exact ⟨n, by rw [mul_comm]; exact_mod_cast h3⟩

private theorem expEqZero (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ)
    (μ w : ι → ℤ) (hw : w ∈ Λ) (finsuppWeight_36 : ¬ (U : ℤ) ∣ ∑ i, μ i * w i) :
    ∑ v ∈ piFinsetIco Λ U, expInProof_96 U (∑ i, μ i * v i) = 0 := by
  set S := ∑ v ∈ piFinsetIco Λ U, expInProof_96 U (∑ i, μ i * v i) with hS
  have h1 : ∑ v ∈ piFinsetIco Λ U, expInProof_96 U (∑ i, μ i * arithmeticSubmoduleMatrix_62 U w v i) = S :=
    sum_nbij' (arithmeticSubmoduleMatrix_62 U w) (arithmeticSubmoduleMatrix_62 U (-w)) (fun _ hvImpl => hUEmodNonnegMem hU hΛ hw hvImpl)
      (fun _ hvImpl => hUEmodNonnegMem hU hΛ (neg_mem hw) hvImpl)
      (fun _ hvImpl => vIdentity_74 (by simp) hvImpl) (fun _ hvImpl => vIdentity_74 (by simp) hvImpl)
      (fun _ _ => rfl)
  have hshift : S = expInProof_96 U (∑ i, μ i * w i) * S := by
    conv_lhs => rw [← h1]
    rw [hS, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    have e : ∑ i, μ i * arithmeticSubmoduleMatrix_62 U w v i
        = (∑ i, μ i * v i + ∑ i, μ i * w i) - U * ∑ i, μ i * ((v i + w i) / U) := by
      rw [addIdentity_444, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, expIdentity_77 hU.ne', expIdentity_133, mul_comm]
  by_contra hS0
  exact finsuppWeight_36 (mDivisibility_5 hU.ne' ((mul_eq_right₀ hS0).mp hshift.symm))

private noncomputable def icc_9 (U : ℕ) (c : ι → ℝ) (v : ι → ℤ) (i : ι) : ℂ :=
  exp (↑(2 * π * ((v i : ℝ) / U - c i)) * I)

private theorem iccEqExp (U : ℕ) (c : ι → ℝ) (v μ : ι → ℤ) :
    ∏ i, icc_9 U c v i ^ μ i
      = expInProof_96 U (∑ i, μ i * v i) * exp (-(2 * π * I * ∑ i, (μ i : ℂ) * c i)) := by
  simp only [icc_9, ← exp_int_mul, ← exp_sum, expInProof_96, ← exp_add]
  congr 1
  push_cast
  simp only [mul_sum, sum_div, ← sum_neg_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

private theorem iccEqCard {α : Type} (hU : 0 < U)
    (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) (hSpanGtWithLp : ArithmeticSubmoduleMatrixCondition_5 Λ U B) (c : ι → ℝ)
    (T : ι → Finset α) (a : ι → α → ℂ) (d : α → ℤ) (hd : ∀ i, ∀ p ∈ T i, |d p| ≤ B) :
    ∑ v ∈ piFinsetIco Λ U, ∏ i, ∑ p ∈ T i, a i p * icc_9 U c v i ^ d p
      = #(piFinsetIco Λ U) * ∏ i, ∑ p ∈ T i, if d p = 0 then a i p else 0 := by
  classical
  simp_rw [prod_univ_sum, prod_mul_distrib]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [← mul_sum, prod_ite_zero, mul_comm]
  have hx' : ∀ i, |d (x i)| ≤ B := fun i => hd i _ (Fintype.mem_piFinset.mp hx i)
  by_cases h : ∀ i ∈ univ, d (x i) = 0
  · simp [h]
  · obtain ⟨w, hw, hnd⟩ : ∃ w ∈ Λ, ¬ (U : ℤ) ∣ ∑ i, d (x i) * w i := by
      by_contra hcon
      push Not at hcon
      exact h fun i _ => congrFun (hSpanGtWithLp _ hx' hcon) i
    simp only [h, ↓reduceIte, mul_zero, iccEqExp, ← sum_mul,
      expEqZero hU hΛ _ w hw hnd, zero_mul]

omit [Fintype ι] in
private theorem starRingEndEqIcc (U : ℕ) (c : ι → ℝ) (v : ι → ℤ) (i : ι) :
    (starRingEnd ℂ) (icc_9 U c v i) = (icc_9 U c v i)⁻¹ := by
  rw [icc_9, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg, exp_neg]

private def arithmeticSubmoduleMatrix_61 (p : ℕ × ℕ) : ℤ := p.1 - p.2

private theorem normSqEqRange {w : ℂ} (hw : (starRingEnd ℂ) w = w⁻¹) (hw0 : w ≠ 0) (B : ℕ) :
    (normSq (∑ k ∈ range B, w ^ k) : ℂ) = ∑ p ∈ range B ×ˢ range B, w ^ arithmeticSubmoduleMatrix_61 p := by
  rw [← mul_conj, map_sum, sum_mul_sum, sum_product]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [map_pow, hw, arithmeticSubmoduleMatrix_61, zpow_sub₀ hw0, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]

private def arithmeticSubmoduleMatrix_64 (B : ℕ) : Finset (ℕ × ℕ) := {(0, 0), (B, 0), (0, B)}

private def arithmeticSubmoduleMatrix_65 (p : ℕ × ℕ) : ℂ := if p = (0, 0) then 2 else -1

private theorem bBound_22 {p : ℕ × ℕ} (hp : p ∈ range B ×ˢ range B ∨ p ∈ arithmeticSubmoduleMatrix_64 B) :
    |arithmeticSubmoduleMatrix_61 p| ≤ B := by
  simp only [arithmeticSubmoduleMatrix_64, mem_product, mem_range, mem_insert, mem_singleton] at hp
  rcases hp with hp | rfl | rfl | rfl <;> simp only [arithmeticSubmoduleMatrix_61] <;> rw [abs_le] <;> omega

private theorem normSqEqPow {w : ℂ} (hw : (starRingEnd ℂ) w = w⁻¹) (hw0 : w ≠ 0)
    (hB : 0 < B) : ((normSq (∑ k ∈ range B, w ^ k) * normSq (1 - w) : ℝ) : ℂ)
      = ∑ p ∈ arithmeticSubmoduleMatrix_64 B, arithmeticSubmoduleMatrix_65 p * w ^ arithmeticSubmoduleMatrix_61 p := by
  have h1 : (∑ k ∈ range B, w ^ k) * (1 - w) = 1 - w ^ B := by
    linear_combination -geom_sum_mul w B
  have h2 : w ^ B * w⁻¹ ^ B = 1 := by rw [← mul_pow, mul_inv_cancel₀ hw0, one_pow]
  rw [← normSq_mul, h1, ← mul_conj, map_sub, map_one, map_pow, hw, arithmeticSubmoduleMatrix_64,
    sum_insert (by simp [hB.ne]), sum_insert (by simp [hB.ne, hB.ne']), sum_singleton]
  simp only [arithmeticSubmoduleMatrix_65, arithmeticSubmoduleMatrix_61, Nat.cast_zero, sub_zero, zero_sub, zpow_neg, zpow_natCast]
  simp [hB.ne']
  linear_combination h2

private theorem rangeEqB (B : ℕ) :
    (∑ p ∈ range B ×ˢ range B, if arithmeticSubmoduleMatrix_61 p = 0 then (1 : ℂ) else 0) = B := by
  rw [sum_product, sum_congr rfl (g := fun _ => (1 : ℂ))] <;> simp_all [arithmeticSubmoduleMatrix_61, sub_eq_zero]

private theorem sumIdentity_244 (hB : 0 < B) :
    (∑ p ∈ arithmeticSubmoduleMatrix_64 B, if arithmeticSubmoduleMatrix_61 p = 0 then arithmeticSubmoduleMatrix_65 p else 0) = 2 := by
  rw [arithmeticSubmoduleMatrix_64, sum_insert (by simp [hB.ne]), sum_insert (by simp [hB.ne, hB.ne']), sum_singleton]
  simp [arithmeticSubmoduleMatrix_65, arithmeticSubmoduleMatrix_61, hB.ne']

private noncomputable def kernel (U B : ℕ) (c : ι → ℝ) (v : ι → ℤ) : ℝ :=
  ∏ i, normSq (∑ k ∈ range B, icc_9 U c v i ^ k)

private theorem normSqEqCard (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ)
    (hSpanGtWithLp : ArithmeticSubmoduleMatrixCondition_5 Λ U B) (c : ι → ℝ) :
    ∑ v ∈ piFinsetIco Λ U, kernel U B c v = #(piFinsetIco Λ U) * (B : ℝ) ^ Fintype.card ι := by
  have h := iccEqCard hU hΛ hSpanGtWithLp c (fun _ => range B ×ˢ range B)
    (fun _ _ => (1 : ℂ)) arithmeticSubmoduleMatrix_61 (fun _ _ hp => bBound_22 (.inl hp))
  simp only [one_mul, rangeEqB, prod_const, card_univ] at h
  apply ofReal_injective
  push_cast [kernel]
  simp_rw [normSqEqRange (starRingEndEqIcc U c _ _) (exp_ne_zero _)]
  exact h

private theorem normSqEqCard_2 (hU : 0 < U) (hB : 0 < B)
    (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) (hSpanGtWithLp : ArithmeticSubmoduleMatrixCondition_5 Λ U B) (c : ι → ℝ) (j : ι) :
    B * ∑ v ∈ piFinsetIco Λ U, kernel U B c v * normSq (1 - icc_9 U c v j)
      = 2 * #(piFinsetIco Λ U) * (B : ℝ) ^ Fintype.card ι := by
  classical
  let T : ι → Finset (ℕ × ℕ) := fun i => if i = j then arithmeticSubmoduleMatrix_64 B else range B ×ˢ range B
  let a : ι → ℕ × ℕ → ℂ := fun i p => if i = j then arithmeticSubmoduleMatrix_65 p else 1
  have h := iccEqCard hU hΛ hSpanGtWithLp c T a arithmeticSubmoduleMatrix_61 fun i p hp => by
    by_cases hij : i = j <;> simp only [T, hij, ↓reduceIte] at hp
    exacts [bBound_22 (.inr hp), bBound_22 (.inl hp)]
  have htermImpl : ∀ v, ((kernel U B c v * normSq (1 - icc_9 U c v j) : ℝ) : ℂ)
      = ∏ i, ∑ p ∈ T i, a i p * icc_9 U c v i ^ arithmeticSubmoduleMatrix_61 p := by
    intro v
    rw [kernel, ← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ _ (mem_univ j),
      mul_right_comm]
    push_cast
    rw [← ofReal_mul, normSqEqPow (starRingEndEqIcc U c _ _) (exp_ne_zero _) hB]
    congr 1
    · simp [T, a]
    · refine prod_congr rfl fun i hi => ?_
      simp [T, a, ne_of_mem_erase hi, normSqEqRange (starRingEndEqIcc U c _ _) (exp_ne_zero _)]
  have hconst : ∀ i, (∑ p ∈ T i, if arithmeticSubmoduleMatrix_61 p = 0 then a i p else 0)
      = if i = j then 2 else (B : ℂ) := by
    intro i
    by_cases hij : i = j
    · simp [T, a, hij, sumIdentity_244 hB]
    · simpa [T, a, hij] using rangeEqB B
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.mpr (Fintype.card_pos_iff.mpr ⟨j⟩)
  apply ofReal_injective
  rw [ofReal_mul, ofReal_sum]
  simp_rw [htermImpl]
  rw [h, prod_congr rfl fun i _ => hconst i, ← mul_prod_erase univ _ (mem_univ j), ite_eq_left rfl,
    prod_congr rfl fun i hi => ite_eq_right (ne_of_mem_erase hi), prod_const, card_erase_of_mem
    (mem_univ j), card_univ, hm, Nat.add_sub_cancel]
  push_cast
  ring

private theorem roundLeExp (t : ℝ) :
    4 * |t - round t| ≤ ‖1 - exp (↑(2 * π * t) * I)‖ := by
  have e : (↑(2 * π * t) * I : ℂ)
      = I * ↑(2 * π * (t - round t)) + (round t : ℤ) * (2 * π * I) := by
    push_cast
    ring
  have h2 : 2 * π * (t - round t) / 2 = π * (t - round t) := by ring
  have hπ : |π * (t - round t)| = π * |t - round t| := by rw [abs_mul, abs_of_pos Real.pi_pos]
  have sinInProof_5 := Real.mul_abs_le_abs_sin (x := π * (t - round t))
    (by rw [hπ]; nlinarith [Real.pi_pos, abs_sub_round t])
  rw [hπ, ← mul_assoc, div_mul_cancel₀ _ Real.pi_pos.ne'] at sinInProof_5
  rw [e, exp_add, exp_int_mul_two_pi_mul_I, mul_one, norm_sub_rev, norm_exp_I_mul_ofReal_sub_one,
    h2, Real.norm_eq_abs, abs_mul, abs_two]
  linarith

private theorem tBound_15 {β : Type} (s : Finset β) (P f : β → ℝ) (t : ℝ)
    (hP : ∀ v ∈ s, 0 ≤ P v) (hpos : 0 < ∑ v ∈ s, P v)
    (h : ∑ v ∈ s, P v * f v ≤ t * ∑ v ∈ s, P v) : ∃ v ∈ s, f v ≤ t := by
  by_contra! hcon
  obtain ⟨v₀, hv₀, hP₀⟩ := exists_lt_of_sum_lt (s := s) (f := fun _ => (0 : ℝ))
    (g := P) (by simpa using hpos)
  have := sum_lt_sum (fun v hvImpl => mul_le_mul_of_nonneg_left (hcon v hvImpl).le (hP v hvImpl))
    ⟨v₀, hv₀, mul_lt_mul_of_pos_left (hcon v₀ hv₀) hP₀⟩
  rw [← sum_mul, mul_comm] at this
  linarith

theorem arithmeticSubmoduleMatrix_8 : AddSubgroupCardCondition_2 := by
  intro ι _ Λ U B hU hB hΛ hSpanGtWithLp c
  classical
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hN : 0 < #(piFinsetIco Λ U) := card_pos.mpr ⟨0, by simp [iffMemPiFinset, hU, zero_mem]⟩
  have hK := normSqEqCard hU hΛ hSpanGtWithLp c
  have hswap : ∑ v ∈ piFinsetIco Λ U, kernel U B c v * ∑ j, normSq (1 - icc_9 U c v j)
      = ∑ j, ∑ v ∈ piFinsetIco Λ U, kernel U B c v * normSq (1 - icc_9 U c v j) := by
    simp_rw [mul_sum]
    exact sum_comm
  obtain ⟨v, hvImpl, hle⟩ := tBound_15 (piFinsetIco Λ U) (kernel U B c)
    (fun v => ∑ j, normSq (1 - icc_9 U c v j)) (2 * Fintype.card ι / B)
    (fun v _ => prod_nonneg fun i _ => normSq_nonneg _) (by rw [hK]; positivity) <| by
      rw [hK, div_mul_eq_mul_div, le_div_iff₀ hB', mul_comm, hswap, mul_sum]
      simp only [normSqEqCard_2 hU hB hΛ hSpanGtWithLp c, sum_const, card_univ, nsmul_eq_mul]
      linarith
  rw [iffMemPiFinset] at hvImpl
  refine ⟨v - (U : ℤ) • fun i => round ((v i : ℝ) / U - c i), Λ.sub_mem hvImpl.2 (hΛ _), fun i => ?_⟩
  set s := (v i : ℝ) / U - c i - round ((v i : ℝ) / U - c i)
  have expInProof_148 : 16 * s ^ 2 ≤ 2 * Fintype.card ι / B := by
    have h4 := roundLeExp ((v i : ℝ) / U - c i)
    have hi := single_le_sum (fun j _ => normSq_nonneg (1 - icc_9 U c v j)) (mem_univ i)
    rw [icc_9, normSq_eq_norm_sq] at hi
    nlinarith [abs_nonneg s, sq_abs s]
  have habs : |2 * s| ≤ √(Fintype.card ι / B) := by
    apply Real.abs_le_sqrt
    rw [le_div_iff₀ hB'] at expInProof_148 ⊢
    nlinarith
  have hU' : (0 : ℝ) < U := by exact_mod_cast hU
  calc |((v - (U : ℤ) • fun i => round ((v i : ℝ) / U - c i)) i : ℝ) - U * c i|
      = U * |s| := by
        rw [← abs_of_pos hU', ← abs_mul, abs_of_pos hU']
        congr 1
        simp only [s, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
        ring
    _ ≤ U * (√(Fintype.card ι / B) / 2) := by
        rw [abs_mul, abs_two] at habs
        gcongr
        linarith

end ExplicitBounds
