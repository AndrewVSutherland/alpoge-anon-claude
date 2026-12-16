module

public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.DetEqUniv
public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.UniformMordellCountSharpEqRoot
import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.Kernel

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ProdSumUnusedSectionVarsTheory
set_option linter.unusedSectionVars false
variable {V A : Type} {X : V → Type} [Fintype V] [DecidableEq V] [Fintype A] [∀ v, Fintype (X v)]
  {m ν : ℕ} {Y E : (∀ v, X v) → ℚ} (r : (V → Fin m) → A → ∀ v, Fin ν → X v)
  {θ : (V → Fin m) → A → ℚ}

variable (Y E θ) in
def pattern (c : (V → Fin (m + 1)) → Fin (ν + 1)) : (∀ s : LeadInlCarrier V m, Fin ν → X s.1.2) → ℚ :=
  detEqUniv (Ξ := fun v => Fin ν → X v) r θ fun t => uniformMordellCountSharpEqRoot Y E ν (c t)

variable (Y E θ) in
def evalEqMul_2 (k : ℝ) : (∀ s : LeadInlCarrier V m, Fin ν → X s.1.2) → ℚ :=
  ∑ c : (V → Fin (m + 1)) → Fin (ν + 1), if k ≤ ∑ t, ((c t : ℕ) : ℝ) then pattern Y E r θ c else 0

private theorem iccLeLog {ι : Type} [Fintype ι] {f : ι → ℚ} {D : ℚ} (h : ∀ i, ∃ n : ℤ, f i = D * n) :
    ∃ n : ℤ, ∑ i, f i = D * n := by
  choose n hn using h
  exact ⟨∑ i, n i, by simp [hn, mul_sum]⟩

section integers
variable (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1)
include hθ

private theorem patternEqSum (hY : Integral Y) {N : ℕ} (hE : ∀ x, ∃ n : ℤ, E x = N * n)
    (c : (V → Fin (m + 1)) → Fin (ν + 1)) (x : ∀ s : LeadInlCarrier V m, Fin ν → X s.1.2) :
    ∃ n : ℤ, pattern Y E r θ c x = N ^ (∑ t, (ν - (c t : ℕ))) * n :=
  sumIdentity_71 r hθ (fun t => powIdentity_133 hY hE ν (c t)) x

theorem integralInProof_12 (hY : Integral Y) (hE : Integral E) (k : ℝ) : Integral (evalEqMul_2 Y E r θ k) := by
  intro x
  rw [evalEqMul_2, Finset.sum_apply]
  refine (iccLeLog (D := 1) fun c => ?_).imp fun n h => h.trans (one_mul _)
  split_ifs
  · obtain ⟨n, hn⟩ := patternEqSum r hθ hY (E := E) (N := 1) (fun x => by simpa using hE x) c x
    exact ⟨n, by simp [hn]⟩
  · exact ⟨0, by simp⟩

theorem existsSumApplySumSubDistrib (hY : Integral Y) {N : ℕ} (hE : ∀ x, ∃ n : ℤ, E x = N * n) {k : ℝ} {e : ℕ}
    (he : e + k ≤ ν * (m + 1) ^ Fintype.card V) (x : ∀ s : LeadInlCarrier V m, Fin ν → X s.1.2) :
    ∃ n : ℤ, detEqUniv (Ξ := fun v => Fin ν → X v) r θ (fun _ => tensorPower ν (Y + E)) x - evalEqMul_2 Y E r θ k x =
      N ^ e * n := by
  rw [addEqSum_7, sumApplyProdSumGt, evalEqMul_2, Finset.sum_apply, Finset.sum_apply, ← sum_sub_distrib]
  refine iccLeLog fun c => ?_
  split_ifs with hc
  · exact ⟨0, by simp [pattern]⟩
  · obtain ⟨n, hn⟩ := patternEqSum r hθ hY hE c x
    have : (e : ℝ) ≤ ∑ t, ((ν - (c t : ℕ) : ℕ) : ℝ) := by
      simp [Nat.cast_sub, Fin.is_le, sum_sub_distrib]
      linarith [not_le.mp hc]
    refine ⟨N ^ (∑ t, (ν - (c t : ℕ)) - e) * n, ?_⟩
    rw [Pi.zero_apply, sub_zero]
    refine hn.trans ?_
    push_cast
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by exact_mod_cast this)]

theorem cardBound_96 {M : ℝ} (hM : ∀ x, |(Y x : ℝ)| + |(E x : ℝ)| ≤ M) (hM0Impl : 0 ≤ M) (k : ℝ)
    (x : ∀ s : LeadInlCarrier V m, Fin ν → X s.1.2) : |(evalEqMul_2 Y E r θ k x : ℝ)| ≤
      (Fintype.card A : ℝ) ^ m ^ Fintype.card V * ((2 * M) ^ (m + 1) ^ Fintype.card V) ^ ν := by
  rw [evalEqMul_2, Finset.sum_apply, Rat.cast_sum, pow_right_comm (2 * M), mul_pow]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _c : (V → Fin (m + 1)) → Fin (ν + 1), ∑ _z : (V → Fin m) → A,
        (M ^ ν) ^ (m + 1) ^ Fintype.card V := by
        refine sum_le_sum fun c _ => ?_
        split_ifs
        · refine (castSumAbsSumLeSumAbs r hθ _ x).trans (sum_le_sum fun z _ => ?_)
          refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun t _ =>
            sumApplyCastSum hM ν _ _).trans_eq ?_
          rw [prod_const, card_univ, Fintype.card_fun, Fintype.card_fin]
        · simp only [Pi.zero_apply, Rat.cast_zero, abs_zero]
          positivity
    _ ≤ _ := by
        simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rw [mul_left_comm, ← mul_pow (ν + 1 : ℝ)]
        gcongr
        exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self

end integers

theorem polynomialLeCard_3 (F : Flat) (y : V → EuclideanPlane) {β η : ℝ} (hη : 0 ≤ η)
    (hY : Y ≠ 0 → F.val (labelledTensor Y y) ≤ β - η) (hE : E ≠ 0 → F.val (labelledTensor E y) ≤ β) {k : ℝ}
    (h : evalEqMul_2 Y E r θ k ≠ 0) :
    F.val (labelledTensor (evalEqMul_2 Y E r θ k) fun s => nodeInProof_2 y s.1) ≤
      ν * (m + 1) ^ Fintype.card V * (β + F.g y * Real.log 2) - k * η +
        (F.g fun s : LeadInlCarrier V m => nodeInProof_2 y s.1) *
          ((m + 1) ^ Fintype.card V * Real.log (ν + 1)) := by
  refine (F.infinitePlaceLeLogHeight _ _ (s := ν * (m + 1) ^ Fintype.card V * (β + F.g y * Real.log 2) - k * η)
    (fun c hc => ?_) h).trans_eq ?_
  · split_ifs at hc ⊢ with hk
    · refine (polynomialBound_6 r θ y F hc).trans ((sum_le_sum fun t _ =>
        polynomialLeLog_5 F.toTensorValuation y hY hE (valueNeZero_70 r θ hc t)).trans ?_)
      rw [sum_sub_distrib, sum_const, card_univ, ← sum_mul, nsmul_eq_mul, Fintype.card_fun,
        Fintype.card_fin]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hk hη]
    · exact absurd rfl hc
  · simp [Real.log_pow]

end ArithmeticProofFramework.FlatRealization.ProdSumUnusedSectionVarsTheory
