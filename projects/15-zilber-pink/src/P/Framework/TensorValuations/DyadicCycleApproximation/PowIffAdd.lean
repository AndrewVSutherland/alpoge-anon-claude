module

public import P.Framework.TensorValuations.DyadicCycleApproximation.SubmoduleSpanCondition
import Q.WittVectorsAndTensors.TensorValuationMetrics.SumIteEqOfMemAddRight

@[expose] public section

open Finset

namespace ArithmeticProofFramework.ForAllDataTranscendentalCondition.UnusedVariablesUnusedSectionVarsTheory

open MulUnusedSectionVarsTheory DyadicCycleBound

variable {k D : ℕ}

private theorem existsFilterIdentityAddOneNeZero (S : zMod k → Prop) [DecidablePred S] {c : zMod k → ℝ}
    (hc : ∀ u, (if S u then 1 else 0 : ℝ) = ∑ ξ, c ξ * matrixInProof_191 ℝ k ξ u) (g : zMod k) :
    ∑ u, (if S u ↔ S (u + g) then 0 else 1 : ℝ) =
      2 * #{u | S u} - 2 * (2 ^ k * ∑ ξ, c ξ ^ 2 * matrixInProof_191 ℝ k ξ g) := by
  obtain ⟨f, hf⟩ : ∃ f : zMod k → ℝ, ∀ u, f u = if S u then 1 else 0 := ⟨_, fun _ => rfl⟩
  have key u : (if S u ↔ S (u + g) then 0 else 1 : ℝ) =
      f u + f (u + g) - 2 * (f u * f (u + g)) := by
    simp only [hf]; by_cases S u <;> by_cases S (u + g) <;> simp [*] <;> norm_num
  rw [sum_congr rfl fun u _ => key u, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    show ∑ u, f (u + g) = ∑ u, f u from Equiv.sum_comp (Equiv.addRight g) f, ← conv c g]
  simp only [hf, sum_boole]; simp only [hc]; ring

private theorem minpolyDistinct (g : Fin D → zMod k) (hg : ∀ ξ ≠ 0, 2 * ∑ p, matrixInProof_191 ℝ k ξ (g p) ≤ D)
    (S : zMod k → Prop) [DecidablePred S] : (D : ℝ) * (#{u | S u} * (2 ^ k - #{u | S u})) ≤
      2 ^ k * ∑ p, ∑ u, if S u ↔ S (u + g p) then (0 : ℝ) else 1 := by
  obtain ⟨c, hc0, hc⟩ := castAddEqV fun u => if S u then (1 : ℝ) else 0
  have hs0 : c 0 * 2 ^ k = (#{u | S u} : ℝ) := by simpa using hc0
  have hP : (2 : ℝ) ^ k * ∑ ξ, c ξ ^ 2 = #{u | S u} := by
    have h := existsFilterIdentityAddOneNeZero S hc 0
    simp [matrixIdentity_158 _ (0 : zMod k), matrixEqOne_29] at h
    linarith
  have hb : 2 * ∑ p, ∑ ξ, c ξ ^ 2 * matrixInProof_191 ℝ k ξ (g p) ≤ D * ∑ ξ, c ξ ^ 2 + D * c 0 ^ 2 := by
    rw [sum_comm, mul_sum]
    calc _ ≤ ∑ ξ, (D * c ξ ^ 2 + if ξ = 0 then D * c 0 ^ 2 else 0) := sum_le_sum fun ξ _ => ?_
      _ = _ := by rw [sum_add_distrib, ← mul_sum]; simp
    by_cases h : ξ = 0
    · subst h; simp [matrixEqOne_29]; nlinarith
    · have := mul_le_mul_of_nonneg_left (hg ξ h) (sq_nonneg (c ξ))
      simp only [h, if_false, add_zero, ← mul_sum]; linarith
  rw [sum_congr rfl fun p _ => existsFilterIdentityAddOneNeZero S hc (g p), sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← mul_sum]
  linear_combination (2 ^ k : ℝ) ^ 2 * hb + (D * 2 ^ k : ℝ) * hP +
    (D * (#{u | S u} + c 0 * 2 ^ k) : ℝ) * hs0

private theorem minLeAdd (g : Fin D → zMod k) (hg : ∀ ξ ≠ 0, 2 * ∑ p, matrixInProof_191 ℝ k ξ (g p) ≤ D)
    (S : zMod k → Prop) [DecidablePred S] :
    D * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p : zMod k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
  have h := minpolyDistinct g hg S
  have hN : (2 : ℝ) ^ k = #{u | S u} + #{u | ¬ S u} := by
    norm_cast; rw [card_filter_add_card_filter_not]; simp
  have hC : (#{p : zMod k × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} : ℝ) =
      ∑ p, ∑ u, if S u ↔ S (u + g p) then (0 : ℝ) else 1 := by
    rw [← sum_boole, Fintype.sum_prod_type_right]; simp only [ite_not]
  rw [hN, add_sub_cancel_left] at h
  rw [← Nat.cast_le (α := ℝ)]; push_cast; rw [hC]
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ k)
  rw [hN]
  linear_combination 2 * h + (D * #{u | S u} : ℝ) * min_le_right (#{u | S u} : ℝ) #{u | ¬ S u} +
    (D * #{u | ¬ S u} : ℝ) * min_le_left (#{u | S u} : ℝ) #{u | ¬ S u}

theorem notTrueFilterFalse (hD : 0 < D) {g : Fin D → Fin k → NumberFieldLamCondition}
    (hg : ∀ (S : (Fin k → NumberFieldLamCondition) → Prop) [DecidablePred S], D * min #{u | S u} #{u | ¬ S u} ≤
      2 * #{p : (Fin k → NumberFieldLamCondition) × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))})
    (S : (Fin k → NumberFieldLamCondition) → Prop) (hS : ∀ u p, S u ↔ S (u + g p)) (u v : Fin k → NumberFieldLamCondition) (hu : S u) :
    S v := by
  classical
  by_contra hvImpl
  have h := hg S
  have h0 : #{p : (Fin k → NumberFieldLamCondition) × Fin D | ¬ (S p.1 ↔ S (p.1 + g p.2))} = 0 := by simpa using hS
  rw [h0] at h
  exact (Nat.mul_pos hD (lt_min (card_pos.2 ⟨u, by simpa⟩) (card_pos.2 ⟨v, by simpa⟩))).not_ge h

theorem powIffAdd (a : ℕ) :
    ∃ g : Fin (4 ^ a) → Fin (a * a) → NumberFieldLamCondition, Submodule.span NumberFieldLamCondition (Set.range g) = ⊤ ∧
    ∀ (S : (Fin (a * a) → NumberFieldLamCondition) → Prop) [DecidablePred S],
      4 ^ a * min #{u | S u} #{u | ¬ S u} ≤
        2 * #{p : (Fin (a * a) → NumberFieldLamCondition) × Fin (4 ^ a) | ¬ (S p.1 ↔ S (p.1 + g p.2))} := by
  obtain ⟨g, hg⟩ := rangeEqTop a le_rfl
  have e := @minLeAdd _ _ g (by exact_mod_cast hg)
  refine ⟨g, Submodule.eq_top_iff'.2 fun v => ?_, e⟩
  let M := Submodule.span NumberFieldLamCondition (Set.range g)
  exact notTrueFilterFalse (by positivity) e (· ∈ M)
    (fun u p => (M.add_mem_iff_left (Submodule.subset_span ⟨p, rfl⟩)).symm) 0 v M.zero_mem

end ArithmeticProofFramework.ForAllDataTranscendentalCondition.UnusedVariablesUnusedSectionVarsTheory
