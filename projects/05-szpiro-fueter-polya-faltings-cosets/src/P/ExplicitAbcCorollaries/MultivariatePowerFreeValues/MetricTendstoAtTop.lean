module
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.CorollariesCondition2

public section

noncomputable section

namespace Corollaries

open Finset Filter Topology

private lemma qDvdMvPolynomial_2 {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (q : ℤ)
    (x y : Fin n → ℤ) (h : ∀ i, q ∣ x i - y i) :
    q ∣ MvPolynomial.eval x F - MvPolynomial.eval y F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr =>
    simp only [map_add, add_sub_add_comm]
    exact dvd_add hp hr
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    have e : MvPolynomial.eval x p * x i - MvPolynomial.eval y p * y i =
        (MvPolynomial.eval x p - MvPolynomial.eval y p) * x i +
          MvPolynomial.eval y p * (x i - y i) := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (h i) _)

private lemma qDvdMvPolynomial {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (q : ℤ)
    (x : Fin n → ℤ) (i : Fin n) :
    q ∣ MvPolynomial.eval (x + Pi.single i q) F - MvPolynomial.eval x F := by
  apply qDvdMvPolynomial_2
  intro j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

theorem metricTendstoAtTop : CorollariesUpdateConditionCondition_2 := by
  intro hLam hclosedInProof_4 hdescInProof_3 n F k hk argumentInProof_9 η hη δ hδ
  obtain ⟨z₁, X₁, hX₁⟩ := argumentInProof_9 η hη (δ / 3) (by positivity)
  obtain ⟨z₂, hz₂⟩ := Metric.tendsto_atTop.1 (hLam n F k) (δ / 3) (by positivity)
  set z := max z₁ z₂ with hz
  set Q : ℕ := ∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k with hQ
  have hQPos : 0 < Q :=
    Finset.prod_pos fun p hp => pow_pos (Nat.Prime.pos (mem_filter.1 hp).2) _
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop hη).eventually_ge_atTop (6 * n * Q / δ))
  refine ⟨max (max X₁ X₂) 1, fun X hX a b hENNRealEqBy => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXPos : 0 < X := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hX)
  have hL : 0 < X ^ η := Real.rpow_pos_of_pos hXPos η
  obtain ⟨ValuationCondition, filterInProof_55⟩ : ∃ ValuationCondition : (Fin n → ℤ) → Prop, ValuationCondition = fun x =>
      ∀ p ∈ (range (z + 1)).filter Nat.Prime, ¬ (p : ℤ) ^ k ∣ MvPolynomial.eval x F :=
    ⟨_, rfl⟩
  classical
  have hDvdTrans : ∀ (x : Fin n → ℤ) (i : Fin n),
      ValuationCondition (x + Pi.single i (Q : ℤ)) ↔ ValuationCondition x := by
    intro x i
    subst filterInProof_55
    refine forall₂_congr fun p hp => not_congr ?_
    apply dvd_iff_dvd_of_dvd_sub
    refine dvd_trans ?_ (qDvdMvPolynomial F (Q : ℤ) x i)
    exact_mod_cast Finset.dvd_prod_of_mem (fun p => p ^ k) hp
  have hG₀ : (#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (Q : ℤ) - 1) | ValuationCondition x} : ℝ) =
      (Q : ℝ) ^ n * powerFreePartialProduct F k z := by
    subst filterInProof_55
    convert hclosedInProof_4 n F k z
  have hNatDegreeEqLeAntisymm : (0 : ℝ) < (Q : ℝ) ^ n := pow_pos (by exact_mod_cast hQPos) n
  have shiftInProof_6 := hdescInProof_3 n ValuationCondition Q hQPos hDvdTrans a b (X ^ η) hL fun i => (hENNRealEqBy i).2.2
  rw [hG₀, mul_div_assoc, mul_div_cancel_left₀ _ hNatDegreeEqLeAntisymm.ne'] at shiftInProof_6
  have hT : (iccFilter F z a b : ℝ) ≤ δ / 3 * #(Icc a b) := by
    refine le_trans ?_ (hX₁ X hX1 a b hENNRealEqBy)
    unfold iccFilter
    refine Nat.cast_le.2 (card_le_card fun x hx => ?_)
    simp only [mem_filter] at hx ⊢
    obtain ⟨hxB, p, hp, hPowEqPolynomial_2, hd⟩ := hx
    exact ⟨hxB, p, hp, lt_of_le_of_lt (le_max_left _ _) hPowEqPolynomial_2, hd⟩
  have pointInProof_17 : (mvPowerFreeCount F k a b : ℝ) ≤ #{x ∈ Icc a b | ValuationCondition x} := by
    unfold mvPowerFreeCount
    refine Nat.cast_le.2 (card_le_card fun x hx => ?_)
    simp only [mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    subst filterInProof_55
    exact fun p hp => hx.2.2 p (mem_filter.1 hp).2
  have encodeInProof_10 : (#{x ∈ Icc a b | ValuationCondition x} : ℝ) ≤
      (mvPowerFreeCount F k a b : ℝ) + iccFilter F z a b := by
    unfold mvPowerFreeCount iccFilter
    rw [← Nat.cast_add, Nat.cast_le]
    refine le_trans (card_le_card fun x hx => ?_) (card_union_le _ _)
    simp only [mem_filter, mem_union] at hx ⊢
    obtain ⟨hxB, hSubalgebraEqLeTrans⟩ := hx
    by_cases hpf : IsPowerFree k (MvPolynomial.eval x F)
    · exact Or.inl ⟨hxB, hpf⟩
    · refine Or.inr ⟨hxB, ?_⟩
      by_cases h0 : MvPolynomial.eval x F = 0
      · obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (z + 1)
        exact ⟨p, hpp, hp, by rw [h0]; exact dvd_zero _⟩
      · have : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ^ k ∣ MvPolynomial.eval x F := by
          by_contra hNeInProof
          push Not at hNeInProof
          exact hpf ⟨h0, hNeInProof⟩
        obtain ⟨p, hp, hd⟩ := this
        refine ⟨p, hp, ?_, dvd_trans (pow_dvd_pow _ hk) hd⟩
        by_contra hpz
        push Not at hpz
        subst filterInProof_55
        exact hSubalgebraEqLeTrans p (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le hpz), hp⟩) hd
  have hN : (0 : ℝ) ≤ #(Icc a b) := Nat.cast_nonneg _
  have he : 2 * n * Q / X ^ η ≤ δ / 3 := by
    have h6Impl := (div_le_iff₀ hδ).1 (hX₂ X hX2)
    rw [div_le_iff₀ hL]
    nlinarith
  have heImpl := mul_le_mul_of_nonneg_right he hN
  have hPc := abs_lt.1 (by simpa [Real.dist_eq] using hz₂ z (le_max_right _ _))
  have hP1 := mul_le_mul_of_nonneg_right hPc.1.le hN
  have hP2 := mul_le_mul_of_nonneg_right hPc.2.le hN
  have hB := abs_le.1 shiftInProof_6
  rw [abs_le]
  constructor <;> nlinarith
