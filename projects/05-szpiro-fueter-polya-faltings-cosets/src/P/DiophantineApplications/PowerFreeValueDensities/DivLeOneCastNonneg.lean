module

public import P.DiophantineApplications.PowerFreeValueDensities.CorollariesUpdateConditionCondition3

@[expose] public section

noncomputable section

namespace Corollaries.PowerFreeValues

open Finset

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

private lemma rangeLePow_26 (k z : ℕ) :
    ∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k ≤ 4 ^ (k * z) := by
  rw [Finset.prod_pow, mul_comm k z, pow_mul]
  have h := primorial_le_four_pow z
  unfold primorial at h
  exact Nat.pow_le_pow_left h k

private lemma mLePow_2 {M X : ℝ} (a : ℕ) (hM : 0 ≤ M) (hX : M ^ (a + 1) ≤ X) :
    M ≤ X ^ (1 / ((a : ℝ) + 1)) := by
  have h1 : (M ^ (a + 1)) ^ (1 / ((a : ℝ) + 1)) ≤ X ^ (1 / ((a : ℝ) + 1)) :=
    Real.rpow_le_rpow (pow_nonneg hM _) hX (by positivity)
  have h2 : (M ^ (a + 1)) ^ (1 / ((a : ℝ) + 1)) = M := by
    rw [one_div, show ((a : ℝ) + 1) = ((a + 1 : ℕ) : ℝ) by push_cast; ring]
    exact Real.pow_rpow_inv_natCast hM (Nat.succ_ne_zero a)
  rwa [h2] at h1

theorem divLeOneCastNonneg_5 : CorollariesUpdateConditionCondition_16 := by
  intro hclosedInProof_4 hdescInProof_3 existsMemOfMeasureNeZeroOfAe argumentInProof_9 C hC n F hF e H hFH k hk a b X hX lo hi hENNRealEqBy
  set z := arithmeticAbelianHeights_15 n e H a (3 * b + 2) with hz
  have hValuePos_37 : (0 : ℝ) < 1 / ((a : ℝ) + 1) := by positivity
  have hOneBound_22 : 1 / ((a : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  set Q : ℕ := ∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k with hQ
  have hQPos : 0 < Q :=
    Finset.prod_pos fun p hp => pow_pos (Nat.Prime.pos (mem_filter.1 hp).2) _
  have hMapSubLeIdentity : Q ≤ 4 ^ (k * z) := rangeLePow_26 k z
  set M : ℕ := 6 * n * (b + 1) * 4 ^ (k * z) + 1 with hM
  have hAddEqBy_192 : ((sInfRange C n e H a (3 * b + 2) : ℕ) : ℝ) ≤ X := by
    refine le_trans ?_ hX
    exact_mod_cast Nat.le_add_right _ _
  have hXLePow : (M : ℝ) ^ (a + 1) ≤ X := by
    refine le_trans ?_ hX
    have h : M ^ (a + 1) ≤ sInfRange C n e H a (3 * b + 2) + M ^ (a + 1) :=
      Nat.le_add_left _ _
    exact_mod_cast h
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.le_add_left 1 _
  have hX1 : 1 ≤ X := le_trans (one_le_pow₀ hM1) hXLePow
  have hXPos : 0 < X := by linarith
  have hL : (M : ℝ) ≤ X ^ (1 / ((a : ℝ) + 1)) :=
    mLePow_2 a (by positivity) hXLePow
  have hAbsPosIdentity : 0 < X ^ (1 / ((a : ℝ) + 1)) := Real.rpow_pos_of_pos hXPos _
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
  have shiftInProof_6 := hdescInProof_3 n ValuationCondition Q hQPos hDvdTrans lo hi (X ^ (1 / ((a : ℝ) + 1))) hAbsPosIdentity
    fun i => (hENNRealEqBy i).2.2
  rw [hG₀, mul_div_assoc, mul_div_cancel_left₀ _ hNatDegreeEqLeAntisymm.ne'] at shiftInProof_6
  have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have h3 : ((3 * b + 2 : ℕ) : ℝ) + 1 = 3 * ((b : ℝ) + 1) := by push_cast; ring
  have hLoHi : ∀ X' ≥ ((sInfRange C n e H a (3 * b + 2) : ℕ) : ℝ), ∀ lo' hi' : Fin n → ℤ,
      IsWideBox X' (1 / ((a : ℝ) + 1)) lo' hi' →
        (iccFilter F z lo' hi' : ℝ) ≤ 1 / (3 * ((b : ℝ) + 1)) * #(Icc lo' hi') := by
    intro X' hX' lo' hi' hTailEqSucc
    refine (argumentInProof_9 C hC n F hF e H hFH a (3 * b + 2) X' hX' lo' hi' hTailEqSucc).trans (le_of_eq ?_)
    rw [h3]
    ring
  have hT := hLoHi X hAddEqBy_192.ge lo hi hENNRealEqBy
  have hD := existsMemOfMeasureNeZeroOfAe n F k z (1 / (3 * ((b : ℝ) + 1))) (1 / ((a : ℝ) + 1))
    ((sInfRange C n e H a (3 * b + 2) : ℕ) : ℝ) hk hValuePos_37 hOneBound_22 hLoHi
  have pointInProof_17 : (mvPowerFreeCount F k lo hi : ℝ) ≤ #{x ∈ Icc lo hi | ValuationCondition x} := by
    unfold mvPowerFreeCount
    refine Nat.cast_le.2 (card_le_card fun x hx => ?_)
    simp only [mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    subst filterInProof_55
    exact fun p hp => hx.2.2 p (mem_filter.1 hp).2
  have encodeInProof_10 : (#{x ∈ Icc lo hi | ValuationCondition x} : ℝ) ≤
      (mvPowerFreeCount F k lo hi : ℝ) + iccFilter F z lo hi := by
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
  have he : 2 * n * Q / X ^ (1 / ((a : ℝ) + 1)) ≤ 1 / (3 * ((b : ℝ) + 1)) := by
    rw [div_le_div_iff₀ hAbsPosIdentity (by positivity)]
    have hExpIdentity_26 : (Q : ℝ) ≤ 4 ^ (k * z) := by exact_mod_cast hMapSubLeIdentity
    have hMr : (M : ℝ) = 6 * n * ((b : ℝ) + 1) * 4 ^ (k * z) + 1 := by
      rw [hM]
      push_cast
      ring
    have hprodImpl : (n : ℝ) * ((b : ℝ) + 1) * Q ≤ n * ((b : ℝ) + 1) * 4 ^ (k * z) :=
      mul_le_mul_of_nonneg_left hExpIdentity_26 (by positivity)
    nlinarith
  have hN : (0 : ℝ) ≤ #(Icc lo hi) := Nat.cast_nonneg _
  have heImpl := mul_le_mul_of_nonneg_right he hN
  have hD1 := mul_le_mul_of_nonneg_right hD.1 hN
  have hD2Impl := mul_le_mul_of_nonneg_right hD.2 hN
  have hB := abs_le.1 shiftInProof_6
  have hw : (#(Icc lo hi) : ℝ) / ((b : ℝ) + 1) =
      3 * (1 / (3 * ((b : ℝ) + 1)) * #(Icc lo hi)) := by
    field_simp
  rw [abs_le, hw]
  constructor <;> nlinarith

end Corollaries.PowerFreeValues
