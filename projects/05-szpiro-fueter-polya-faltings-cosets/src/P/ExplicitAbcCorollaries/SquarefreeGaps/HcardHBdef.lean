module
public import P.ExplicitAbcCorollaries.SquarefreeGaps.SquarefreeConditionCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries

namespace CardFilterCondition_2

private lemma mulLtAdd_6 {J i y : ℕ} (hJImpl : 0 < J) (hi : 1 ≤ i) (h : (i - 1) / J = y) :
    y * J < i ∧ i ≤ y * J + J := by
  subst h
  have h1 := Nat.div_mul_le_self (i - 1) J
  have h2 := Nat.lt_div_mul_add (a := i - 1) hJImpl
  omega

private lemma cardLtFilter {J t : ℕ} (hJImpl : 0 < J) (S : Finset ℕ)
    (hS : ∀ i ∈ S, 1 ≤ i ∧ i ≤ t) :
    S.card < (S.filter (fun i => i ≤ t / J * J)).card + J := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun i => i ≤ t / J * J)
  have hsub : S.filter (fun i => ¬ i ≤ t / J * J) ⊆ Finset.Ioc (t / J * J) t := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_Ioc]
    exact ⟨by omega, (hS i hi.1).2⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Ioc] at hcard
  have h2 := Nat.lt_div_mul_add (a := t) hJImpl
  omega

end CardFilterCondition_2

open CardFilterCondition_2 in
theorem hcardHBdef : CardFilterCondition_2 := by
  intro J t S hJImpl hJt hS hcard
  have hJ0Impl : 0 < J := hJImpl
  set B := t / J with hBdefImpl
  have hJB : J ≤ B := by
    rw [hBdefImpl, Nat.le_div_iff_mul_le hJ0Impl]
    nlinarith
  have hB0 : 0 < B := lt_of_lt_of_le hJ0Impl hJB
  have hBLeSubmoduleSystem : B * J ≤ t := Nat.div_mul_le_self t J
  set S' := S.filter (fun i => i ≤ B * J) with vecMulVecInProof_3
  have hlt : S.card < S'.card + J := cardLtFilter hJ0Impl S hS
  have hmaps : ∀ i ∈ S', (i - 1) / J ∈ Finset.range B := by
    intro i hi
    rw [vecMulVecInProof_3, Finset.mem_filter] at hi
    rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hJ0Impl]
    have := (hS i hi.1).1
    omega
  have hNeInProof : (Finset.range B).Nonempty := Finset.nonempty_range_iff.mpr hB0.ne'
  have hmul : (Finset.range B).card • ((S'.card : ℝ) / B) ≤ (S'.card : ℝ) := by
    rw [Finset.card_range, nsmul_eq_mul]
    have hbasisInr : (0 : ℝ) < B := by exact_mod_cast hB0
    rw [mul_div_cancel₀ _ hbasisInr.ne']
  obtain ⟨y, hy, hMaxBound_3⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps hNeInProof hmul
  rw [Finset.mem_range] at hy
  refine ⟨y * J, ?_, ?_⟩
  · have : (y + 1) * J ≤ B * J := Nat.mul_le_mul_right J hy
    nlinarith
  · have hsub : S'.filter (fun i => (i - 1) / J = y) ⊆
        S.filter (fun i => y * J < i ∧ i ≤ y * J + J) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      have hiS : i ∈ S := (Finset.mem_filter.mp hi.1).1
      exact ⟨hiS, mulLtAdd_6 hJ0Impl (hS i hiS).1 hi.2⟩
    have hle : ((S'.filter (fun i => (i - 1) / J = y)).card : ℝ) ≤
        ((S.filter (fun i => y * J < i ∧ i ≤ y * J + J)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    refine le_trans ?_ (le_trans hMaxBound_3 hle)
    have hbasisInr : (0 : ℝ) < B := by exact_mod_cast hB0
    rw [le_div_iff₀ hbasisInr]
    have hLtDivMulAdd : (J : ℝ) ≤ B := by exact_mod_cast hJB
    have hMulIdentity_463 : (B : ℝ) * J ≤ t := by exact_mod_cast hBLeSubmoduleSystem
    have hCardIdentity_131 : (S.card : ℝ) < S'.card + J := by exact_mod_cast hlt
    have hexpImpl : ((J : ℝ) / 7 - 1) * B = (B * J) / 7 - B := by ring
    rw [hexpImpl]
    linarith

end Arithmetic.IntegerAbcCorollaries
