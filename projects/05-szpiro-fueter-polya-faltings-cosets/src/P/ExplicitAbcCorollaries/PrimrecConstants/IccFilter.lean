module
public import P.ExplicitAbcCorollaries.PrimrecConstants.ArithmeticConditionCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries

namespace ArithmeticConditionCondition_108

theorem cardLeLog_6 (X : ℕ) (s : Finset ℕ) (hs : ∀ x ∈ s, 1 ≤ x ∧ x ≤ X)
    (hMatrixBound : ∀ x ∈ s, ∀ y ∈ s, x < y → 2 * x ≤ y) : s.card ≤ Nat.log 2 X + 1 := by
  induction X using Nat.strong_induction_on generalizing s with
  | _ X ih =>
  rcases s.eq_empty_or_nonempty with rfl | hNeInProof
  · simp
  have hm : s.max' hNeInProof ∈ s := s.max'_mem hNeInProof
  have hsub : ∀ x ∈ s.erase (s.max' hNeInProof), 1 ≤ x ∧ x ≤ X / 2 := by
    intro x hx
    obtain ⟨hxm, hxs⟩ := Finset.mem_erase.1 hx
    have hlt : x < s.max' hNeInProof := lt_of_le_of_ne (s.le_max' x hxs) hxm
    have h2 := hMatrixBound x hxs _ hm hlt
    have realInProof_58 := (hs _ hm).2
    exact ⟨(hs x hxs).1, by omega⟩
  have hcard : s.card = (s.erase (s.max' hNeInProof)).card + 1 := (Finset.card_erase_add_one hm).symm
  rcases Nat.lt_or_ge X 2 with hX | hX
  · have hzeroImpl : (s.erase (s.max' hNeInProof)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have := hsub x hx
      omega
    omega
  · have ih' := ih (X / 2) (Nat.div_lt_self (by omega) (by norm_num)) (s.erase (s.max' hNeInProof)) hsub
      (fun x hx y hy hxy =>
        hMatrixBound x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy)
    have differentiableOnEqExp : Nat.log 2 (X / 2) = Nat.log 2 X - 1 := Nat.log_div_base 2 X
    have hpos : 1 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by norm_num) (by rw [pow_one]; exact hX)
    omega

end ArithmeticConditionCondition_108

theorem iccFilter_2 : ArithmeticConditionCondition_108 := by
  classical
  intro hMatrixBound b d X hb hd
  have hsetImpl : {a : ℕ | 1 ≤ a ∧ a ≤ X ∧ ∃ c : ℕ, d ^ 3 * c ^ 2 = b ^ 3 * a ^ 2 + 1} =
      ↑((Finset.Icc 1 X).filter (fun a => ∃ c : ℕ, d ^ 3 * c ^ 2 = b ^ 3 * a ^ 2 + 1)) := by
    ext a
    simp [and_assoc]
  rw [hsetImpl, Set.ncard_coe_finset]
  apply ArithmeticConditionCondition_108.cardLeLog_6
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx
    exact hx.1
  · intro x hx y hy hxy
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx hy
    obtain ⟨⟨hx1, -⟩, c, hc⟩ := hx
    obtain ⟨-, c', hc'⟩ := hy
    exact hMatrixBound x b c d y c' hx1 hb hd hc hc' hxy

end Arithmetic.IntegerAbcCorollaries
