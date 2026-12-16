import P.CurvesOverFunctionFields.LieDerivativeTraces.RangeIdentity

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open Module
open scoped Classical

theorem rangeInProof_122.mprInProof (n : ℤ) (m : ℕ) : 6 * ∑ l ∈ Finset.range (m + 1),
    ((l : ℤ) + n * (valuationSubringInProof_2 (m - l) - l + 1)) * (valuationSubringInProof_2 (m - l) + n * (l - valuationSubringInProof_2 (m - l) + 1)) =
      -(((m + 1) ^ 3 - (m + 1)) * ofSupportFiniteCoe n) := by
  have gen : ∀ (a b : ℤ) (r : ℕ), 6 * ∑ l ∈ Finset.range r, ((l : ℤ) + a) * (l + b) =
      (r - 1) * r * (2 * r - 1) + 3 * (a + b) * r * (r - 1) + 6 * a * b * r := fun a b r => by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  rw [Finset.sum_congr rfl (g := fun l : ℕ => ((l : ℤ) + -(n * m)) * (l + (n * (m + 2) - m - 1))) fun l hl => by
    rw [show valuationSubringInProof_2 (m - l) = l - m - 1 by have := Finset.mem_range.1 hl; rw [valuationSubringInProof_2]; omega]
    ring, gen, ofSupportFiniteCoe]
  push_cast
  ring

theorem wittVector_47 : EndConditionCondition_10 := by
  intro fromBlocksIdentity co k A B _ _ _ Y s n T T' α α' hs h h'
  obtain ⟨D, N, b⟩ := h.indicatorIdentity
  obtain ⟨D', N', b'⟩ := h'.indicatorIdentity
  obtain ⟨E, M, hE⟩ : ∃ (E : Finset B) (M : ℕ), ∀ β (m : ℕ), β ∉ E ∨ M < m → ((m : k) ^ 3 - m) * α β (1 - m) = 0 ∧
      ((m : k) ^ 3 - m) * α' β (1 - m) = 0 ∧ (M < m → α β (1 - m) = 0 ∧ α' β (1 - m) = 0) := by
    refine ⟨(h.fin.toFinset ∪ h'.fin.toFinset).image Prod.fst, (h.fin.toFinset ∪ h'.fin.toFinset).sup Prod.snd + 2,
      fun β m c => ?_⟩
    rcases m with _ | _ | m
    · simp
    · simp
    have : (β, m) ∉ h.fin.toFinset ∪ h'.fin.toFinset := fun e => c.elim (· (Finset.mem_image_of_mem _ e)) fun c => by
      have := Finset.le_sup (f := Prod.snd) e
      omega
    rw [show (1 : ℤ) - (m + 1 + 1 : ℕ) = valuationSubringInProof_2 m by rw [valuationSubringInProof_2]; omega]
    have z : α β (valuationSubringInProof_2 m) = 0 ∧ α' β (valuationSubringInProof_2 m) = 0 := by simpa using this
    simp [z]
  rw [(co k A B Y s T T' (D ∪ D' ∪ E) (N + N' + M) hs
    (((fromBlocksIdentity k A B Y).2.2 _ _ _ b).1 _ _ (fun x hx => by simp [hx]) (by omega))
    (((fromBlocksIdentity k A B Y).2.2 _ _ _ b').1 _ _ (fun x hx => by simp [hx]) (by omega))).2, castGtDistinct,
    finsum_eq_sum_of_support_subset (s := (D ∪ D' ∪ E) ×ˢ Finset.range (M + 1)) _ fun x hx => by
      by_contra c
      obtain ⟨z1Impl, z2Impl, -⟩ := hE x.1 x.2 (by simp at c; by_contra! e; exact absurd (c.2.2 e.1) (by omega))
      exact Function.mem_support.1 hx (by rw [mul_sub, ← mul_assoc, ← mul_assoc, z1Impl, z2Impl]; simp), Finset.sum_product, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  have := rangeIdentity_35 (fun m => α' β (1 - m) * α β (1 + m) - α β (1 - m) * α' β (1 + m))
    (fun j l => ((((l : ℤ) + n * (valuationSubringInProof_2 j - l + 1)) * (valuationSubringInProof_2 j + n * (l - valuationSubringInProof_2 j + 1)) : ℤ) : k)) (N + N' + M) M (by omega)
    fun m hm => by simp [(hE β m (Or.inr hm)).2.2 hm]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_, this, Finset.sum_range_succ', mul_add,
    Finset.mul_sum, Finset.mul_sum]
  · simp only [Nat.cast_zero, zero_pow three_ne_zero, sub_self, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    have e := congrArg (Int.cast : ℤ → k) (rangeInProof_122.mprInProof n m)
    rw [Int.cast_mul, Int.cast_sum, Int.cast_ofNat] at e
    rw [← mul_assoc, e]
    push_cast
    ring
  · rw [h.entry, h.entry, h'.entry, h'.entry, show 1 - ((l : ℤ) - valuationSubringInProof_2 j) = valuationSubringInProof_2 j - l + 1 by ring, add_comm 1]
    push_cast
    ring

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
