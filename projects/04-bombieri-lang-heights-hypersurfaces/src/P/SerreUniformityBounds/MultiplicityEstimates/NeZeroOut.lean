module
public import P.SerreUniformityBounds.MultiplicityEstimates.PartialDerivFun

@[expose] public section

namespace Corollaries.EllipticTranscendence

private lemma xEqY_68 {p : ℕ} [NeZero p] {x y : ZMod p}
    (h : (((x.val : ℚ) - y.val) / p).den = 1) : x = y := by
  set q : ℚ := ((x.val : ℚ) - y.val) / p with hq
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hnum : (q.num : ℚ) = q := Rat.coe_int_num_of_den_eq_one h
  have e : ((x.val : ℤ) - y.val : ℤ) = p * q.num := by
    have h2 : ((x.val : ℚ) - y.val) = p * q := by rw [hq]; field_simp
    have h3 : ((x.val : ℚ) - y.val) = p * (q.num : ℚ) := by rw [hnum]; exact h2
    exact_mod_cast h3
  have hz : (((x.val : ℤ) - y.val : ℤ) : ZMod p) = 0 := by
    rw [e]; push_cast; simp
  push_cast at hz
  simpa [sub_eq_zero] using hz

theorem neZeroOut : PrimePeriodPairCondition_4 := by
  intro p hp Λ a b h
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have key : elimCexp Λ a - elimCexp Λ b =
      ((((a 0).val : ℚ) - (b 0).val) / p : ℚ) * Λ.ω₁ +
        ((((a 1).val : ℚ) - (b 1).val) / p : ℚ) * Λ.ω₂ := by
    simp only [elimCexp]
    push_cast
    field_simp
    ring
  rw [key, PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice] at h
  funext i
  fin_cases i
  · exact xEqY_68 h.1
  · exact xEqY_68 h.2

end Corollaries.EllipticTranscendence
