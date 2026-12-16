module
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Order.Ring.Int

@[expose] public section

namespace Corollaries

theorem existsIsSquare {t N : ℤ} (h : t ^ 2 < 4 * N) :
    ∃ n : ℤ, ¬ IsSquare (n ^ 2 + t * n + N) := by
  obtain ⟨D, hD⟩ : ∃ D : ℤ, D = 4 * N - t ^ 2 := ⟨_, rfl⟩
  have hNNRealIdentity : 0 < D := by omega
  refine ⟨D + |t|, ?_⟩
  rintro ⟨m, hm⟩
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = 2 * (D + |t|) + t := ⟨_, rfl⟩
  have addBoundCls : -|t| ≤ t := neg_abs_le t
  have ht0Impl : 0 ≤ |t| := abs_nonneg t
  have ha0 : D < a := by omega
  obtain ⟨k, hk0Impl, hk⟩ : ∃ k : ℤ, 0 ≤ k ∧ k * k = 4 * (m * m) := by
    rcases le_total 0 m with hm0 | hm0
    · exact ⟨2 * m, by omega, by grind⟩
    · exact ⟨-(2 * m), by omega, by grind⟩
  have hkkImpl : k * k = a * a + D := by grind
  have hlt : a < k := by
    by_contra hle
    have := mul_self_le_mul_self hk0Impl (not_lt.mp hle)
    omega
  have h1 : (a + 1) * (a + 1) ≤ k * k := mul_self_le_mul_self (by omega) (by omega)
  have h2 : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by grind
  omega

end Corollaries
