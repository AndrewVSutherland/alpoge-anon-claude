module
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.Closed

@[expose] public section

namespace Arithmetic.Deduction.RationalValues

namespace TaylorExpansionImpl

open Finset

variable {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)

theorem powEqHasAntidiagonal_2 (a b : K) (n : ℕ) :
    D^[n] (a * b) = ∑ ijImpl ∈ antidiagonal n, (n.choose ijImpl.1 : K) * (D^[ijImpl.1] a * D^[ijImpl.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Finset.sum_antidiagonal_choose_succ_mul
      (fun i j => D^[i] a * D^[j] b), map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun ijImpl hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    have hc : (n.choose ijImpl.2 : K) = n.choose ijImpl.1 := by
      rw [← hij, Nat.choose_symm_add]
    rw [hc, Derivation.leibniz, Derivation.leibniz, Derivation.map_natCast]
    simp only [smul_eq_mul, Function.iterate_succ_apply']
    ring

theorem powEqZero_23 (n : ℕ) : D^[n + 1] 1 = 0 := by
  rw [Function.iterate_succ_apply, Derivation.map_one_eq_zero]
  exact Function.iterate_fixed (map_zero D) n

noncomputable def rootIff : K →+* PowerSeries K where
  toFun z := PowerSeries.mk fun n => D^[n] z / n.factorial
  map_one' := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rcases n with _ | n
    · simp
    · simp [powEqZero_23]
  map_mul' a b := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, powEqHasAntidiagonal_2, sum_div]
    refine sum_congr rfl fun ijImpl hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    simp only [PowerSeries.coeff_mk]
    have h := Nat.add_choose_mul_factorial_mul_factorial ijImpl.1 ijImpl.2
    rw [← Nat.choose_symm_add, hij] at h
    have hc : (n.choose ijImpl.1 : K) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have h' : (n.factorial : K) = n.choose ijImpl.1 * ijImpl.1.factorial * ijImpl.2.factorial := by
      exact_mod_cast h.symm
    rw [h']
    field_simp
  map_zero' := by
    ext n
    simp [Function.iterate_fixed (map_zero D)]
  map_add' a b := by
    ext n
    simp [add_div]

end TaylorExpansionImpl

theorem aevalIdentity_10 : TaylorExpansionImpl := fun _ _ _ D =>
  ⟨TaylorExpansionImpl.rootIff D, fun _ _ => by simp [TaylorExpansionImpl.rootIff]⟩

end Arithmetic.Deduction.RationalValues
