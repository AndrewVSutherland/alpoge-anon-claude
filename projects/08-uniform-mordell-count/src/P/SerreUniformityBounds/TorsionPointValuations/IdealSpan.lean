module

public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section

namespace Corollaries

open PowerSeries

variable {R : Type*} [CommRing R]

theorem powDvdEval_5 (P : Polynomial R) (t₀ : R) (n : ℕ) :
    t₀ ^ n ∣ P.eval t₀ - (trunc n (P : R⟦X⟧)).eval t₀ := by
  have h : (Polynomial.X : Polynomial R) ^ n ∣ P - trunc n (P : R⟦X⟧) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    simp [coeff_trunc, hd]
  obtain ⟨Q, hQ⟩ := h
  refine ⟨Q.eval t₀, ?_⟩
  rw [← Polynomial.eval_sub, hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]

noncomputable def idealSpan_6 (t₀ : R) (n : ℕ) : R⟦X⟧ →+* R ⧸ Ideal.span {t₀ ^ n} where
  toFun φ := Ideal.Quotient.mk _ ((trunc n φ).eval t₀)
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk (Ideal.span {t₀ ^ n})), Ideal.Quotient.eq,
      Ideal.mem_span_singleton, ← dvd_neg, neg_sub]
    simpa using powDvdEval_5 (1 : Polynomial R) t₀ n
  map_mul' φ ψ := by
    rw [← map_mul, ← Polynomial.eval_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton,
      ← trunc_trunc_mul_trunc, ← Polynomial.coe_mul, ← dvd_neg, neg_sub]
    exact powDvdEval_5 _ t₀ n
  map_zero' := by simp
  map_add' φ ψ := by simp [map_add]

theorem idealSpanEqIdeal_2 (t₀ : R) (n : ℕ) (φ : R⟦X⟧) :
    idealSpan_6 t₀ n φ = Ideal.Quotient.mk _ ((trunc n φ).eval t₀) :=
  rfl

theorem idealSpanEqIdeal_4 (t₀ : R) (n : ℕ) (P : Polynomial R) :
    idealSpan_6 t₀ n (P : R⟦X⟧) = Ideal.Quotient.mk _ (P.eval t₀) := by
  rw [idealSpanEqIdeal_2, eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact powDvdEval_5 P t₀ n

theorem idealSpanEqIdeal_3 (t₀ : R) (n : ℕ) (r : R) :
    idealSpan_6 t₀ n (C r) = Ideal.Quotient.mk _ r := by
  simpa using idealSpanEqIdeal_4 t₀ n (Polynomial.C r)

theorem idealSpanEqIdeal (t₀ : R) (n : ℕ) : idealSpan_6 t₀ n X = Ideal.Quotient.mk _ t₀ := by
  simpa using idealSpanEqIdeal_4 t₀ n Polynomial.X

theorem powDvdSub_4 {t₀ x y : R} {n : ℕ}
    (h : Ideal.Quotient.mk (Ideal.span {t₀ ^ n}) x = Ideal.Quotient.mk _ y) : t₀ ^ n ∣ x - y := by
  rwa [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h

theorem idealIdentity_46 {t₀ x y : R} {n : ℕ} (h : t₀ ^ n ∣ x - y) :
    Ideal.Quotient.mk (Ideal.span {t₀ ^ n}) x = Ideal.Quotient.mk _ y := by
  rwa [Ideal.Quotient.eq, Ideal.mem_span_singleton]

end Corollaries
