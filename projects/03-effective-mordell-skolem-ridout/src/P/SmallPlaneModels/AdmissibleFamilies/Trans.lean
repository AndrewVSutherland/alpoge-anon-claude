module
public import P.SmallPlaneModels.AdmissibleFamilies.SizeAevalAeval

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction
open Arithmetic.V.EffectiveForm NumberField Polynomial
open scoped Polynomial.Bivariate

namespace SizeMaxSizeCondition

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {x y : K}
  {G : ℕ → ℕ} (hG : ValuationCondition G) {i b : ℕ} {u v w : K}
include hG

private theorem sumMemRange_25 {d : ℕ} {a : ℕ → K} (hd : d ≤ G^[i] b)
    (ha : ∀ j, SizeMaxSizeCondition F J x y (G^[i] b) (a j)) (hvImpl : SizeMaxSizeCondition F J x y (G^[i] b) v) :
    SizeMaxSizeCondition F J x y (G^[i + 3] b) (∑ j ∈ Finset.range (d + 1), a j * v ^ j) := by
  have hcard : (Finset.range (d + 1)).card ≤ G^[i + 2] b := by
    rw [Finset.card_range]
    have h₁ := hG.addLeMax 1 (G^[i] b)
    rw [← Function.iterate_add_apply] at h₁
    exact hG.up (i := 1 + i) (by omega) (by omega)
  refine SizeMaxSizeCondition.mprInProof hG (i := i + 2) hcard fun j hj => ?_
  have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact SizeMaxSizeCondition.mul hG (i := i + 1) (SizeMaxSizeCondition.up hG (ha j) (Nat.le_succ i))
    (SizeMaxSizeCondition.pow hG hvImpl (hj'.trans hd))

theorem aeval {p : F[X]} (h : SizeMaxSizeCondition F J x y (G^[i] b) w) (hp : (sizeMax F J).starRingEndEqPadicAlgCl.size p ≤ G^[i] b) :
    SizeMaxSizeCondition F J x y (G^[i + 5] b) (Polynomial.aeval w p) := by
  rw [aeval_def, eval₂_eq_sum_range]
  refine SizeMaxSizeCondition.up hG (sumMemRange_25 hG (i := i + 1) ?_ ?_ ?_) (by omega)
  · exact hG.up ((sizeMax F J).minpolyBound hG hp) (Nat.le_succ i)
  · exact fun j => const ((sizeMax F J).aevalIdentityLeMax hG hp j)
  · exact SizeMaxSizeCondition.up hG h (Nat.le_succ i)

theorem polynomialAevalAeval {P : F[X][Y]} (hu : SizeMaxSizeCondition F J x y (G^[i] b) u)
    (hvImpl : SizeMaxSizeCondition F J x y (G^[i] b) v) (hP : (sizeMax F J).finsuppEqAdd.size P ≤ G^[i] b) :
    SizeMaxSizeCondition F J x y (G^[i + 10] b) (Polynomial.aevalAeval u v P) := by
  have e : Polynomial.aevalAeval u v P =
      ∑ j ∈ Finset.range (P.natDegree + 1), Polynomial.aeval u (P.coeff j) * v ^ j := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    simp only [map_sum, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
  rw [e]
  refine SizeMaxSizeCondition.up hG (sumMemRange_25 hG (i := i + 6) ?_ ?_ ?_) (by omega)
  · exact hG.up ((sizeMax F J).starRingEndEqPadicAlgCl.minpolyBound hG hP) (by omega)
  · exact fun j => SizeMaxSizeCondition.aeval hG (i := i + 1) (SizeMaxSizeCondition.up hG hu (Nat.le_succ i))
      ((sizeMax F J).starRingEndEqPadicAlgCl.aevalIdentityLeMax hG hP j)
  · exact SizeMaxSizeCondition.up hG hvImpl (by omega)

theorem trans (h : SizeMaxSizeCondition F J u v (G^[i] b) w) (hu : SizeMaxSizeCondition F J x y (G^[i] b) u)
    (hvImpl : SizeMaxSizeCondition F J x y (G^[i] b) v) : SizeMaxSizeCondition F J x y (G^[i + 11] b) w := by
  obtain ⟨P, Q, hP, hQ, hAevalGtElim, e⟩ := h
  have hw : w = Polynomial.aevalAeval u v P / Polynomial.aevalAeval u v Q := by
    rw [← e, mul_div_cancel_right₀ _ hAevalGtElim]
  rw [hw]
  exact SizeMaxSizeCondition.evalLePow hG (i := i + 10) (SizeMaxSizeCondition.polynomialAevalAeval hG hu hvImpl hP)
    (SizeMaxSizeCondition.polynomialAevalAeval hG hu hvImpl hQ)

theorem mvPolynomialEqAlgebraMap {α : Type*} [Finite α] {f : α → K} (hα : Nat.card α ≤ G^[i] b)
    (hf : ∀ a, SizeMaxSizeCondition F J x y (G^[i] b) (f a)) :
    ∃ (P : α → F[X][Y]) (Q : F[X][Y]), (∀ a, (sizeMax F J).finsuppEqAdd.size (P a) ≤ G^[i + 2] b) ∧
      (sizeMax F J).finsuppEqAdd.size Q ≤ G^[i + 2] b ∧ Polynomial.aevalAeval x y Q ≠ 0 ∧
      ∀ a, f a * Polynomial.aevalAeval x y Q = Polynomial.aevalAeval x y (P a) := by
  classical
  have := Fintype.ofFinite α
  unfold SizeMaxSizeCondition at hf
  choose P Q hP hQ hAevalGtElim e using hf
  have hcard : (Finset.univ : Finset α).card ≤ G^[i] b := by
    rwa [Finset.card_univ, ← Nat.card_eq_fintype_card]
  have hcardImpl : ∀ a, (Finset.univ.erase a).card ≤ G^[i] b := fun a => Finset.card_erase_le.trans hcard
  refine ⟨fun a => P a * ∏ c ∈ Finset.univ.erase a, Q c, ∏ c, Q c, fun a => ?_, ?_, ?_, fun a => ?_⟩
  · exact (sizeMax F J).finsuppEqAdd.mulLeMax hG (hG.up (hP a) (Nat.le_succ i))
      ((sizeMax F J).finsuppEqAdd.logLeCard hG (hcardImpl a) fun c _ => hQ c)
  · exact hG.up ((sizeMax F J).finsuppEqAdd.logLeCard hG hcard fun c _ => hQ c) (Nat.le_succ _)
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun c _ => hAevalGtElim c
  · rw [map_mul, map_prod, map_prod,
      ← Finset.mul_prod_erase Finset.univ (fun c => Polynomial.aevalAeval x y (Q c)) (Finset.mem_univ a),
      ← mul_assoc, e a]

end SizeMaxSizeCondition

end Arithmetic.CurveReduction
