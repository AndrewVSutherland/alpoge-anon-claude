module
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.Closed

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.RationalValues
open Polynomial

namespace LinearIndependentAdjoinCondition

def rangeNatDegree_3 {A : Type} [CommRing A] [Algebra ℚ A] (R : MvPolynomial (Fin 2) ℚ) (N : ℕ)
    (a b c : A) : A :=
  ∑ m ∈ R.support, algebraMap ℚ A (R.coeff m) * a ^ m 0 * b ^ m 1 * c ^ (N - m 0 - m 1)

theorem mapSumMapMulEq {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (R : MvPolynomial (Fin 2) ℚ) (N : ℕ) (a b c : A) :
    f (rangeNatDegree_3 R N a b c) = rangeNatDegree_3 R N (f a) (f b) (f c) := by
  simp [rangeNatDegree_3, map_sum, map_mul, map_pow]

theorem aevalIdentity_66 {F : Type} [Field F] [CharZero F] (R : MvPolynomial (Fin 2) ℚ) {N : ℕ}
    (hN : R.totalDegree ≤ N) (a b : F) {c : F} (hc : c ≠ 0) :
    rangeNatDegree_3 R N a b c = c ^ N * MvPolynomial.aeval ![a / c, b / c] R := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum, rangeNatDegree_3]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : m 0 + m 1 ≤ N := by
    have := MvPolynomial.le_totalDegree hm
    simp only [Finsupp.sum_fintype, Fin.sum_univ_two, implies_true] at this
    omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show m 0 + m 1 + k - m 0 - m 1 = k by omega, div_pow, div_pow]
  field_simp
  ring

theorem mvPolynomialNeZero_66 {F : Type} [Field F] [CharZero F] {R : MvPolynomial (Fin 2) ℚ}
    (hR : ¬ MvPolynomial.X 0 ∣ R) {τ : F} (hτ : Transcendental ℚ τ) :
    MvPolynomial.aeval ![0, τ] R ≠ 0 := by
  intro h
  apply hτ
  have hp : Polynomial.aeval τ (MvPolynomial.aeval ![0, (X : ℚ[X])] R) = 0 := by
    have e : (fun i => Polynomial.aeval τ (![0, (X : ℚ[X])] i)) = ![0, τ] := by
      funext i
      fin_cases i <;> simp
    rw [← h, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, e]
  refine ⟨_, fun hp0 => hR ?_, hp⟩
  have key : (Ideal.Quotient.mkₐ ℚ (Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ)})) =
      (Ideal.Quotient.mkₐ ℚ (Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ)})).comp
        (MvPolynomial.aeval ![0, MvPolynomial.X 1]) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp
  have h1 : MvPolynomial.aeval ![(0 : MvPolynomial (Fin 2) ℚ), MvPolynomial.X 1] R =
      Polynomial.aeval (MvPolynomial.X 1) (MvPolynomial.aeval ![0, (X : ℚ[X])] R) := by
    have e : (fun i => Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)
        (![0, (X : ℚ[X])] i)) = ![0, MvPolynomial.X 1] := by
      funext i
      fin_cases i <;> simp
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, e]
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk ℚ,
    key, AlgHom.comp_apply, h1, hp0, map_zero, map_zero]

theorem injectiveInProof_158 {K : Type} [Field K] [CharZero K] (P : ComputableIrreducibleCondition K) :
    Function.Injective P.instMulIdentityCard := by
  have h : (aevalAeval P.x P.y : ℚ[X][X] →ₐ[ℚ] K) =
      (MvPolynomial.aeval ![P.x, P.y]).comp (Bivariate.equivMvPolynomial ℚ).toAlgHom := by
    ext <;> simp [Bivariate.equivMvPolynomial]
  intro g g' hg
  change aevalAeval P.x P.y g = aevalAeval P.x P.y g' at hg
  rw [h, AlgHom.comp_apply, AlgHom.comp_apply] at hg
  exact (Bivariate.equivMvPolynomial ℚ).injective (P.independent hg)

end LinearIndependentAdjoinCondition

open LinearIndependentAdjoinCondition in
theorem algebraicIndependentGtAlgebraMap : LinearIndependentAdjoinCondition := by
  intro K Ω _ _ _ _ P x ρ U V W hU hUx hT
  have hw : aevalAeval x ρ W ≠ 0 := by
    intro h
    apply hT
    rw [h, div_zero]
    exact isAlgebraic_zero
  have hW : W ≠ 0 := by
    rintro rfl
    exact hw (map_zero _)
  have hc : P.instMulIdentityCard W ≠ 0 := fun h =>
    hW (injectiveInProof_158 P (h.trans (map_zero (aevalAeval P.x P.y)).symm))
  have ha : P.instMulIdentityCard U / P.instMulIdentityCard W ≠ 0 :=
    div_ne_zero (fun h => hU (injectiveInProof_158 P (h.trans (map_zero (aevalAeval P.x P.y)).symm))) hc
  rw [algebraicIndependent_iff]
  intro R
  induction hd : R.totalDegree using Nat.strong_induction_on generalizing R with
  | _ d ih =>
  intro hR
  by_cases hX : MvPolynomial.X 0 ∣ R
  · obtain ⟨R', rfl⟩ := hX
    rw [map_mul, MvPolynomial.aeval_X] at hR
    have hR' : MvPolynomial.aeval ![P.instMulIdentityCard U / P.instMulIdentityCard W, P.instMulIdentityCard V / P.instMulIdentityCard W] R' = 0 :=
      (mul_eq_zero.1 hR).resolve_left (by simpa using ha)
    by_cases hMapInjectiveDistinct : R' = 0
    · simp [hMapInjectiveDistinct]
    exfalso
    refine hMapInjectiveDistinct (ih R'.totalDegree ?_ R' rfl hR')
    rw [← hd, MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero _) hMapInjectiveDistinct,
      MvPolynomial.totalDegree_X]
    omega
  · exfalso
    have h1 : rangeNatDegree_3 R d (P.instMulIdentityCard U) (P.instMulIdentityCard V) (P.instMulIdentityCard W) = 0 := by
      rw [aevalIdentity_66 R hd.le _ _ hc, hR, mul_zero]
    have h2 : rangeNatDegree_3 R d U V W = 0 := by
      apply injectiveInProof_158 P
      change aevalAeval P.x P.y _ = aevalAeval P.x P.y 0
      rw [mapSumMapMulEq, map_zero]
      exact h1
    have h3 := congrArg (aevalAeval x ρ) h2
    rw [mapSumMapMulEq, map_zero, hUx, aevalIdentity_66 R hd.le _ _ hw, zero_div] at h3
    exact mvPolynomialNeZero_66 hX hT ((mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ hw))

end Arithmetic.Deduction.RationalValues
