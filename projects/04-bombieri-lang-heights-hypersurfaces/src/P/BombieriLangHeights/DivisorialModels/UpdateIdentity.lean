module
public import P.BombieriLangHeights.DivisorialModels.ValuationValuationSubring
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section

noncomputable section
namespace Arithmetic.DivisorialModels
open Arithmetic.CompleteVarieties MvPolynomial

namespace EtaleCoordinatesAlgOfSizeCondition

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem updateIdentity_32 {d : Fin n → Derivation ℚ K K} {u : Fin n → K} (h : ArithmeticCondition_11 d u) (i : Fin n) (x : K) :
    arithmeticEqMvPolynomial d (Function.update u i x) = d i x := by
  classical
  have hM : (Matrix.of fun a b => d b (Function.update u i x a)) =
      ((1 : Matrix (Fin n) (Fin n) K).updateCol i fun b => d b x).transpose := by
    ext a b
    by_cases ha : a = i
    · subst ha
      simp
    · simp only [Matrix.of_apply, Matrix.transpose_apply, Matrix.updateCol_apply, Function.update_of_ne ha,
        if_neg ha, Matrix.one_apply, h b a]
  rw [arithmeticEqMvPolynomial, hM, Matrix.det_transpose, ← Matrix.cramer_apply, Matrix.cramer_one]
  rfl

theorem mvPolynomialIdentity_9 (δ : Derivation ℚ K K) (u : Fin n → K) (P : MvPolynomial (Fin n) ℚ) :
    δ (aeval u P) = ∑ i, aeval u (pderiv i P) * δ (u i) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using δ.map_algebraMap a
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p j hp =>
    have hX : ∑ i, aeval u p * aeval u (pderiv i (X j : MvPolynomial (Fin n) ℚ)) * δ (u i) =
        aeval u p * δ (u j) := by
      rw [Finset.sum_eq_single j (fun i _ hij => by rw [pderiv_X_of_ne (Ne.symm hij)]; simp)
        (by simp)]
      simp
    have htermImpl : ∀ i, aeval u (pderiv i (p * X j)) * δ (u i) =
        u j * (aeval u (pderiv i p) * δ (u i)) +
          aeval u p * aeval u (pderiv i (X j : MvPolynomial (Fin n) ℚ)) * δ (u i) := by
      intro i
      rw [pderiv_mul, map_add, map_mul, map_mul, aeval_X]
      ring
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul,
      Finset.sum_congr rfl fun i _ => htermImpl i, Finset.sum_add_distrib, hX, Finset.mul_sum]
    ring

theorem algebraicIndependent_28 {d : Fin n → Derivation ℚ K K} {u : Fin n → K} (h : arithmeticEqMvPolynomial d u ≠ 0) :
    AlgebraicIndependent ℚ u := by
  classical
  have hAevalIdentity_16 : ∀ P : MvPolynomial (Fin n) ℚ, aeval u P = 0 → ∀ i, aeval u (pderiv i P) = 0 := by
    intro P hP
    by_contra hNeInProof
    push_neg at hNeInProof
    obtain ⟨i, hi⟩ := hNeInProof
    apply h
    rw [arithmeticEqMvPolynomial, ← Matrix.exists_vecMul_eq_zero_iff]
    refine ⟨fun i => aeval u (pderiv i P), fun h0 => hi (congrFun h0 i), funext fun k => ?_⟩
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← mvPolynomialIdentity_9, hP, map_zero]
  rw [algebraicIndependent_iff]
  intro P hP
  induction hm : P.totalDegree using Nat.strong_induction_on generalizing P with
  | _ m ih =>
  by_contra hP0
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · rw [h0, totalDegree_eq_zero_iff_eq_C] at hm
    rw [hm, aeval_C, map_eq_zero_iff _ (algebraMap ℚ K).injective] at hP
    exact hP0 (by rw [hm, hP, map_zero])
  · obtain ⟨s, hs, hDegreeIdentity⟩ := Finset.exists_mem_eq_sup P.support
      (Finset.nonempty_of_ne_empty (mt support_eq_empty.mp hP0)) fun s => s.sum fun _ e => e
    have hsmImpl : (s.sum fun _ e => e) = m := by rw [← hDegreeIdentity]; exact hm
    obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
      by_contra hallImpl
      push_neg at hallImpl
      have : s = 0 := Finsupp.ext hallImpl
      rw [this, Finsupp.sum_zero_index] at hsmImpl
      omega
    have hle : Finsupp.single i 1 ≤ s := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
    have hcoeff : (pderiv i P).coeff (s - Finsupp.single i 1) ≠ 0 := by
      rw [coeff_pderiv, tsub_add_cancel_of_le hle]
      exact mul_ne_zero (mem_support_iff.mp hs) (Nat.cast_add_one_ne_zero _)
    have hlt : (pderiv i P).totalDegree < m := by
      rw [totalDegree, Finset.sup_lt_iff (by simpa using hpos)]
      intro t ht
      have ht' : P.coeff (t + Finsupp.single i 1) ≠ 0 := by
        intro h0
        rw [mem_support_iff, coeff_pderiv, h0, zero_mul] at ht
        exact ht rfl
      have := le_totalDegree (mem_support_iff.mpr ht')
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
        hm] at this
      omega
    exact hcoeff (by rw [ih _ hlt (pderiv i P) (hAevalIdentity_16 P hP i) rfl]; simp)

theorem isIntegralDistinct_2 {d : Fin n → Derivation ℚ K K} {u : Fin n → K} (h : arithmeticEqMvPolynomial d u ≠ 0) :
    ∃ D : Fin n → Derivation ℚ K K, ArithmeticCondition_11 D u ∧ ∀ u', arithmeticEqMvPolynomial d u' = arithmeticEqMvPolynomial D u' * arithmeticEqMvPolynomial d u := by
  classical
  set M : Matrix (Fin n) (Fin n) K := Matrix.of fun a b => d b (u a) with hMdefImpl
  have hU : IsUnit M.det := isUnit_iff_ne_zero.mpr h
  let D : Fin n → Derivation ℚ K K := fun j => ∑ k, M⁻¹ k j • d k
  have hD : ∀ j x, D j x = ∑ k, d k x * M⁻¹ k j := by
    intro j x
    simp [D, Derivation.coe_sum_linearMap, mul_comm]
  refine ⟨D, fun i j => ?_, fun u' => ?_⟩
  · have := congrFun (congrFun (Matrix.mul_nonsing_inv M hU) j) i
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [hD, eq_comm]
    simpa [M, eq_comm] using this.symm
  · have hprodImpl : (Matrix.of fun a b => D b (u' a)) = (Matrix.of fun a b => d b (u' a)) * M⁻¹ := by
      ext a b
      simp [hD, Matrix.mul_apply]
    show (Matrix.of fun a b => d b (u' a)).det = (Matrix.of fun a b => D b (u' a)).det * M.det
    have hinv := Matrix.det_nonsing_inv_mul_det M hU
    rw [hprodImpl, Matrix.det_mul]
    linear_combination (-(Matrix.of fun a b => d b (u' a)).det) * hinv

end EtaleCoordinatesAlgOfSizeCondition

public theorem updateIdentity_6 : EtaleCoordinatesAlgOfSizeCondition := fun _ _ _ _ _ _ =>
  ⟨fun h i x => EtaleCoordinatesAlgOfSizeCondition.updateIdentity_32 h i x,
    fun h => ⟨EtaleCoordinatesAlgOfSizeCondition.algebraicIndependent_28 h, EtaleCoordinatesAlgOfSizeCondition.isIntegralDistinct_2 h⟩⟩

end Arithmetic.DivisorialModels
