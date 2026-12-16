import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.ArtinReciprocity.PrimeDvdPolynomial

namespace DeductionImpl

namespace ArtinReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

theorem primeEqMul {N n : ℕ} (hN : 2 ≤ N) (hn : 0 < n) (B : ℕ) :
    ∃ Q : ℕ, Q.Prime ∧ B < Q ∧ ¬ Q ∣ N ∧ ∃ j : ℕ, Odd j ∧ orderOf (N : ZMod Q) = n * j := by
  obtain ⟨j, hByIdentity_263, hj⟩ := Nat.exists_infinite_primes (max (B + 1) (n + 8))
  have hValuationEqBy_6 : B < j := by have := le_max_left (B + 1) (n + 8); omega
  have hAddEqLeTrans_4 : n + 8 ≤ j := le_trans (le_max_right _ _) hByIdentity_263
  have hjn : n < j := by omega
  obtain ⟨Q, hQ, hdvd, hnd⟩ := primeDvdPolynomial hN hn hj (by omega) hjn
  have : Fact Q.Prime := ⟨hQ⟩
  have hNeInProof : ((n * j : ℕ) : ZMod Q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hnd
  have : NeZero ((n * j : ℕ) : ZMod Q) := ⟨hNeInProof⟩
  have h0 : (((Polynomial.cyclotomic (n * j) ℤ).eval (N : ℤ) : ℤ) : ZMod Q) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hdvd
  have oneLeExpExp : (Polynomial.cyclotomic (n * j) (ZMod Q)).IsRoot (N : ZMod Q) := by
    rw [← Polynomial.map_cyclotomic_int, Polynomial.IsRoot, Polynomial.eval_map]
    rw [show ((N : ℕ) : ZMod Q) = (Int.castRingHom (ZMod Q)) ((N : ℕ) : ℤ) by simp]
    rw [Polynomial.eval₂_hom]
    simpa using h0
  have hprim : IsPrimitiveRoot (N : ZMod Q) (n * j) := Polynomial.isRoot_cyclotomic_iff.mp oneLeExpExp
  have hMulNePosIffNeZero : n * j ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.mul_pos hn hj.pos)
  have inlInr : (N : ZMod Q) ≠ 0 := hprim.ne_zero hMulNePosIffNeZero
  have hordImpl : orderOf (N : ZMod Q) = n * j := hprim.eq_orderOf.symm
  have hCastRingHomEqBy_2 : n * j ∣ Q - 1 := hordImpl ▸ ZMod.orderOf_dvd_card_sub_one inlInr
  have hQ2Impl : 2 ≤ Q := hQ.two_le
  have hle : n * j ≤ Q - 1 := Nat.le_of_dvd (by omega) hCastRingHomEqBy_2
  have hjle : j ≤ n * j := Nat.le_mul_of_pos_left j hn
  refine ⟨Q, hQ, by omega, ?_, j, hj.odd_of_ne_two (by omega), hordImpl⟩
  intro polynomialCondition_12
  exact inlInr ((ZMod.natCast_eq_zero_iff N Q).mpr polynomialCondition_12)

end

end ArtinReciprocity

end DeductionImpl
