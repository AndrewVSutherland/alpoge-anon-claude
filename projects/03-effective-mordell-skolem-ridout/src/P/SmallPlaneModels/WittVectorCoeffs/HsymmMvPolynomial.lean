module
public import P.SmallPlaneModels.WittVectorCoeffs.ArithmeticCondition

public section

namespace Arithmetic.CurveReduction.RootParFinrankBoundJacData

open Polynomial

private theorem depIdentity_10 (p : ℕ) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (a b : R) : f (depInProof_6 p a b) = depInProof_6 p (f a) (f b) := by
  simp only [depInProof_6, map_neg, map_sum, map_mul, map_pow, map_natCast]

private theorem depIdentity_93 (p : ℕ) {R : Type} [CommRing R] (c a b : R) :
    depInProof_6 p (c * a) (c * b) = c ^ p * depInProof_6 p a b := by
  simp only [depInProof_6, mul_neg, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun m hm => ?_)
  rw [← Nat.add_sub_cancel' (Finset.mem_Ioo.1 hm).2.le, pow_add, Nat.add_sub_cancel_left]
  ring

private theorem depLeP (p : ℕ) {R : Type} [CommRing R] (b d : R) :
    (depInProof_6 p (X - C b) (C d)).natDegree ≤ p := by
  rw [depInProof_6, natDegree_neg]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [← C_pow]
  refine (natDegree_mul_C_le _ _).trans (natDegree_mul_le.trans ?_)
  rw [natDegree_natCast, zero_add]
  exact natDegree_pow_le.trans ((Nat.mul_le_mul_left _ (natDegree_X_sub_C_le b)).trans
    (by have := (Finset.mem_Ioo.1 hm).2; omega))

private theorem mvPolynomialInProof_995 (hmul : PrimeDepCondition_15) {p : ℕ} (hp : p.Prime) :
    let r : MvPolynomial (Fin 3) ℤ := .X 0
    let b : MvPolynomial (Fin 3) ℤ := .X 1
    let s : MvPolynomial (Fin 3) ℤ := .X 2
    depInProof_6 p r b = depInProof_6 p b r ∧
      depInProof_6 p r b + depInProof_6 p s (r + b) = depInProof_6 p s r + depInProof_6 p (s + r) b := by
  intro r b s
  have hp0 : (p : MvPolynomial (Fin 3) ℤ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have h := hmul p hp (MvPolynomial (Fin 3) ℤ)
  refine ⟨mul_left_cancel₀ hp0 ?_, mul_left_cancel₀ hp0 ?_⟩
  · rw [h, h]; ring
  · rw [mul_add, mul_add, h, h, h, h]; ring

theorem hsymmMvPolynomial : ArithmeticCondition_151 := by
  intro hmul p hp R _
  obtain ⟨hsymm, hRedIdentity_4⟩ := mvPolynomialInProof_995 hmul hp
  refine ⟨fun S _ f a b => depIdentity_10 p f a b, fun a b => ?_, depIdentity_93 p,
    fun r b s => ?_, depLeP p⟩
  · simpa [depIdentity_10] using congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) ![a, b, 0]) hsymm
  · have h := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) ![r, b, s]) hRedIdentity_4
    simp only [map_add, depIdentity_10] at h
    simpa using h

end Arithmetic.CurveReduction.RootParFinrankBoundJacData
