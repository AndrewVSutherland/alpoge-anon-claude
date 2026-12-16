module
public import P.EllipticGaloisImages.LargeImageFrames.WeierstrassCurvePrimeNumberFieldData
import P.EllipticGaloisImages.LargeImageFrames.PosHACardCondition
import P.EllipticGaloisImages.FrickeFunctions.PeriodPairNeZero

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

theorem tIdentity_40 {T : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : ∀ v, T.mulVec v = v ∨ T.mulVec v = -v) : T = 1 ∨ T = -1 := by
  have subNeZero : T 1 0 = 0 := by
    rcases h ![1, 0] with h0 | h0 <;>
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h0 1
  have hPermIdentity : T 0 1 = 0 := by
    rcases h ![0, 1] with h1 | h1 <;>
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h1 0
  rcases h ![1, 1] with h2 | h2
  · left
    have a := congrFun h2 0
    have b := congrFun h2 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, subNeZero, hPermIdentity] at a b
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, subNeZero, hPermIdentity]
  · right
    have a := congrFun h2 0
    have b := congrFun h2 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, subNeZero, hPermIdentity] at a b
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, subNeZero, hPermIdentity]

theorem MulVecCondition.divEqIffEq {σ : ℂ ≃+* ℂ} {τ₁ τ₂ : ℍ} {S S' : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hj : modularFormDiscriminant τ₂ ≠ 0 ∧ modularFormDiscriminant τ₂ ≠ 1728) (hS : MulVecCondition σ τ₁ τ₂ S)
    (hS' : MulVecCondition σ τ₁ τ₂ S') (hd : S.det ≠ 0) (hd' : S'.det ≠ 0) : S' = S ∨ S' = -S := by
  have hΔ : periodPair_5 τ₂ ≠ 0 := periodPairNeZero_2 derivWeierstrassPDerivWeierstrass τ₂
  have hJImpl : periodPair_7 τ₂ = modularFormDiscriminant τ₂ := cardCondition_2.2.2.2.1 τ₂
  have hc₄ : periodPair_6 τ₂ ≠ 0 := by
    intro h
    apply hj.1
    rw [← hJImpl, periodPair_7, h]
    simp
  have hValueNeZero_19 : periodPair_8 τ₂ ≠ 0 := by
    intro h
    apply hj.2
    rw [← hJImpl, periodPair_7, div_eq_iff hΔ, periodPair_5, h]
    ring
  have hx : ∀ v, periodPairWeierstrassP p (S'.mulVec v) τ₂ = periodPairWeierstrassP p (S.mulVec v) τ₂ := by
    intro v
    have h := (hS' 0 v).symm.trans (hS 0 v)
    simp only [periodPair_2] at h
    rw [div_left_inj' hΔ] at h
    exact mul_left_cancel₀ (mul_ne_zero hc₄ hValueNeZero_19) h
  have hpmImpl : ∀ v, S'.mulVec v = S.mulVec v ∨ S'.mulVec v = -S.mulVec v := by
    intro v
    by_cases hvImpl : v = 0
    · subst hvImpl
      simp
    have ha : S'.mulVec v ≠ 0 := fun h => hvImpl (Matrix.eq_zero_of_mulVec_eq_zero hd' h)
    have hb : S.mulVec v ≠ 0 := fun h => hvImpl (Matrix.eq_zero_of_mulVec_eq_zero hd h)
    by_contra hc
    rw [not_or] at hc
    exact (cardCondition_4.2.2.2.2.2.1 p _ _ ha hb hc.1 hc.2).1 τ₂ (hx v)
  have hu : IsUnit S.det := isUnit_iff_ne_zero.mpr hd
  have hT : ∀ v, (S⁻¹ * S').mulVec v = v ∨ (S⁻¹ * S').mulVec v = -v := by
    intro v
    rw [← Matrix.mulVec_mulVec]
    rcases hpmImpl v with h | h
    · left
      rw [h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S hu, Matrix.one_mulVec]
    · right
      rw [h, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S hu, Matrix.one_mulVec]
  have hMulIdentity_494 : S' = S * (S⁻¹ * S') := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv S hu, Matrix.one_mul]
  rcases tIdentity_40 hT with h | h
  · left
    rw [hMulIdentity_494, h, Matrix.mul_one]
  · right
    rw [hMulIdentity_494, h, Matrix.mul_neg, Matrix.mul_one]

end Corollaries.LargeModPImage
