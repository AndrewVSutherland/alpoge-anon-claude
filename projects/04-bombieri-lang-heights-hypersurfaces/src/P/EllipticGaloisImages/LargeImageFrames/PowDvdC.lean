module
public import P.EllipticGaloisImages.LargeImageFrames.Frame
public import P.EllipticGaloisImages.LargeImageFrames.ModularFormDiscriminant
public import P.EllipticGaloisImages.AuxiliaryFunctions.Corollaries

@[expose] public section

namespace Corollaries.LargeModPImage


open Polynomial UpperHalfPlane

theorem powDvdC {E : Type*} [Field E] (ι : E →+* ℂ) (c : E[X]) (τ : ℍ)
    (x : E) (hx : ι x = modularFormDiscriminant τ) (h0 : modularFormDiscriminant τ ≠ 0) (h1728 : modularFormDiscriminant τ ≠ 1728) (m : ℕ)
    (hm : (m : ℕ∞) ≤ analyticOrderAt (fun z : ℂ => (c.map ι).eval (modularFormDiscriminant (ofComplex z))) (τ : ℂ)) :
    (X - C x) ^ m ∣ c := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact dvd_zero _
  obtain ⟨q, hcqImpl, hq⟩ := c.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hc x
  have evalDerivative_2 : q.eval x ≠ 0 := fun h => hq (dvd_iff_isRoot.mpr h)
  have hInrEqEval := analyticAtGtOfComplex_3 modularFormDiscriminant_5 τ
  have hAnalyticOrderAtIdentity : analyticOrderAt (fun z : ℂ => modularFormDiscriminant (ofComplex z) - modularFormDiscriminant τ) (τ : ℂ) = 1 := by
    rw [analyticOrderAtIdentity_2 modularFormDiscriminant_5 τ]
    simp [corollariesInProof_66, h0, h1728]
  have hj : AnalyticAt ℂ (fun z : ℂ => modularFormDiscriminant (ofComplex z)) (τ : ℂ) := by
    convert hInrEqEval.add (analyticAt_const (v := modularFormDiscriminant τ)) using 1
    funext z
    simp
  have hQa : AnalyticAt ℂ (fun z : ℂ => (q.map ι).eval (modularFormDiscriminant (ofComplex z))) (τ : ℂ) := by
    simpa [coe_aeval_eq_eval] using hj.aeval_polynomial (q.map ι)
  have hIsOpenEqErase : analyticOrderAt (fun z : ℂ => (q.map ι).eval (modularFormDiscriminant (ofComplex z))) (τ : ℂ) = 0 := by
    rw [analyticOrderAt_eq_zero]
    right
    rw [ofComplex_apply, eval_map, ← hx, eval₂_at_apply]
    exact (map_ne_zero ι).mpr evalDerivative_2
  have hsplit : (fun z : ℂ => (c.map ι).eval (modularFormDiscriminant (ofComplex z))) =
      (fun z : ℂ => modularFormDiscriminant (ofComplex z) - modularFormDiscriminant τ) ^ c.rootMultiplicity x *
        fun z : ℂ => (q.map ι).eval (modularFormDiscriminant (ofComplex z)) := by
    funext z
    conv_lhs => rw [hcqImpl]
    simp [Polynomial.map_mul, Polynomial.map_pow, hx]
  rw [hsplit, analyticOrderAt_mul (hInrEqEval.pow _) hQa, analyticOrderAt_pow hInrEqEval, hAnalyticOrderAtIdentity, hIsOpenEqErase] at hm
  have hle : m ≤ c.rootMultiplicity x := by simpa using hm
  exact (pow_dvd_pow _ hle).trans (pow_rootMultiplicity_dvd c x)

end Corollaries.LargeModPImage
