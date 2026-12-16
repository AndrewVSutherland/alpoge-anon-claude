module
public import P.ThetaNullHeights.SizedThetaPresentations.Specialise

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ExplicitInequalitiesImpl

open MvPolynomial

variable {c ι B : Type} [CommRing B]

private theorem specialiseEqAeval_2 (w : ι → B) (P : MvPolynomial ι ℤ) :
    specialiseImpl c w (rename Sum.inr P) = C (aeval w P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specialiseImpl]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, rename_X, map_mul]; simp [specialiseImpl]

private theorem specialiseIdentity (w : ι → B) (a : c) :
    specialiseImpl c w (X (Sum.inl a)) = X a := by
  simp [specialiseImpl]

theorem mvPolynomialInductionOn_9 : MvPolynomialSpecialiseCondition := by
  intro c ι B _ N w hw F
  induction F using MvPolynomial.induction_on with
  | C b =>
    obtain ⟨k, P, hP⟩ := hw b
    refine ⟨k, rename Sum.inr P, ?_⟩
    rw [specialiseEqAeval_2, ← hP, map_mul, map_pow, map_natCast]
  | add F G hF hG =>
    obtain ⟨k, P, hP⟩ := hF
    obtain ⟨l, Q, hQ⟩ := hG
    refine ⟨k + l, N ^ l * P + N ^ k * Q, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, map_natCast, ← hP, ← hQ]
    ring
  | mul_X F a hF =>
    obtain ⟨k, P, hP⟩ := hF
    refine ⟨k, P * X (Sum.inl a), ?_⟩
    rw [map_mul, specialiseIdentity, ← hP, mul_assoc]

end Arithmetic.AbelianHeights.ExplicitInequalitiesImpl
