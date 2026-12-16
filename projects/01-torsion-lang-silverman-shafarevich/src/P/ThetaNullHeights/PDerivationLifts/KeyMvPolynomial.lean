module

public import P.ThetaNullHeights.PDerivationLifts.ArithmeticAbelianHeightsCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

open MvPolynomial

private noncomputable def mvPolynomialInProof_781 {σ T : Type} [CommRing T] (P : MvPolynomial σ T)
    (a : σ → T) : MvPolynomial Unit (MvPolynomial σ T) :=
  eval₂ (C.comp C) (fun i => C (X i) + X () * C (C (a i))) P

private lemma mvPolynomialEqEval_24 {σ T S : Type} [CommRing T] [CommRing S] (P : MvPolynomial σ T)
    (a : σ → T) (φ : MvPolynomial Unit (MvPolynomial σ T) →+* S) :
    φ (mvPolynomialInProof_781 P a) =
      eval₂ ((φ.comp C).comp C) (fun i => φ (C (X i)) + φ (X ()) * φ (C (C (a i)))) P := by
  rw [mvPolynomialInProof_781, eval₂_comp_left]
  congr 1
  funext i
  simp

theorem keyMvPolynomial_8 : ArithmeticAbelianHeightsCondition_69 := by
  intro hfunImpl k T σ _ _ _ _ P a hP S _ x t z
  have key : mvPolynomialInProof_781 P a = C P := by
    refine hfunImpl k (MvPolynomial σ T) Unit _ _ fun w => ?_
    have hC : (eval fun i => algebraMap k (MvPolynomial σ T) (w i)).comp C = RingHom.id _ :=
      RingHom.ext fun _ => eval_C _
    have hw := hP (w ())
    rw [aeval_def, algebraMap_eq] at hw
    rw [mvPolynomialEqEval_24, eval_C, hC, RingHom.id_comp]
    simpa [Algebra.smul_def, MvPolynomial.algebraMap_apply] using hw
  have h := congrArg (eval₂Hom (eval₂Hom x t) fun _ => z) key
  rw [mvPolynomialEqEval_24] at h
  simpa using h

end Arithmetic.AbelianHeights.PDerivationLifts
