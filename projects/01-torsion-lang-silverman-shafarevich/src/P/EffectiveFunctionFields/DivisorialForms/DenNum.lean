module
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.EtaleCoordinates

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra.NumInvSelfTheory
open MvPolynomial Arithmetic.V.EffectiveForm

def derivationInProof_2 {K σ : Type} [CommRing K] (ζ : K) (t : σ → K) (x : K)
    (H : Polynomial (MvPolynomial (Option σ) ℤ)) : K :=
  H.eval₂ (aeval fun o : Option σ => o.elim ζ t).toRingHom x

abbrev spec {σ : Type} (k : Type) [CommRing k] (ω : k) : MvPolynomial (Option σ) ℤ →+* MvPolynomial σ k :=
  (aeval fun o : Option σ => o.elim (C ω) (X : σ → MvPolynomial σ k)).toRingHom

def PolynomialAevalCondition {K k : Type} [CommRing K] [CommRing k] (ζ : K) (ω : k) : Prop :=
  ∀ r : Polynomial ℤ, Polynomial.aeval ζ r = 0 → Polynomial.aeval ω r = 0

def MonicNatDegreeCondition_10 {K σ : Type} [CommRing K] (ζ : K) (t : σ → K) (x : K)
    (W : Polynomial (MvPolynomial (Option σ) ℤ)) : Prop :=
  W.Monic ∧ 0 < W.natDegree ∧ derivationInProof_2 ζ t x W = 0 ∧
    ∀ R : Polynomial (MvPolynomial (Option σ) ℤ), R.natDegree < W.natDegree → derivationInProof_2 ζ t x R = 0 →
      ∀ (k : Type) [Field k] (ω : k), PolynomialAevalCondition ζ ω → R.map (spec k ω) = 0

section Loc
variable {k σ : Type} [Field k]

abbrev LocalizationAwayCarrier_3 (W : Polynomial (MvPolynomial σ k)) (den : MvPolynomial σ k) : Type :=
  Localization.Away (Ideal.Quotient.mk (Ideal.span {W}) (Polynomial.C den))

abbrev polynomialMvPolynomial_34 (W : Polynomial (MvPolynomial σ k)) (den : MvPolynomial σ k) :
    Polynomial (MvPolynomial σ k) →+* LocalizationAwayCarrier_3 W den :=
  (algebraMap (Polynomial (MvPolynomial σ k) ⧸ Ideal.span {W}) (LocalizationAwayCarrier_3 W den)).comp (Ideal.Quotient.mk _)

def mvPolynomialDen {ι : Type} (W : Polynomial (MvPolynomial σ k)) (den : MvPolynomial σ k)
    (num : ι → Polynomial (MvPolynomial σ k)) : MvPolynomial ι k →+* LocalizationAwayCarrier_3 W den :=
  eval₂Hom ((polynomialMvPolynomial_34 W den).comp (Polynomial.C.comp C)) fun l =>
    polynomialMvPolynomial_34 W den (num l) * IsLocalization.Away.invSelf (Ideal.Quotient.mk (Ideal.span {W}) (Polynomial.C den))

structure IdealMvPolynomialBaseDenData {ι : Type} (J : Ideal (MvPolynomial ι k)) (base : σ → MvPolynomial ι k) (P : MvPolynomial ι k)
    (den : MvPolynomial σ k) (num : ι → Polynomial (MvPolynomial σ k)) (W : Polynomial (MvPolynomial σ k)) :
    Prop where
  hEvalMemJ : W.eval₂ (aeval base).toRingHom P ∈ J
  hAevalMemJ : ∀ l, aeval base den * X l - (num l).eval₂ (aeval base).toRingHom P ∈ J
  hDenEqZero : ∀ F ∈ J, mvPolynomialDen W den num F = 0
  hDenIdentity : ∀ j, mvPolynomialDen W den num (base j) = polynomialMvPolynomial_34 W den (Polynomial.C (X j))
  hDenIdentity_2 : mvPolynomialDen W den num P = polynomialMvPolynomial_34 W den Polynomial.X

end Loc
end Arithmetic.EffectiveAlgebra.NumInvSelfTheory
