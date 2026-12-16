import P.FixedDegreeWittMethod.BoundedDegreePolynomials.CardConditionEvalCondition

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps SumAssocPolyTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)

namespace DerivationCoordCondition

variable {s r : ℕ} {φ γ R : Type} [CommRing R]

theorem mvPolynomialIdentity_31 (c : γ → R) (x : ArithmeticFixedDegreeCarrier s r φ → R) (w : Fin s ⊕ Fin r → R)
    (hw : ∀ l, w l = derivationInProof_2 c x (coordImpl (γ := γ) (φ := φ) l))
    (Q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval w (subst c Q) = derivationInProof_2 c x (rename (Sum.map id Sum.inl) Q) := by
  have h : (eval w).comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom =
      (derivationInProof_2 c x).comp (rename (R := ℤ) (Sum.map id (Sum.inl : Fin s ⊕ Fin r → ArithmeticFixedDegreeCarrier s r φ))).toRingHom :=
    MvPolynomial.ringHom_ext (fun a => by simp [derivationInProof_2]) fun i => by
      rcases i with g | l
      · simp [derivationInProof_2]
      · simp [hw l, coordImpl, derivationInProof_2]
  exact RingHom.congr_fun h Q

theorem pderivIdentity_21 [DecidableEq (γ ⊕ (Fin s ⊕ Fin r))] [DecidableEq (Fin s ⊕ Fin r)]
    (c : γ → R) (l : Fin s ⊕ Fin r) (i : γ ⊕ (Fin s ⊕ Fin r)) :
    pderiv l (subst c (X i : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ)) =
      subst c (pderiv (Sum.inr l) (X i)) := by
  rcases i with g | m
  · simp [subst, pderiv_X]
  · by_cases h : m = l
    · subst h; simp [subst, pderiv_X]
    · simp [subst, pderiv_X, h]

theorem pderivEqAeval_2 [DecidableEq (γ ⊕ (Fin s ⊕ Fin r))] [DecidableEq (Fin s ⊕ Fin r)]
    (c : γ → R) (l : Fin s ⊕ Fin r) (Q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    pderiv l (subst c Q) = subst c (pderiv (Sum.inr l) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq =>
    simp only [subst] at hp hq ⊢
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX := pderivIdentity_21 c l i
    simp only [subst] at hp hX ⊢
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul, hp, hX]

end DerivationCoordCondition

open DerivationCoordCondition in
theorem elimMapSum : DerivationCoordCondition := by
  intro s r φ R _ 𝓛 c x z hx hν i
  classical
  rcases i with ⟨i, _ | a⟩
  · exact mvPolynomialIdentity_31 c x z.x hx (𝓛.ρ i)
  · simp only [evalEqZero_4, polynomialFractionRing, Option.elim, map_sum, map_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hx, hν, pderivEqAeval_2, mvPolynomialIdentity_31 c x z.x hx]

end Arithmetic.FixedDegree
