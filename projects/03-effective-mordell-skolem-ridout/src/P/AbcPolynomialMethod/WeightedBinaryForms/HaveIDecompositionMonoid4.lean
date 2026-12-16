module
public import P.AbcPolynomialMethod.WeightedBinaryForms.PrimeCoprimeCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

private theorem isWeightedHomogeneous_9 {w : Fin 2 → ℕ} {δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous w Φ δ) : IsWeightedHomogeneous w (castRingHomInProof p Φ) δ := by
  intro n hn
  apply hΦ
  intro h0
  apply hn
  simp [castRingHomInProof, coeff_map, h0]

private theorem pderivIsWeightedHomogeneous {w : Fin 2 → ℕ} {φ : intermediateFieldFrame p} {δ : ℕ}
    (h : φ.IsWeightedHomogeneous w δ) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (δ - w i) := by
  intro n hn
  rw [coeff_pderiv] at hn
  have h2 := h (left_ne_zero_of_mul hn)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

private theorem isWeightedHomogeneous_20 {w : Fin 2 → ℕ} {φ : intermediateFieldFrame p} {δ : ℕ} (c : intermediateFieldAlgebraicClosure p)
    (h : φ.IsWeightedHomogeneous w δ) : (C c * φ).IsWeightedHomogeneous w δ := by
  intro n hn
  rw [coeff_C_mul] at hn
  exact h (right_ne_zero_of_mul hn)

private theorem existsIsWeightedHomogeneous {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {l m : ZMod p}
    (hΦ : IsWeightedHomogeneous (Arithmetic.Roth.wt a b) Φ δ) (hab : a = b ∨ l * m = 0) :
    ∃ w : ℕ, (ContainsSpecialLinearCardCondition_3 p l m Φ).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) w := by
  have h0 := pderivIsWeightedHomogeneous (isWeightedHomogeneous_9 (p := p) hΦ) 0
  have h1 := pderivIsWeightedHomogeneous (isWeightedHomogeneous_9 (p := p) hΦ) 1
  have e0 : Arithmetic.Roth.wt a b 0 = a := rfl
  have e1 : Arithmetic.Roth.wt a b 1 = b := rfl
  rw [e0] at h0
  rw [e1] at h1
  rcases hab with rfl | hlm
  · exact ⟨_, (isWeightedHomogeneous_20 _ h0).add (isWeightedHomogeneous_20 _ h1)⟩
  · rcases mul_eq_zero.1 hlm with rfl | rfl
    · refine ⟨δ - b, ?_⟩
      have : ContainsSpecialLinearCardCondition_3 p 0 m Φ = C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) m) * pderiv 1 (castRingHomInProof p Φ) := by simp [ContainsSpecialLinearCardCondition_3]
      rw [this]
      exact isWeightedHomogeneous_20 _ h1
    · refine ⟨δ - a, ?_⟩
      have : ContainsSpecialLinearCardCondition_3 p l 0 Φ = C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) l) * pderiv 0 (castRingHomInProof p Φ) := by simp [ContainsSpecialLinearCardCondition_3]
      rw [this]
      exact isWeightedHomogeneous_20 _ h0

private theorem powEqAlgebraMap (l m : ZMod p) (Φ : MvPolynomial (Fin 2) ℤ) :
    ContainsSpecialLinearCardCondition_3 p l m Φ ^ p = C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) l) * pderiv 0 (castRingHomInProof p Φ) ^ p +
      C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) m) * pderiv 1 (castRingHomInProof p Φ) ^ p := by
  haveI : CharP (intermediateFieldAlgebraicClosure p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p)).injective p
  haveI : CharP (intermediateFieldFrame p) p := charP_of_injective_algebraMap (algebraMap (intermediateFieldAlgebraicClosure p) (intermediateFieldFrame p)).injective p
  rw [ContainsSpecialLinearCardCondition_3, add_pow_char, mul_pow, mul_pow, ← C_pow, ← C_pow, ← map_pow (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p)),
    ← map_pow (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p)), ZMod.pow_card, ZMod.pow_card]

theorem haveIDecompositionMonoid_5 (isWeightedHomogeneous_40 : PrimeMvPolynomialCondition_22) : PrimeMvPolynomialCondition_37 := by
  intro p _ a b δ Φ l m hΦ hrel hab
  haveI : DecompositionMonoid (intermediateFieldFrame p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (intermediateFieldFrame p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (intermediateFieldFrame p); exact inferInstance)
  obtain ⟨w, hw⟩ := existsIsWeightedHomogeneous (p := p) hΦ hab
  obtain ⟨g, hg⟩ := (isWeightedHomogeneous_40 p a b δ Φ).2 hΦ l m
  refine ⟨ContainsSpecialLinearCardCondition_3 p l m Φ ^ p,
    C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) l) * (C (b : intermediateFieldAlgebraicClosure p) * X 1 ^ p * castRingHomMvPolynomial p Φ) -
      C (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p) m) * (C (a : intermediateFieldAlgebraicClosure p) * X 0 ^ p * castRingHomMvPolynomial p Φ), g, p • w, ?_, hw.pow p,
    hrel.pow_left, hg⟩
  rw [powEqAlgebraMap, polynomialAlgebraMap, polynomialPderiv, polynomialPderiv_2]
  simp only [map_add, map_mul, map_sub, map_neg, map_pow]
  ring

end Arithmetic.Roth.WittDerivationOperator
