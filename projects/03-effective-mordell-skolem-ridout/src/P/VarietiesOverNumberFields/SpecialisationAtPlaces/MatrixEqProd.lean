module
public import P.VarietiesOverNumberFields.PlacesAndVarieties.Dominates

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.LiftCondition_21
open Arithmetic.CompleteVarieties

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

private theorem derivation_sum_apply (c : Fin n → K) (e : Fin n → Derivation ℚ K K) (x : K) :
    (∑ j, c j • e j) x = ∑ j, c j * e j x := by
  change ((∑ j, c j • e j : Derivation ℚ K K) : K →ₗ[ℚ] K) x = _
  rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl

theorem algebraMapIdentity_63 {τ : Fin n → K} {aevalEqPolynomial : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (hderImpl : ∀ a b, aevalEqPolynomial b (τ a) = if a = b then 1 else 0) (D : Derivation ℚ K K) :
    D = ∑ j, D (τ j) • aevalEqPolynomial j := by
  have key : ∀ a, aevalEqPolynomial.repr D a = D (τ a) := by
    intro a
    conv_rhs => rw [← aevalEqPolynomial.sum_repr D]
    rw [derivation_sum_apply]
    simp [hderImpl]
  conv_lhs => rw [← aevalEqPolynomial.sum_repr D]
  simp_rw [key]

theorem matrixIdentity_494 {τ : Fin n → K} {aevalEqPolynomial : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (hderImpl : ∀ a b, aevalEqPolynomial b (τ a) = if a = b then 1 else 0) (d : Fin n → Derivation ℚ K K)
    (u : Fin n → K) :
    arithmeticEqMvPolynomial d u = arithmeticEqMvPolynomial (fun j => aevalEqPolynomial j) u * (Matrix.of fun j l => d l (τ j)).det := by
  unfold arithmeticEqMvPolynomial
  rw [← Matrix.det_mul]
  congr 1
  ext i l
  rw [Matrix.mul_apply, Matrix.of_apply, algebraMapIdentity_63 hderImpl (d l), derivation_sum_apply]
  simp only [Matrix.of_apply, mul_comm]

theorem matrixEqOne_49 {τ : Fin n → K} {aevalEqPolynomial : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (hderImpl : ∀ a b, aevalEqPolynomial b (τ a) = if a = b then 1 else 0) (d : Fin n → Derivation ℚ K K)
    {y : Fin n → K}
    (hd : ∀ i l, d l (y i) = if i = l then 1 else 0) :
    arithmeticEqMvPolynomial (fun j => aevalEqPolynomial j) y * (Matrix.of fun j l => d l (τ j)).det = 1 := by
  rw [← matrixIdentity_494 hderImpl d y]
  unfold arithmeticEqMvPolynomial
  have h1 : (Matrix.of fun i l => d l (y i)) = (1 : Matrix (Fin n) (Fin n) K) := by
    ext i l
    rw [Matrix.of_apply, hd, Matrix.one_apply]
  rw [h1, Matrix.det_one]

theorem matrixEqProd (δ : Fin n → Derivation ℚ K K) (u : Fin n → K) :
    (Matrix.of fun i j => δ j (u i) / u i).det = arithmeticEqMvPolynomial δ u / ∏ i, u i := by
  have h1 : (Matrix.of fun i j => δ j (u i) / u i) =
      Matrix.diagonal (fun i => (u i)⁻¹) * Matrix.of fun i j => δ j (u i) := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.of_apply, Matrix.of_apply, div_eq_inv_mul]
  rw [h1, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_inv_distrib, div_eq_inv_mul]
  rfl

end Arithmetic.CompleteVarieties.LiftCondition_21
