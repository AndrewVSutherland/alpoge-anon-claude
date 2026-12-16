module
public import P.NumberFieldHouses.CandidateOrderBounds.MaxCandidateOrder

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.BinaryForms
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField

private theorem coeffIdentity_8 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : Pt p ι K) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (grpOver p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (aevalIdentity p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [aevalIdentity, WittVector.coeff_mk]
  rw [grpOver, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (depEqCoeff (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

private theorem aevalNeZero_5 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {d : ℕ}
    {a : Fin d → WittVector p K} {N : ℤ} (h : ∏ i, a i = (N : WittVector p K)) (hN : ¬ (p : ℤ) ∣ N)
    (i : Fin d) : (a i).coeff 0 ≠ 0 := by
  have h1 := congrArg (WittVector.constantCoeff (p := p) (R := K)) h
  rw [map_prod, map_intCast] at h1
  have h2 : (N : K) ≠ 0 := mt (CharP.intCast_eq_zero_iff K p _).1 hN
  rw [← h1] at h2
  exact Finset.prod_ne_zero_iff.1 h2 i (Finset.mem_univ i)

theorem mapProdMapPow : NumberFieldPrimeCondition_32 := by
  intro F _ _ p _ d r m σ z e hσ hp
  have hc := aevalNeZero_5 (hσ (z IhCases.polynomialMvPolynomial_4)) hp
  simp only [map_prod, map_pow, coeffIdentity_8]
  exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (pow_ne_zero _ (hc i))

end Arithmetic.BinaryForms
