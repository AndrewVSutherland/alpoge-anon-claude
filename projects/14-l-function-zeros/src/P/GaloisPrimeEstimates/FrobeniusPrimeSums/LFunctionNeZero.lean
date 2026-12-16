module

public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.DifferentiableOnEqPrimes3
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.ValueNeZero
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.HasDerivAtGtPrimes
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.DifferentiableOnEqExp2
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.ExistsDifferentiableOn

@[expose] public section

namespace ZeroFreeHalfPlane.EvalDistinctExpSymCondition

theorem lFunctionNeZero (hB : NumberFieldIsGaloisCondition_14) {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    χ.LFunction s ≠ 0 := by
  obtain ⟨G, differentiableAtInProof_33, hGeq⟩ := differentiableOnEqPrimes_4 hB hχ
  obtain ⟨h, hNatDegreeEqPolynomial, hheqImpl⟩ := differentiableOnEqExp_3 χ
  have hP : ∀ w : ℂ, 1 < w.re →
      HasDerivAt (fun z : ℂ => ∑' p : Nat.Primes, χ (p : ℕ) * (p : ℂ) ^ (-z))
        (-(G w + ((0 : ℕ) : ℂ) / (w - 1))) w := by
    intro w hw
    have hd := hasDerivAtGtPrimes (a := fun n : ℕ => χ n) (C := 1)
      (fun n _ => DirichletCharacter.norm_le_one χ _) hw
    rw [hGeq w hw]
    simpa using hd
  obtain ⟨Z, hZIdentity, hZeq, hZne⟩ := valueNeZero_205 0 hNatDegreeEqPolynomial differentiableAtInProof_33 hP hheqImpl
  have hL : DifferentiableOn ℂ χ.LFunction {w : ℂ | 1 / 2 < w.re} :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
  have hEqImpl := eqOnStrictBound (by norm_num) hZIdentity hL
    (fun w hw => by simpa using hZeq w hw)
  rw [← hEqImpl hs]
  exact hZne s hs

end ZeroFreeHalfPlane.EvalDistinctExpSymCondition
