module
public import P.DiophantineApplications.AbcStatementSettings.ArithmeticCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.SuperellipticCurves

open NumberField IsDedekindDomain Real Module

theorem gcdInl : ArithmeticCondition_412 := by
  intro iSupConstZero_2 hclosedInProof L _ _ N k ρ x x₀ z hρ hx hx₀ hz
  have h := hclosedInProof L k ρ x (heightOneSpectrum_9 ρ x \ (heightOneSpectrum_7 ρ ∪ heightOneSpectrum_9 ρ x₀))
    (fun _ => N / Nat.gcd N (k + 2) * (k + 2).choose 2) hρ hx
    (fun v hvImpl m hm => iSupConstZero_2 L N k ρ x x₀ z v hρ hx hx₀ hz
      (fun hb => hvImpl.2 (Or.inl hb)) (fun hm₀ => hvImpl.2 (Or.inr hm₀)) hvImpl.1 m hm)
  rw [normFinrank_2, mul_comm, finsum_mem_mul]
  simpa only [mul_comm] using h

end Arithmetic.SuperellipticCurves
