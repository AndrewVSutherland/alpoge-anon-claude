import P.FunctionFieldValuations.GaussValuationExtensions.ContractDataAtlasLocContractData

noncomputable section
namespace Arithmetic.FunctionFieldValuations.WithZeroIsAlgClosedTheory_3
open AlgebraicFunctionFields.V

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem subIffWithZero {D : Dv k F} {P : valuationSubringInProof k F} {x : F} (hx : x ∈ pImpl D) :
    x ∉ pImpl (D - mvPolynomialEqAeval P) ↔ P.1 x = WithZero.exp (D P) := ⟨withZeroIdentity_2 hx, fNotMemSub⟩

theorem orderEqZero {P : valuationSubringInProof k F} {x : F} {n : ℤ} (h : P.1 x = WithZero.exp n) : P.valuationIdentity x = -n := valuationIdentityIdentity_10 h

theorem xNeZero {P : valuationSubringInProof k F} {x : F} {n : ℤ} (h : P.1 x = WithZero.exp n) : x ≠ 0 := by
  rintro rfl; simp only [map_zero] at h; exact WithZero.exp_ne_zero h.symm

theorem valuationIdentityIdentity_2 {P : valuationSubringInProof k F} {x y : F} (x0 : x ≠ 0) (y0Impl : y ≠ 0) : P.valuationIdentity (y / x) = P.valuationIdentity y - P.valuationIdentity x := by
  rw [div_eq_mul_inv, P.orderIdentity_2 y0Impl (inv_ne_zero x0), show x⁻¹ = x ^ (-1 : ℤ) by simp, P.valuationIdentityIdentity]; ring

variable [IsAlgClosed k] [submoduleInProof_4 k F]

theorem addIdentity_298 {D : Dv k F} {x y : F} (hx : x ∈ pImpl D) (hy : y ∈ pImpl D) (x0 : x ≠ 0) (y0Impl : y ≠ 0)
    (h : ∀ P, P.1 x = WithZero.exp (D P) ∨ P.1 y = WithZero.exp (D P)) :
    (natDegreeBound k (y / x))⁻ = natDegreeBound k x + D := by
  ext P
  have ex := (valuationIdentityIff_3 x0).1 hx P
  have eyImpl := (valuationIdentityIff_3 y0Impl).1 hy P
  have e : P.valuationIdentity (y / x) = P.valuationIdentity y - P.valuationIdentity x := by
    rw [div_eq_mul_inv, P.orderIdentity_2 y0Impl (inv_ne_zero x0), show x⁻¹ = x ^ (-1 : ℤ) by simp, P.valuationIdentityIdentity]; ring
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.add_apply, valuationIdentityIdentity_3, valuationIdentityIdentity_3, e,
    Finsupp.zero_apply]
  rcases h P with h | h
  · rw [orderEqZero h]; omega
  · rw [orderEqZero h]; omega

end Arithmetic.FunctionFieldValuations.WithZeroIsAlgClosedTheory_3
