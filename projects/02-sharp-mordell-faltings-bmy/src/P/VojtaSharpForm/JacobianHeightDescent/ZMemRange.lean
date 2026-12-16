module
public import P.VojtaSharpForm.JacobianHeightDescent.System

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm.TopologicalSpaceENNRealCondition
open MvPolynomial
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)

namespace MvPolynomialTotalDegreeCondition_39

variable {σ υ : Type}

theorem injectiveGtSumElim (β : υ →₀ ℕ) : Function.Injective fun a : σ →₀ ℕ => a.sumElim β := by
  intro a a' h
  have := congrArg (fun s => (Finsupp.sumFinsuppEquivProdFinsupp s).1) h
  simpa [← Finsupp.sumFinsuppEquivProdFinsupp_symm_apply] using this

theorem sumElimIff (a a' : σ →₀ ℕ) (b b' : υ →₀ ℕ) : a.sumElim b = a'.sumElim b' ↔ a = a' ∧ b = b' := by
  rw [← Finsupp.sumFinsuppEquivProdFinsupp_symm_apply (a, b), ← Finsupp.sumFinsuppEquivProdFinsupp_symm_apply (a', b'),
    Finsupp.sumFinsuppEquivProdFinsupp.symm.injective.eq_iff, Prod.mk.injEq]

def zMemRange (β : υ →₀ ℕ) (H : MvPolynomial (σ ⊕ υ) ℤ) : MvPolynomial σ ℤ :=
  AddMonoidAlgebra.ofCoeff (Finsupp.comapDomain (fun a : σ →₀ ℕ => a.sumElim β) H.coeff
    (injectiveGtSumElim β).injOn)

theorem coeffIdentity_314 (β : υ →₀ ℕ) (H : MvPolynomial (σ ⊕ υ) ℤ) (a : σ →₀ ℕ) :
    (zMemRange β H).coeff a = H.coeff (a.sumElim β) := by
  rfl

theorem addBound_163 (β : υ →₀ ℕ) (H₁ H₂ : MvPolynomial (σ ⊕ υ) ℤ) : zMemRange β (H₁ + H₂) = zMemRange β H₁ + zMemRange β H₂ := by
  ext a
  simp [coeffIdentity_314]

theorem monomialIdentity_48 [DecidableEq σ] [DecidableEq υ] (β b : υ →₀ ℕ) (a : σ →₀ ℕ) (c : ℤ) :
    zMemRange β (monomial (a.sumElim b) c) = if b = β then monomial a c else 0 := by
  ext x
  rw [coeffIdentity_314, coeff_monomial]
  by_cases hb : b = β <;> by_cases ha : a = x <;> simp [hb, ha, coeff_monomial, sumElimIff]

theorem coeffEqAeval_2 (p : σ → ℚ) (β : υ →₀ ℕ) (H : MvPolynomial (σ ⊕ υ) ℤ) :
    (subst p H).coeff β = aeval p (zMemRange β H) := by
  classical
  induction H using MvPolynomial.induction_on' with
  | monomial s c =>
    obtain ⟨⟨a, b⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective s
    rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, monomialIdentity_48]
    have hX : (b.prod fun i k => (X i : MvPolynomial υ ℚ) ^ k) = monomial b 1 := by
      rw [monomial_eq, C_1, one_mul]
    have hC : (a.prod fun i k => (C (p i) : MvPolynomial υ ℚ) ^ k) = C (a.prod fun i k => p i ^ k) := by
      simp [map_finsuppProd]
    simp only [subst, aeval_monomial, Finsupp.prod_sumElim, Function.comp_def, Sum.elim_inl, Sum.elim_inr, hX, hC,
      C_mul_monomial, mul_one]
    rw [eq_intCast, ← map_intCast (C : ℚ →+* MvPolynomial υ ℚ), C_mul_monomial, coeff_monomial]
    by_cases hb : b = β <;> simp [hb, aeval_monomial]
  | add H₁ H₂ h₁ h₂ =>
    rw [subst, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ← subst, ← subst, h₁, h₂, addBound_163, map_add]

theorem totalDegreeBound_44 (β : υ →₀ ℕ) (H : MvPolynomial (σ ⊕ υ) ℤ) :
    (zMemRange β H).totalDegree ≤ H.totalDegree := by
  refine Finset.sup_le fun a ha => ?_
  have hs : a.sumElim β ∈ H.support := by
    rw [mem_support_iff, ← coeffIdentity_314]; exact mem_support_iff.mp ha
  refine le_trans ?_ (le_totalDegree hs)
  rw [Finsupp.sum_sumElim]
  exact Nat.le_add_right _ _

end MvPolynomialTotalDegreeCondition_39

open MvPolynomialTotalDegreeCondition_39 in
theorem mvPolynomialNeZeroIff : MvPolynomialTotalDegreeCondition_39 := by
  intro σ υ p H hH hsub
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.mp hH
  obtain ⟨⟨a, β⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective s
  rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_apply] at hs
  refine ⟨zMemRange β H, ?_, totalDegreeBound_44 β H, fun b => ⟨b.sumElim β, coeffIdentity_314 β H b⟩, ?_⟩
  · exact MvPolynomial.ne_zero_iff.mpr ⟨a, by rwa [coeffIdentity_314]⟩
  · rw [← coeffEqAeval_2, hsub]
    rfl

end Arithmetic.V.SharpForm.TopologicalSpaceENNRealCondition
