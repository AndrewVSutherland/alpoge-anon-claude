import P.SmallPlaneModels.PlaneModelReduction.NatDegreeEqPolynomial

section

noncomputable section

open AlgebraicFunctionFields.V IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin Pointwise
open scoped WithZero

namespace ExplicitBounds.FunctionFieldDifferentials

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

variable {x : F} (hx : CoeffSubfieldCondition k x)
include hx

theorem polynomialMemAdjoin {y : F} (hy : ∀ P : valuationSubringInProof k F, 0 ≤ P.valuationIdentity x → 0 ≤ P.valuationIdentity y)
    (hgen : IntermediateField.adjoin k {x, y} = ⊤) (f : F)
    (hf : ∀ P : valuationSubringInProof k F, 0 ≤ P.valuationIdentity x → 0 ≤ P.valuationIdentity f) :
    Polynomial.aeval y (Polynomial.derivative (minpoly k⟮x⟯ y)) * f ∈ Algebra.adjoin k {x, y} := by
  classical
  have : FiniteDimensional k⟮x⟯ F := finiteDimensionalInProof hx.1
  have : Algebra.IsSeparable k⟮x⟯ F := hx.2
  have : UniqueFactorizationMonoid (Algebra.adjoin k {x}) :=
    Transcendental.uniqueFactorizationMonoid_adjoin (h := hx.1)
  have hAy : IsIntegral (Algebra.adjoin k {x}) y := (isIntegralIffAddSubgroup hx y).mpr hy
  have argInProof_12 : IsIntegral (Algebra.adjoin k {x}) f := (isIntegralIffAddSubgroup hx f).mpr hf
  have hIsIntegralIdentity_5 : IsIntegral k⟮x⟯ y := Algebra.IsIntegral.isIntegral y
  have hfieldImpl : k⟮x⟯⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective k
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top,
      Set.singleton_union]
    exact hgen
  have htop : Algebra.adjoin k⟮x⟯ {y} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hIsIntegralIdentity_5.isAlgebraic, hfieldImpl]
    rfl
  have key := traceForm_dualSubmodule_adjoin (Algebra.adjoin k {x}) k⟮x⟯ htop hAy
  have hmem : f ∈ (Algebra.traceForm k⟮x⟯ F).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin (Algebra.adjoin k {x}) {y})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro a ha
    have ha' : IsIntegral (Algebra.adjoin k {x}) a :=
      adjoin_le_integralClosure hAy ha
    have ht := Algebra.isIntegral_trace (L := k⟮x⟯) (argInProof_12.mul ha')
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ht
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    exact ⟨r, hr⟩
  rw [key, Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨s, hs, rfl⟩ := hmem
  have hNeInProof : Polynomial.aeval y (Polynomial.derivative (minpoly k⟮x⟯ y)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable k⟮x⟯ y).aeval_derivative_ne_zero (minpoly.aeval _ _)
  rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hNeInProof, one_mul, Set.insert_eq,
    Algebra.adjoin_union_eq_adjoin_adjoin]
  exact hs

end ExplicitBounds.FunctionFieldDifferentials
