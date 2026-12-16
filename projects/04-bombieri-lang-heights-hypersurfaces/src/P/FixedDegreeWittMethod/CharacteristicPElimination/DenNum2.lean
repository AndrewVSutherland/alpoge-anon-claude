module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.ArithmeticSubmoduleMatrixCondition

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.CharPElimination
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.WittVectorMethod.Core

theorem denNum_5 : ArithmeticSubmoduleMatrixCondition_20 := by
  intro hInv arithmeticAllDegreesForm hIso p _ K _ _ n α β den num c hden hnum l j hj
  have hD : ∀ j < n, (wittVector_30 p K n (β := β) den).coeff j ∈
      submoduleDep p _ K (1 : α ⊕ β → ℝ) ((c : ℝ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
    intro j hj
    have h := (arithmeticAllDegreesForm p K n α β den num c 1 1 hden hnum zero_le_one
      (fun _ => ⟨zero_le_one, le_rfl⟩) j hj).1
    rwa [one_mul] at h
  have hZImpl := fun j hj => (hInv p K n (α ⊕ β) 1 c (wittVector_30 p K n (β := β) den) hD j hj).2
  exact hIso p K n (α ⊕ β) β (rel p K n den num) l (-wittVector_15 n (wittVector_30 p K n (β := β) den)) 1
    (((n : ℝ) - 1) * c) hZImpl j hj

end Arithmetic.WittVectorMethod.CharPElimination
