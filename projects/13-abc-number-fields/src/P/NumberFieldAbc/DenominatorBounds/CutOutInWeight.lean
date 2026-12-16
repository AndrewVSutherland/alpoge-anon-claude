import P.NumberFieldAbc.DenominatorBounds.NumberFieldQuotOfSizeCondition

section

noncomputable section
namespace Arithmetic.V.EffectiveForm.PrimeCharPCondition
open AbcStatement NumberField MvPolynomial Module

def CutOutInWeightImpl : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [CharZero F]
    [Algebra R F]
  (T : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) (μ : MvPolynomial T R), AevalPderivCondition T ρ x →
  map (algebraMap R F) μ ≠ 0 → aeval (fun t : T => x t) μ = 0 → ∃ (ℓ : List T) (j : T), ℓ.length ≤
      μ.totalDegree ∧
    AevalPderivCondition (T.erase j) (Function.update ρ j
        (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) μ))) x

end Arithmetic.V.EffectiveForm.PrimeCharPCondition
