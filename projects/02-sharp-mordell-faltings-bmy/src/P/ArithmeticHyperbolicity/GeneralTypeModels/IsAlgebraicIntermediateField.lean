import P.ArithmeticHyperbolicity.GeneralTypeModels.PrimeSpectrumOneLeMul
import P.ArithmeticHyperbolicity.GeneralTypeModels.BirationalData

noncomputable section

namespace Arithmetic.GeneralTypeModels

open Arithmetic.V.SchemeSetting

theorem isAlgebraicIntermediateField_9 : ModelHasTrdegCondition_2 := by
  intro L K _ _ _ ⟨Y⟩
  have hadj : Algebra.IsAlgebraic (IntermediateField.adjoin L (Set.range Y.x)) K :=
    ⟨fun y => by
      have hy : y ∈ IntermediateField.adjoin L (Set.range Y.x) := by
        rw [Y.adjoin_x]; trivial
      exact isAlgebraic_algebraMap (⟨y, hy⟩ : IntermediateField.adjoin L (Set.range Y.x))⟩
  rw [IntermediateField.isAlgebraic_adjoin_iff_top] at hadj
  obtain ⟨t, htsImpl, ht⟩ := exists_isTranscendenceBasis_subset (R := L) (Set.range Y.x)
  have hfin : t.Finite := (Set.finite_range _).subset htsImpl
  haveI := hfin.fintype
  exact ⟨Fintype.card t, _, (isTranscendenceBasis_equiv (Fintype.equivFin t).symm).mpr ht⟩

end Arithmetic.GeneralTypeModels
