module
public import P.EffectiveVojtaInequality.DegreeOneTransfer.ArithmeticVariantsCondition3

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData
open NumberField

theorem hprodNorm : NumberFieldPrimeCondition_16 := by
  intro F _ _ d p _ σ x hprodImpl hx i
  have hN : ((Algebra.norm ℤ x : ℤ) : ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) ≠ 0 := by
    rwa [Ne, CharP.intCast_eq_zero_iff (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) p]
  have hc : WittVector.constantCoeff (∏ j, σ j x) ≠ 0 := by
    rw [hprodImpl x, map_intCast]
    exact hN
  rw [map_prod, Finset.prod_ne_zero_iff] at hc
  simpa [WittVector.constantCoeff_apply] using hc i (Finset.mem_univ i)

end Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData
