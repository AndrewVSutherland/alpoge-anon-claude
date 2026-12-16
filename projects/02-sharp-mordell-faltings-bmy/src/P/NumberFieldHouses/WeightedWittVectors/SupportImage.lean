import P.NumberFieldHouses.WeightedWittVectors.ExpBoundGtInr
import P.NumberFieldHouses.WeightedWittVectors.SupportNonemptyWeightedHomogeneous

noncomputable section
namespace Arithmetic.Flat.One
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField modularFormCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms
open Arithmetic.BinaryForms.WittVectorWeights (depInProof_2)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

open PrimeSubfieldCondition_9 in
theorem supportImage : PrimeSubfieldCondition_9 := by
  intro p _ r s l m k f P hr hk hP
  have hsum : ∑ N ∈ P.support.image (Finsupp.weight (depInProof_2 p (depInProof 2 (m + 1)))),
      weightedHomogeneousComponent (depInProof_2 p (depInProof 2 (m + 1))) N P = P := by
    conv_rhs => rw [← finsum_weightedHomogeneousComponent (depInProof_2 p (depInProof 2 (m + 1))) P]
    refine (finsum_eq_sum_of_support_subset _ fun N hN => ?_).symm
    by_contra hNS
    exact hN (weightedHomogeneousComponent_eq_zero_of_notMem _ P N hNS)
  rw [← hsum, InfinitePlaceFinitePlaceCondition, map_sum, Finset.mul_sum]
  exact Submodule.sum_mem _ fun N _ => expBoundGtInr hr f hk _ N (WittVectorWeights.supportNonemptyWeightedHomogeneous _ _ _ _ _ _ _ _ _ _ N hP)
    (weightedHomogeneousComponent_isWeightedHomogeneous N P)

end Arithmetic.Flat.One
