module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisReductionEstimates.RationalPointHeights.ValuationSubringDistCondition
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ResToFinsetConsTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L) (p : valuationSubringInProof L)

theorem resEqMatrix {u u' y : h.W.M.F} (hu : QuantitativeCondition h u) (hu' : QuantitativeCondition h u')
    (ihInProof_2 : L2Filtration.IsOpposite u u') (h0 : u ⊞₂ u' = 0) (hk : L2Filtration.PairingsCancelOnSteps u u' y)
    (hr : L2Filtration.IsOpposite (h.resInProof p u) (h.resInProof p u')) :
    L2Filtration.PairingsCancelOnSteps (h.resInProof p u) (h.resInProof p u') (h.resInProof p y) ∧ conePairing (h.resInProof p y) (h.resInProof p u) = conePairing y u ∧
      h.resInProof p (y ⊞₂ u) = h.resInProof p y ⊞₂ h.resInProof p u := by
  have key : ∀ a b : h.W.M.F, conePairing a b ≤ conePairing (h.resInProof p a) (h.resInProof p b) :=
    fun a b => (L2Filtration.matrixIdentity_18 _ (fun S => (h.res p).finrankBoundPolynomialIdentity S) (h.res p).redEqTop a b).1
  have hk0Impl := (ihInProof_2.sEqStep y).1 hk
  have hle := hr.matrixNonpos (h.resInProof p y)
  have h1 := key y u
  have h2 := key y u'
  have hip : conePairing (h.resInProof p y) (h.resInProof p u) = conePairing y u := by linarith
  refine ⟨(hr.sEqStep _).2 (by linarith), hip, ?_⟩
  exact L2Filtration.distIdentityEq _ (fun S => (h.res p).finrankBoundPolynomialIdentity S) (h.res p).redEqTop y u hip

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ResToFinsetConsTheory
