module
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.SubmoduleExpIdentity
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.IdealIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.SubLeftApplyOfSurjectiveTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem indepGtSub (w : PairMemDomUpperData L) (p : valuationSubringInProof L) {q q' : ℕ} [NeZero q] [NeZero q'] {X : MixedSampleSpace → expIdentity w.D q}
    {Y : MixedSampleSpace → expIdentity w.D q'} (hXY : IsUniformLocal (pairVariables X Y)) (hP : quantitativeInProof p ∣ q') :
    Indep (fun o => submoduleInProof_48 p X o - submoduleInProof_48 p Y o) X := by
  obtain ⟨R, _, e, he⟩ := ZeroFreeHalfPlane.Field.SurjInvEqSurjInvTheory.idealIdentity_9 (w.linearIndependentMemSubmodule 1) p.1.ι hP
  obtain ⟨_, hY, overIndep_2⟩ := indepIff.1 hXY
  classical
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofSurjective (fun x => (e x).1) fun c => by
    obtain ⟨x, hx⟩ := e.surjective (c, (e 0).2)
    exact ⟨x, by simp only [hx]⟩
  have hSubmoduleDistinct : IsUniformLocal fun o => e (Y o) := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hY e
  obtain ⟨hC, -, -⟩ := indepIff.1 (show IsUniformLocal (pairVariables (fun o => (e (Y o)).1) fun o => (e (Y o)).2) from hSubmoduleDistinct)
  have hCX : Indep (fun o => (e (Y o)).1) X :=
    overIndep_2.symm.mono (fun ω ω' h => by simp only [h]) (ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleInjectiveSubmodule X)
  have hS := (Indep.mvPolynomialDvdAeval hC hCX fun x =>
    Equiv.subLeft (Ideal.Quotient.mk (RingHom.ker p.1.ι) (lieLeNorm (w.linearIndependentMemSubmodule 1) x))).2
  refine hS.mono (fun ω ω' h => ?_) (ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleInjectiveSubmodule X)
  simp only [Equiv.subLeft_apply, he] at h
  have key : ∀ o, submoduleInProof_48 p X o - submoduleInProof_48 p Y o = RingHom.kerLift p.1.ι
      (Ideal.Quotient.mk (RingHom.ker p.1.ι) (lieLeNorm (w.linearIndependentMemSubmodule 1) (X o)) -
        Ideal.Quotient.mk (RingHom.ker p.1.ι) (lieLeNorm (w.linearIndependentMemSubmodule 1) (Y o))) := by
    intro o
    simp only [map_sub, RingHom.kerLift_mk, submoduleInProof_48, PairMemDomUpperData.submoduleInProof_5]
  rw [key ω, key ω', h]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.SubLeftApplyOfSurjectiveTheory
