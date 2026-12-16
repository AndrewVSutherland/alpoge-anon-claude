module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
public import P.GaloisResidueFamilies.DepthFamilyConstruction.SubmoduleGt
public import P.GaloisReductionEstimates.LiftingModels.RangeLeCard
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.MulSemiringActionRightInvTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem addLeCard_13 (w : PairMemDomUpperData L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) (n : ℕ) {q q' : ℕ} [NeZero q]
    [NeZero q'] {κ : Type} [Fintype κ] [DecidableEq κ] (Y : MixedSampleSpace → expIdentity w.D q') (X : κ → MixedSampleSpace → expIdentity w.D q)
    (hU : IsUniformLocal (pairVariables Y fun o k => X k o)) (k : κ) (τ : L ≃ₐ[ℚ] L) :
    eventProbability (fun o => w.fractionRingAlgebraMap P n (τ • w.submoduleInProof_5 1 (X k) o) ≠
      w.fractionRingAlgebraMap P n (τ • lieLeNorm (w.linearIndependentMemSubmodule 1) (w.submoduleSubfieldZMod 1 (X k) (fun o' => -w.submoduleInProof_5 1 Y o') o)) + w.fractionRingAlgebraMap P n (τ • w.submoduleInProof_5 1 Y o)) ≤
      (Fintype.card w.D : ℝ) * q' / q := by
  classical
  set A : MixedSampleSpace → expIdentity w.D q := w.submoduleSubfieldZMod 1 (X k) (fun o' => -w.submoduleInProof_5 1 Y o') with hA
  obtain ⟨hY, argInProof_12, overIndep_2⟩ := ArithmeticProofFramework.ResidueGeometry.indepIff.1 (submoduleGt_31 w Y X hU)
  have hCoefEqSumNonneg : IsUniformLocal A :=
    ((ArithmeticProofFramework.ResidueGeometry.iffCardSubmoduleIndep (E := fun k o => w.submoduleSubfieldZMod 1 (X k) (fun o' => -w.submoduleInProof_5 1 Y o') o)).1 argInProof_12).1 k
  have hIndepIdentity_76 : Indep A Y :=
    (overIndep_2.mono (ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleInjectiveSubmodule Y) (fun o o' h => congrFun h k)).symm
  have hMatrixEqRhs : IsUniformLocal (pairVariables A Y) := ArithmeticProofFramework.ResidueGeometry.indepIff.2 ⟨hCoefEqSumNonneg, hY, hIndepIdentity_76⟩
  have hw := ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.NcardUnivNcardImageLeTheory.addLeCard_4 w hMatrixEqRhs 1
  have hback : w.submoduleSubfieldZMod 1 A (fun o => ((1 : ℤ) : 𝓞 L) * w.submoduleInProof_5 1 Y o) = X k := by
    funext o j
    show (X k o + expIdentity_2 (w.linearIndependentMemSubmodule 1) q (-lieLeNorm (w.linearIndependentMemSubmodule 1) (Y o))) j +
      expIdentity_2 (w.linearIndependentMemSubmodule 1) q (((1 : ℤ) : 𝓞 L) * lieLeNorm (w.linearIndependentMemSubmodule 1) (Y o)) j = X k o j
    simp only [expIdentity_2, Int.cast_one, one_mul, Pi.add_apply, map_neg, Finsupp.coe_neg, Pi.neg_apply,
      Int.cast_neg]
    ring
  calc eventProbability _ ≤ eventProbability (fun o => w.submoduleInProof_5 1 (w.submoduleSubfieldZMod 1 A (fun o => ((1 : ℤ) : 𝓞 L) * w.submoduleInProof_5 1 Y o)) o ≠
        w.submoduleInProof_5 1 A o + ((1 : ℤ) : 𝓞 L) * w.submoduleInProof_5 1 Y o) := by
        refine ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun o hNeInProof heq => hNeInProof ?_
        rw [hback] at heq
        simp only [Int.cast_one, one_mul] at heq
        rw [heq, smul_add, map_add]
    _ ≤ _ := by simpa using hw

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.MulSemiringActionRightInvTheory
