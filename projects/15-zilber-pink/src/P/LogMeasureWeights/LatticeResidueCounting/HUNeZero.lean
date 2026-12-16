module
public import P.LogMeasureWeights.LatticeResidueCounting.AbsNormEqHP
import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
import P.Framework.PrimePowerFiltrations.EquivariantRules.EquivPermSubtype
import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ZeroFreeHalfPlane.Field

namespace HUMulDivCancelLeftTheory

theorem arithmeticNe {a b l l' : ℕ} (h : l ≠ l') : coordIndex a l ≠ coordIndex b l' := by
  intro e
  have := congrArg Prod.snd e
  simp [coordIndex] at this
  exact h this

def triImpl (Y M : ℕ) : MixedSampleSpace → ZMod Y × ZMod M × ZMod M := pairVariables (coordVar Y 0) (pairVariables (coordVar M 1) (coordVar M 2))

theorem locTri (Y M : ℕ) : Loc (triImpl Y M) :=
  Loc.evalEqZero ⟨_, AbsSubLeExpectEqSumDivCardTheory.dependsOnCoord Y 0⟩ (Loc.evalEqZero ⟨_, AbsSubLeExpectEqSumDivCardTheory.dependsOnCoord M 1⟩ ⟨_, AbsSubLeExpectEqSumDivCardTheory.dependsOnCoord M 2⟩)

theorem cardBound_47 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L) {Y N' : ℕ}
    (hY : 2 ≤ Y) (hN : 2 ≤ N') : 2 ≤ w.cardInProof_5 Y N' := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card w.D = k + 1 := ⟨Fintype.card w.D - 1, by have := w.cardPos; omega⟩
  unfold PairMemDomUpperData.cardInProof_5
  rw [hk, pow_succ, mul_comm ((Y * N') ^ k) (Y * N'), mul_assoc, Nat.mul_div_cancel_left _ (by omega : 0 < Y)]
  have : 1 ≤ (Y * N') ^ k := Nat.one_le_pow _ _ (by positivity)
  nlinarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {Y : ℕ} {ζ : ℝ}

theorem triCard (T : w.IdealPrimesAlgebraMapAbsNormEqData ω Y ζ) (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] :
    IsDeterminedBy (T.U β N') (triImpl Y (w.cardInProof_5 Y N')) := by
  intro o o' h
  have h0 : coordVar Y 0 o = coordVar Y 0 o' := congrArg Prod.fst h
  have h1 : coordVar (w.cardInProof_5 Y N') 1 o = coordVar (w.cardInProof_5 Y N') 1 o' := congrArg (fun x => x.2.1) h
  simp only [PairMemDomUpperData.IdealPrimesAlgebraMapAbsNormEqData.U, PairMemDomUpperData.IdealPrimesAlgebraMapAbsNormEqData.submoduleExpIdentity_9, PairMemDomUpperData.submoduleInProof_5, h0, h1]

theorem triCard_2 (T : w.IdealPrimesAlgebraMapAbsNormEqData ω Y ζ) (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] :
    IsDeterminedBy (T.U' β N') (triImpl Y (w.cardInProof_5 Y N')) := by
  intro o o' h
  have h0 : coordVar Y 0 o = coordVar Y 0 o' := congrArg Prod.fst h
  have h2 : coordVar (w.cardInProof_5 Y N') 2 o = coordVar (w.cardInProof_5 Y N') 2 o' := congrArg (fun x => x.2.2) h
  simp only [PairMemDomUpperData.IdealPrimesAlgebraMapAbsNormEqData.U', PairMemDomUpperData.IdealPrimesAlgebraMapAbsNormEqData.submoduleExpIdentity_8, PairMemDomUpperData.submoduleInProof_5, h0, h2]

theorem subringTri (T : w.IdealPrimesAlgebraMapAbsNormEqData ω Y ζ) (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) :
    IsDeterminedBy (T.subringInProof β N' l) (triImpl Y (w.cardInProof_5 Y N')) := by
  intro o o' h
  have hU := triCard T β N' o o' h
  have hU' := triCard_2 T β N' o o' h
  have topInProof_64 : T.Yv β N' o = T.Yv β N' o' := by
    unfold PairMemDomUpperData.IdealPrimesAlgebraMapAbsNormEqData.Yv
    rw [hU, hU']
  simp only [PairMemDomUpperData.IdealPrimesAlgebraMapAbsNormEqData.subringInProof, PairMemDomUpperData.IdealPrimesAlgebraMapAbsNormEqData.IntermediateFieldFiniteDimensional_2, hU, hU', topInProof_64]

end HUMulDivCancelLeftTheory

end ZeroFreeHalfPlane.Field.QuantitativeImpl
