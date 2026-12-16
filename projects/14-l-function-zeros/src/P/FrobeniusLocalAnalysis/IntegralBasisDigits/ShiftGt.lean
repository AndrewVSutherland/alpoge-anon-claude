module

public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.ExpIdentity2
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.ExpBound
public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.Reindex
public import P.GaloisPrimeEstimates.WitnessUpdates.MatrixIdentityPowLeftInjEq
public import P.GaloisPrimeEstimates.WitnessUpdates.SubmoduleBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.IsGaloisNonemptyOfSumNeZeroTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory ArtinLSeries.LocalResolutionData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : LocalResolutionData L)

theorem depthGtSubmodule_2 {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} (a : ν → MeasurableBddAboveCarrier L) (q : ν → ℕ)
    [∀ i, NeZero (q i)] (Y : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (hcard : (Fintype.card ν : ℝ) ≤ E.sc.T)
    (elimSym_2 : ∀ i, E.MatrixPosCardBitsData m (a i) (q i)) (hY : ∀ i, IsUniformLocal (Y i)) :
    E.w.SubmoduleZModCondition (UltrafilterTendstoAtTopRepData.depth E.sc m) (fun p => a p.1 p.2) (fun i => E.w.submoduleInProof_5 1 (Y i)) (E.spanUniv a q Y) := by
  have hT : ∀ i, lamInProof E.w E.sc E.matrixInProof_11 E.B m (a i) := fun i =>
    ⟨(elimSym_2 i).1, (elimSym_2 i).2.1, E.g, E.logBound, E.hMulLeB, (elimSym_2 i).2.2.2.1⟩
  have h := E.ℛ.submoduleZMod_16 m a q Y (fun _ => 1) hcard hT (fun i => (elimSym_2 i).2.2.2.2) hY (fun _ => le_rfl)
  simp only [one_smul] at h
  exact h

theorem depthGtMatrix {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ E.sc.n)
    {x y : ι} (hxy : x ≠ y) (a : ι → MeasurableBddAboveCarrier L) (hdiscInProof_2 : ∀ z, MeasurableBddAboveCarrier.subringInProof_3 E.g m (a z)) {V : ι → MixedSampleSpace → 𝓞 L}
    {z : E.w.W.M.F} (h : E.w.SubmoduleZModCondition (UltrafilterTendstoAtTopRepData.depth E.sc m) (fun p => a p.1 p.2) V z) :
    E.w.SubmoduleZModCondition (UltrafilterTendstoAtTopRepData.depth E.sc m) (fun i => a (matrixInProof_57 x y hxy i.1) i.2)
      (fun β => V (matrixInProof_57 x y hxy β)) z := by
  have hω : E.w.subalgebraInProof (UltrafilterTendstoAtTopRepData.depth E.sc m).ω := E.logBound.2.2.1.subalgebraInProof_10
  have hs : ∀ i : ι × (L ≃ₐ[ℚ] L), MeasurableCondition (UltrafilterTendstoAtTopRepData.depth E.sc m).n (a i.1 i.2) := by
    intro i
    rw [UltrafilterTendstoAtTopRepData.depthEqM hm hmn]
    exact ((hdiscInProof_2 i.1) i.2).1
  have h2 := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.SubmoduleZModCondition.reindexImpl E.w hω (matrixInProof_57 x y hxy).symm hs h
  simpa only [Equiv.symm_symm] using h2

theorem shiftGt {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ} [∀ z, NeZero (q z)]
    {X : ∀ z, MixedSampleSpace → expIdentity E.w.D (q z)} (hX : E.LocalResolutionDataCondition X) {x y : ι} (hxy : x ≠ y) (u : 𝓞 L) :
    ∀ z, IsUniformLocal (Function.update X x (E.w.submoduleSubfieldZMod 1 (X x) fun o => u * E.w.submoduleInProof_5 1 (X y) o) z) := by
  obtain ⟨g, hg1, -⟩ := ValuationSubringAlgebraicNumbersNe_2.PiSplitAtPowLeftInjTheory.locIdentity_8 E.w X hX hxy u
  intro z
  by_cases hz : z = x
  · subst hz
    rw [Function.update_self, ← hg1]
    exact IsUniformLocal.locInProof (ValuationSubringAlgebraicNumbersNe_2.PiSplitAtPowLeftInjTheory.artinLSeriesLocalResolutionData_4 E.w X hX z) g
  · rw [Function.update_of_ne hz]
    exact ValuationSubringAlgebraicNumbersNe_2.PiSplitAtPowLeftInjTheory.artinLSeriesLocalResolutionData_4 E.w X hX z

end ArtinLSeries.IsGaloisNonemptyOfSumNeZeroTheory

end
