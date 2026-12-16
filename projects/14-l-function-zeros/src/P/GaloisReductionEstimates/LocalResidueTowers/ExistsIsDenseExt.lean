module

public import P.GaloisReductionEstimates.LocalResidueTowers.ToNNReal
public import P.GaloisReductionEstimates.LocalResidueTowers.ToNNRealSumIcoSuccTop
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData
public import P.GaloisReductionEstimates.LiftingModels.Height

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisBigOperatorsTheory_2.NatCastEqNatCastIffHITheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : LocalResolutionData L}

theorem finrankBoundIff_10 (F : E.LocalLogConditionRLeTopLeData) (k : ℕ) (ω ω' : MixedSampleSpace) :
    E.finrankBound k F.X.submoduleExpIdentity_2 ω = E.finrankBound k F.X.submoduleExpIdentity_2 ω' ↔ F.X.finrankBound k ω = F.X.finrankBound k ω' := by
  have hP : F.S.P = E.P := F.intermediateFieldIdentity_5
  simp only [LocalResolutionData.finrankBound, LocalImpl.ZeroEmodSubEmodTheory.RedData.finrankBound, LocalImpl.ZeroEmodSubEmodTheory.expIdentity_12, funext_iff, expIdentity_2,
    QuantitativeImpl.PairMemDomUpperData.submoduleInProof_5, reprIdentity, Int.cast_natCast]
  refine forall_congr' fun c => ?_
  rw [ZMod.natCast_eq_natCast_iff', ZMod.natCast_eq_natCast_iff', hP]

theorem finrankBoundIdentity_24 (F : E.LocalLogConditionRLeTopLeData) (k : ℕ) : entropyFiltration E.w.W (E.finrankBound k F.X.submoduleExpIdentity_2) = entropyFiltration E.w.W (F.X.finrankBound k) :=
  leAntisymmSetoidBoundEq (fun ω ω' h => (finrankBoundIff_10 F k ω ω').2 h) (fun ω ω' h => (finrankBoundIff_10 F k ω ω').1 h)

theorem finrankBoundIdentity_22 (F : E.LocalLogConditionRLeTopLeData) (j : ℕ) :
    entropyFiltration E.w.W (fun ω => (F.X.finrankBound (j + 1) ω, F.X.V ω, F.X.A ω)) =
      entropyFiltration E.w.W (E.finrankBound (j + 1) F.X.submoduleExpIdentity_2) ⊞₂ (entropyFiltration E.w.W F.X.V ⊞₂ entropyFiltration E.w.W F.X.A) := by
  have hu := F.X.valuationIdentity_2
  obtain ⟨-, hIndepIff_9, hI⟩ := (indepIff (E := F.X.submoduleExpIdentity_2) (E' := fun ω => (F.X.V ω, F.X.A ω, F.X.U ω))).1 hu
  obtain ⟨-, -, hI'⟩ := (indepIff (E := F.X.V) (E' := fun ω => (F.X.A ω, F.X.U ω))).1 hIndepIff_9
  have h1 : ArithmeticProofFramework.ResidueGeometry.Indep (F.X.finrankBound (j + 1)) (fun ω => (F.X.V ω, F.X.A ω)) := by
    refine hI.mono (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [LocalImpl.ZeroEmodSubEmodTheory.RedData.finrankBound, h]
    · simp only [Prod.mk.injEq] at h
      simp only [h.1, h.2.1]
  have h2 : ArithmeticProofFramework.ResidueGeometry.Indep F.X.V F.X.A := hI'.mono (fun ω ω' h => h) (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact h.1)
  rw [finrankBoundIdentity_24 F (j + 1), ← (entropyFiltration_pair_and_orthogonal_of_indep h2).1, ← (entropyFiltration_pair_and_orthogonal_of_indep h1).1]

theorem existsIsDenseExt {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, MixedSampleSpace → Γ i} (hX : IsUniformLocal (fun o i => X i o)) :
    ∃ 𝒦 : Set E.w.W.M.F, SmulBoxMatrixInfixlData 𝒦 ∧ ∀ i, entropyFiltration E.w.W (X i) ∈ 𝒦 := by
  have : E.w.W.IsDense := Ext.isDense _
  obtain ⟨hU, hI⟩ := iffCardSubmoduleIndep.1 hX
  obtain ⟨𝒦, h, hx, -⟩ := matrixConditionMembership (W := E.w.W) hI (x := fun i => entropyFiltration E.w.W (X i))
    fun i => ⟨matrixCondition (hU i).1, submoduleMatrix_3 (hU i).1⟩
  exact ⟨𝒦, h, hx⟩

end ArtinLSeries.LocalResolutionData.IsGaloisBigOperatorsTheory_2.NatCastEqNatCastIffHITheory

end
