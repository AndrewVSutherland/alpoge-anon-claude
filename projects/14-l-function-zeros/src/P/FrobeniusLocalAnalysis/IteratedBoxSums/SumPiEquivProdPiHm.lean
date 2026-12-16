module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.NumberFieldIsGalois
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.SomeAndTrue
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.LogPos
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.ToExtBigOperatorsTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : LocalResolutionData L}

abbrev elimExpIdentity (F : E.LocalLogConditionRLeTopLeData) : Fin F.S.r ⊕ Fin F.S.r → Type :=
  Sum.elim (fun j => expIdentity E.w.D (F.S.N j)) (fun _ => expIdentity E.w.D F.S.ForAllDataFrameCondition)

instance instFintypeInProof_5 (F : E.LocalLogConditionRLeTopLeData) (α : Fin F.S.r ⊕ Fin F.S.r) : Fintype (elimExpIdentity F α) :=
  match α with
  | .inl j => inferInstanceAs (Fintype (expIdentity E.w.D (F.S.N j)))
  | .inr _ => inferInstanceAs (Fintype (expIdentity E.w.D F.S.ForAllDataFrameCondition))

def submoduleInProof_665 (F : E.LocalLogConditionRLeTopLeData) : ∀ α, MixedSampleSpace → elimExpIdentity F α
  | .inl j => F.X.X' j
  | .inr i => fun ω => F.X.U ω i

theorem submoduleGt_111 (F : E.LocalLogConditionRLeTopLeData) : IsUniformLocal fun ω α => submoduleInProof_665 F α ω := by
  have h3 := F.X.matrixZModZModGt F.S.r le_rfl
  obtain ⟨hA, evalInProof_31, overIndep_2⟩ := indepIff.1 h3
  obtain ⟨_, hU, _⟩ := indepIff.1 evalInProof_31
  have hIndepEqHNN : ArithmeticProofFramework.ResidueGeometry.Indep (fun ω (i : Fin F.S.r) => F.X.X' i ω) F.X.U :=
    ArithmeticProofFramework.ResidueGeometry.Indep.mono overIndep_2 (fun _ _ h => h) (fun _ _ h => congrArg Prod.snd h)
  have h2 : IsUniformLocal (pairVariables (fun ω (i : Fin F.S.r) => F.X.X' i ω) F.X.U) := indepIff.2 ⟨hA, hU, hIndepEqHNN⟩
  have h := ExportDependsOnTheory.submoduleIndep h2 (Equiv.sumPiEquivProdPi (elimExpIdentity F)).symm
  convert h using 1
  funext ω α
  cases α <;> rfl

theorem flat (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.LocalLogConditionRLeTopLeData,
    ∃ 𝒦 : Set E.w.W.M.F, SmulBoxMatrixInfixlData 𝒦 ∧ (∀ i < F.S.r, artinLSeriesLocalResolutionData_7 F i ∈ 𝒦) ∧ F.spanUniv_14 ∈ 𝒦 := by
  refine ⟨0, fun E _ F => ?_⟩
  have hU := submoduleGt_111 F
  obtain ⟨hXIdentity_5, overIndep_2⟩ := iffCardSubmoduleIndep.1 hU
  have hL := overIndep_2.1
  have hm' : 1 ≤ F.m' := F.hOneLeM.trans F.natAbsLeSubgroup
  have hT : ∀ i : ℕ, lamInProof E.w E.sc E.matrixInProof_11 E.B F.m' (F.e i) := fun i =>
    AndTruePowDvdPowTheory.lamMatrix E ⟨hm', F.hLe_17, F.realInProof_11, REqIsGaloisTheory.REqIsGaloisTheory_3.subringInProof_47 F i, F.topLe⟩
  let x : Fin F.S.r ⊕ Fin F.S.r → E.w.W.M.F :=
    Sum.elim (fun j => entropyFiltration E.w.W (F.X.X' j)) (fun i => E.ℛ.fractionRingAlgebraMap (F.e i) F.S.ForAllDataFrameCondition (fun ω => F.X.U ω i))
  have hx : ∀ α, IsPolarToInvariants (x α) ∧ IsFixedByStabilizer (submoduleInProof_665 F α) (x α) := by
    rintro (j | i)
    · exact ⟨matrixCondition (hL (Sum.inl j)), submoduleMatrix_3 (hL (Sum.inl j))⟩
    · exact ⟨E.ℛ.topInProof_2 (fun ω => F.X.U ω i) (hT i) F.topLe (hXIdentity_5 (Sum.inr i)),
        E.ℛ.fix (fun ω => F.X.U ω i) (hT i) F.topLe (hXIdentity_5 (Sum.inr i))⟩
  have : E.w.W.IsDense := Ext.isDense E.w.toExt
  obtain ⟨𝒦, spanInProof_19, hmem, -⟩ := matrixConditionMembership (W := E.w.W) overIndep_2 hx
  refine ⟨𝒦, spanInProof_19, fun i hi => ?_, ?_⟩
  · unfold artinLSeriesLocalResolutionData_7
    rw [dif_pos hi]
    exact hmem (Sum.inr ⟨i, hi⟩)
  · unfold LocalResolutionData.LocalLogConditionRLeTopLeData.spanUniv_14
    exact spanInProof_19.spanMembership fun j _ => spanInProof_19.smul _ _ (hmem (Sum.inl j))

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.ToExtBigOperatorsTheory

end
