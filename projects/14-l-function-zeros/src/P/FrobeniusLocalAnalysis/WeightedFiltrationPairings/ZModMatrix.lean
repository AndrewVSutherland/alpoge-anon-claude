module
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ResidueField
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.BoxTileEstimates.TiledBoxFamilies.SpanIdentity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.OneLeDivIffIsGaloisTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.LocalResolutionData.MLeNIsGaloisTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def powBoundInProof_1897 {M : ℕ} (hAuxBnd powBoundInProof_14 : ℕ) : Option (Fin M) → ℕ
  | none => hAuxBnd
  | some _ => powBoundInProof_14

instance instNeZeroPowBound_2 {M hAuxBnd powBoundInProof_14 : ℕ} [NeZero hAuxBnd] [NeZero powBoundInProof_14] :
    ∀ i : Option (Fin M), NeZero (powBoundInProof_1897 (M := M) hAuxBnd powBoundInProof_14 i)
  | none => ‹_›
  | some _ => ‹_›

def submoduleExpIdentity_29 {D : Type} {M hAuxBnd powBoundInProof_14 : ℕ} (U : MixedSampleSpace → expIdentity D hAuxBnd) (T : Fin M → MixedSampleSpace → expIdentity D powBoundInProof_14) :
    ∀ i : Option (Fin M), MixedSampleSpace → expIdentity D (powBoundInProof_1897 hAuxBnd powBoundInProof_14 i)
  | none => U
  | some k => T k

def zModMatrix_7 (D : Type) (M hAuxBnd powBoundInProof_14 : ℕ) :
    (expIdentity D hAuxBnd × (Fin M → expIdentity D powBoundInProof_14)) ≃ ∀ i : Option (Fin M), expIdentity D (powBoundInProof_1897 hAuxBnd powBoundInProof_14 i) where
  toFun p i := match i with
    | none => p.1
    | some k => p.2 k
  invFun c := (c none, fun k => c (some k))
  left_inv _ := rfl
  right_inv c := by funext i; rcases i with _ | _ <;> rfl

theorem spanEqElim {E : LocalResolutionData L} (F : E.NeZeroSubmoduleExpIdentityMLeNData) {m m' : ℕ} {a b : MeasurableBddAboveCarrier L}
    (ha : E.MatrixPosCardBitsData m a F.q) (hb : E.MatrixPosCardBitsData m' b F.q₁) (X₀ : MixedSampleSpace → expIdentity E.w.D F.q)
    (hValuationIdentity_3 : IsUniformLocal (fun ω => (X₀ ω, fun k => F.elimInProof_4 k ω))) (j : Fin F.M) :
    E.ℛ.fractionRingAlgebraMap a F.q X₀ ⊞₂ boxSum Finset.univ (fun k => E.ℛ.fractionRingAlgebraMap b F.q₁ (F.elimInProof_4 k)) =
      (E.ℛ.fractionRingAlgebraMap a F.q X₀ ⊞₂ E.ℛ.fractionRingAlgebraMap b F.q₁ (F.elimInProof_4 j)) ⊞₂
        boxSum (Finset.univ.erase j) (fun k => E.ℛ.fractionRingAlgebraMap b F.q₁ (F.elimInProof_4 k)) := by
  classical
  haveI := F.hq
  haveI := F.hq₁
  haveI : E.w.W.IsDense := E.w.toSubmoduleMaskElimMaskData.isDense
  let a' : Option (Fin F.M) → MeasurableBddAboveCarrier L := fun i => match i with
    | none => a
    | some _ => b
  let XXImpl : ∀ i, MixedSampleSpace → expIdentity E.w.D (powBoundInProof_1897 F.q F.q₁ i) := submoduleExpIdentity_29 X₀ F.elimInProof_4
  have hJImpl : IsUniformLocal fun ω i => XXImpl i ω := by
    have h' := submoduleIndep hValuationIdentity_3 (zModMatrix_7 E.w.D F.M F.q F.q₁)
    convert h' using 2 with ω
    funext i
    rcases i with _ | _ <;> rfl
  have hX' := iffCardSubmoduleIndep.1 hJImpl
  have hx : ∀ i, IsPolarToInvariants (E.ℛ.fractionRingAlgebraMap (a' i) (powBoundInProof_1897 F.q F.q₁ i) (XXImpl i)) ∧
      IsFixedByStabilizer (XXImpl i) (E.ℛ.fractionRingAlgebraMap (a' i) (powBoundInProof_1897 F.q F.q₁ i) (XXImpl i)) := by
    intro i
    rcases i with _ | k
    · have hT : lamInProof E.w E.sc E.matrixInProof_11 E.B m a := ⟨ha.1, ha.2.1, E.g, E.logBound, E.hMulLeB, ha.2.2.2.1⟩
      exact ⟨E.ℛ.topInProof_2 X₀ hT ha.2.2.2.2 (hX'.1 none), E.ℛ.fix X₀ hT ha.2.2.2.2 (hX'.1 none)⟩
    · have hT : lamInProof E.w E.sc E.matrixInProof_11 E.B m' b := ⟨hb.1, hb.2.1, E.g, E.logBound, E.hMulLeB, hb.2.2.2.1⟩
      exact ⟨E.ℛ.topInProof_2 (F.elimInProof_4 k) hT hb.2.2.2.2 (hX'.1 (some k)),
        E.ℛ.fix (F.elimInProof_4 k) hT hb.2.2.2.2 (hX'.1 (some k))⟩
  obtain ⟨𝒦, spanInProof_19, hmem, -⟩ := matrixConditionMembership hX'.2 hx
  have ha0 : E.ℛ.fractionRingAlgebraMap a F.q X₀ ∈ 𝒦 := hmem none
  have hb0Impl : ∀ k, E.ℛ.fractionRingAlgebraMap b F.q₁ (F.elimInProof_4 k) ∈ 𝒦 := fun k => hmem (some k)
  have hj : j ∉ Finset.univ.erase j := Finset.notMem_erase j _
  have hsplit : boxSum Finset.univ (fun k => E.ℛ.fractionRingAlgebraMap b F.q₁ (F.elimInProof_4 k)) =
      E.ℛ.fractionRingAlgebraMap b F.q₁ (F.elimInProof_4 j) ⊞₂ boxSum (Finset.univ.erase j) (fun k => E.ℛ.fractionRingAlgebraMap b F.q₁ (F.elimInProof_4 k)) := by
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ j)]
    exact spanIdentity_4 spanInProof_19 hj (fun i _ => hb0Impl i)
  rw [hsplit]
  exact (SmulBoxMatrixInfixlData.elimInProof spanInProof_19 ha0 (hb0Impl j) (ZeroFreeHalfPlane.spanMemK spanInProof_19 _ (fun i _ => hb0Impl i))).symm

end ArtinLSeries.LocalResolutionData.OneLeDivIffIsGaloisTheory

end
