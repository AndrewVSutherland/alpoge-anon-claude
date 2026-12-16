module
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.ZModElim

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.MapUnivEquivToEmbeddingTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.LocalResolutionData.RightInvLeftInvTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem submoduleExpIdentityGt (E : LocalResolutionData L) {ι : Type} [Fintype ι] [DecidableEq ι] {x y : ι} (hxy : x ≠ y)
    (a : ι → MeasurableBddAboveCarrier L) (m : ℕ) {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (q : ι → ℕ) [∀ z, NeZero (q z)]
    (X : ∀ z, MixedSampleSpace → expIdentity E.w.D (q z)) (hx : q x = n₁) (hz : ∀ z, z ≠ x → q z = n₂) (hJImpl : E.LocalResolutionDataCondition X)
    (hF : ∀ z, E.MatrixPosCardBitsData m (a z) (q z)) :
    E.spanUniv a q X = E.ℛ.fractionRingAlgebraMap (a x) n₁ (submoduleExpIdentity_21 hx (X x)) ⊞₂ E.ℛ.fractionRingAlgebraMap (a y) n₂ (submoduleExpIdentity_21 (hz y hxy.symm) (X y)) ⊞₂
      E.spanUniv (fun z : ArtinLSeriesLocalResolutionData x y => a z.1) (fun _ => n₂) (fun z => submoduleExpIdentity_21 (hz z.1 z.2.1) (X z.1)) := by
  let U := submoduleExpIdentity_21 hx (X x)
  let Y₀ := submoduleExpIdentity_21 (hz y hxy.symm) (X y)
  let T₀ : ArtinLSeriesLocalResolutionData x y → MixedSampleSpace → expIdentity E.w.D n₂ := fun z => submoduleExpIdentity_21 (hz z.1 z.2.1) (X z.1)
  let a' : Option (Option (ArtinLSeriesLocalResolutionData x y)) → MeasurableBddAboveCarrier L := fun o => match o with
    | none => a x
    | some none => a y
    | some (some z) => a z.1
  let qq := NatCastZmodValPropTheory.powBoundInProof_281 (ι := ArtinLSeriesLocalResolutionData x y) n₁ n₂ n₂
  let XXImpl : ∀ o, MixedSampleSpace → expIdentity E.w.D (qq o) := NatCastZmodValPropTheory.submoduleExpIdentity_20 U Y₀ T₀
  have idealCondition : IsUniformLocal fun ω => (U ω, Y₀ ω, fun z => T₀ z ω) := zModGt_3 E hxy q X hx hz hJImpl
  have hJX : E.LocalResolutionDataCondition XXImpl := NatCastZmodValPropTheory.submoduleIndepExpIdentityGt_2 _ _ _ idealCondition
  have elimSym_2 : ∀ o, E.MatrixPosCardBitsData m (a' o) (qq o) := by
    intro o
    rcases o with _ | _ | z
    · show E.MatrixPosCardBitsData m (a x) n₁
      rw [← hx]
      exact hF x
    · show E.MatrixPosCardBitsData m (a y) n₂
      rw [← hz y hxy.symm]
      exact hF y
    · show E.MatrixPosCardBitsData m (a z.1) n₂
      rw [← hz z.1 z.2.1]
      exact hF z.1
  have hX' := iffCardSubmoduleIndep.1 hJX
  have hxo : ∀ o, IsPolarToInvariants (E.ℛ.fractionRingAlgebraMap (a' o) (qq o) (XXImpl o)) ∧ IsFixedByStabilizer (XXImpl o) (E.ℛ.fractionRingAlgebraMap (a' o) (qq o) (XXImpl o)) := by
    intro o
    have hT : lamInProof E.w E.sc E.matrixInProof_11 E.B m (a' o) :=
      ⟨(elimSym_2 o).1, (elimSym_2 o).2.1, E.g, E.logBound, E.hMulLeB, (elimSym_2 o).2.2.2.1⟩
    exact ⟨E.ℛ.topInProof_2 (XXImpl o) hT (elimSym_2 o).2.2.2.2 (hX'.1 o), E.ℛ.fix (XXImpl o) hT (elimSym_2 o).2.2.2.2 (hX'.1 o)⟩
  have hD : E.w.W.IsDense := E.w.toSubmoduleMaskElimMaskData.isDense
  obtain ⟨𝒦, spanInProof_19, hmem, -⟩ := matrixConditionMembership hX'.2 hxo
  let e : Option (Option (ArtinLSeriesLocalResolutionData x y)) ≃ ι := famZMod_8 hxy
  have hptImpl : ∀ o, E.ℛ.fractionRingAlgebraMap (a (e o)) (q (e o)) (X (e o)) = E.ℛ.fractionRingAlgebraMap (a' o) (qq o) (XXImpl o) := by
    intro o
    rcases o with _ | _ | z
    · show E.ℛ.fractionRingAlgebraMap (a x) (q x) (X x) = E.ℛ.fractionRingAlgebraMap (a x) n₁ (submoduleExpIdentity_21 hx (X x))
      exact artinLSeriesLocalResolutionDataEq_2 E hx (a x) _
    · show E.ℛ.fractionRingAlgebraMap (a y) (q y) (X y) = E.ℛ.fractionRingAlgebraMap (a y) n₂ Y₀
      exact artinLSeriesLocalResolutionDataEq_2 E _ (a y) _
    · show E.ℛ.fractionRingAlgebraMap (a z.1) (q z.1) (X z.1) = E.ℛ.fractionRingAlgebraMap (a z.1) n₂ (T₀ z)
      exact artinLSeriesLocalResolutionDataEq_2 E _ (a z.1) _
  calc E.spanUniv a q X = boxSum Finset.univ (fun i => E.ℛ.fractionRingAlgebraMap (a i) (q i) (X i)) := rfl
    _ = boxSum (Finset.univ.map e.toEmbedding) (fun i => E.ℛ.fractionRingAlgebraMap (a i) (q i) (X i)) := by
      rw [Finset.map_univ_equiv]
    _ = boxSum Finset.univ (fun o => E.ℛ.fractionRingAlgebraMap (a (e o)) (q (e o)) (X (e o))) :=
      IndepIsDenseTheory.spanIdentity_7 spanInProof_19 e.toEmbedding (fun o _ => by
        show E.ℛ.fractionRingAlgebraMap (a (e o)) (q (e o)) (X (e o)) ∈ 𝒦
        rw [hptImpl o]
        exact hmem o)
    _ = boxSum Finset.univ (fun o => E.ℛ.fractionRingAlgebraMap (a' o) (qq o) (XXImpl o)) := by
      congr 1
      funext o
      exact hptImpl o
    _ = _ := NatCastZmodValPropTheory.spanIdentity_82 spanInProof_19 _ hmem

end ArtinLSeries.LocalResolutionData.MapUnivEquivToEmbeddingTheory

end
