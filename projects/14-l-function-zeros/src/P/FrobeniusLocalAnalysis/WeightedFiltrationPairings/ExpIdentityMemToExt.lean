module

public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ResidueField
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubmoduleExpIdentity
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SpanUnivBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.MLeNIsGaloisTheory.ToExtFixTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.LocalResolutionData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem expIdentityMemToExt (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, (F.M : ℝ) ≤ E.Z ^ κ → ∀ X₀ : MixedSampleSpace → expIdentity E.w.D F.q,
      IsUniformLocal (fun ω => (X₀ ω, fun k => F.elimInProof_4 k ω)) →
      (E.ℛ.fractionRingAlgebraMap F.y F.q X₀, E.ℛ.fractionRingAlgebraMap F.residueIdentity F.q X₀) ∈ neZeroSubmodule E.ℛ E.g ∧
        OrderDualCondition E.w.toExt {E.ℛ.fractionRingAlgebraMap F.y F.q X₀, E.ℛ.fractionRingAlgebraMap F.residueIdentity F.q X₀} {F.spanUniv_3, spanUniv_13 F} := by
  intro κ
  obtain ⟨c2, h2⟩ := IsGaloisNeZeroTheory_3.existsLocalResolutionDataTop (L := L)
  obtain ⟨c3Impl, h3⟩ := ArtinLSeries.LocalResolutionData.residueIdentityLeTop (L := L)
  refine ⟨max c2 c3Impl, fun E hE F _ X₀ hU => ?_⟩
  have hE2Impl : E.SubringLamCondition c2 := hE.mono (le_max_left _ _)
  have hMap_3 : E.SubringLamCondition c3Impl := hE.mono (le_max_right _ _)
  have hPowEqPolynomial_2 : E.MatrixPosCardBitsData F.m F.residueIdentity F.q := (h3 E hMap_3 F).1 F.residueIdentity (by simp) F.q (by simp)
  have hy₁ : E.MatrixPosCardBitsData F.m F.y F.q₁ := h2 E hE2Impl F.m 0 F.q F.q₁ F.y F.mLeNUnfold F.oneBoundSide F.topBound_9
  have hs₁ : E.MatrixPosCardBitsData F.m F.s F.q₁ := h2 E hE2Impl F.m 0 F.q F.q₁ F.s F.mLeNAddApply F.oneBoundSide F.topBound_9
  obtain ⟨hX, hXs, -⟩ := (indepIff (E := X₀) (E' := fun ω k => F.elimInProof_4 k ω)).1 hU
  obtain ⟨hBoundedDegreeIdentity, -⟩ := (iffCardSubmoduleIndep (E := F.elimInProof_4)).1 hXs
  have powDvdIdeal : ∀ {a : MeasurableBddAboveCarrier L} {q : ℕ}, E.MatrixPosCardBitsData F.m a q → lamInProof E.w E.sc E.matrixInProof_11 E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.logBound, E.hMulLeB, h.2.2.2.1⟩
  have hfix : ∀ a : MeasurableBddAboveCarrier L, E.MatrixPosCardBitsData F.m a F.q₁ →
      IsFixedByStabilizer (fun ω j => F.elimInProof_4 j ω) (boxSum Finset.univ fun j => E.ℛ.fractionRingAlgebraMap a F.q₁ (F.elimInProof_4 j)) := fun a ha =>
    QuantitativeNeZeroSubmoduleDepthData.submoduleMatrixGtSpan hXs _ (fun j => E.ℛ.topInProof_2 (F.elimInProof_4 j) (powDvdIdeal ha) ha.2.2.2.2 (hBoundedDegreeIdentity j))
      (fun j => E.ℛ.fix (F.elimInProof_4 j) (powDvdIdeal ha) ha.2.2.2.2 (hBoundedDegreeIdentity j))
  refine ⟨⟨F.m, F.q, inferInstance, F.y, F.residueIdentity, X₀, F.hOneLeM, F.m_le_n, F.mLeNUnfold.2.2.2.1, hPowEqPolynomial_2.2.2.2.1, F.adm, hX,
    rfl⟩, ?_⟩
  refine LamDenseIsDenseLamData.hIIndep hU ?_ ?_
  · intro y hy
    rcases hy with rfl | hy
    · exact E.ℛ.fix X₀ (powDvdIdeal F.mLeNUnfold) F.adm hX
    · rw [Set.mem_singleton_iff.1 hy]; exact E.ℛ.fix X₀ (powDvdIdeal hPowEqPolynomial_2) F.adm hX
  · intro z hz
    rcases hz with rfl | hz
    · exact hfix F.y hy₁
    · rw [Set.mem_singleton_iff.1 hz]; exact hfix F.s hs₁

end ArtinLSeries.LocalResolutionData.MLeNIsGaloisTheory.ToExtFixTheory

end
