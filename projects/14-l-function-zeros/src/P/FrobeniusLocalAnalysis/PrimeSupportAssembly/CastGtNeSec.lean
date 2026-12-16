module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.AppStep

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.MemSuppDivLeSelfTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem castGtNeSec (E : LocalResolutionData L) {m q : ℕ} [NeZero q] {a Θ : MeasurableBddAboveCarrier L} (ha : E.MatrixPosCardBitsData m a q) (hΘ : E.MatrixPosCardBitsData m Θ q)
    (ξ : ℝ≥0) {X X' : MixedSampleSpace → expIdentity E.w.D q} (hX : IsUniformLocal X) (hX' : IsUniformLocal X') :
    E.S.b (E.ℛ.fractionRingAlgebraMap a q X') (E.S.isUnitIffEval (ξ • E.ℛ.fractionRingAlgebraMap Θ q X')) =
      E.S.b (E.ℛ.fractionRingAlgebraMap a q X) (E.S.isUnitIffEval (ξ • E.ℛ.fractionRingAlgebraMap Θ q X)) := by
  obtain ⟨g, hg⟩ := ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.conj hX hX'
  subst hg
  have powDvdIdeal : ∀ {b : MeasurableBddAboveCarrier L}, E.MatrixPosCardBitsData m b q → lamInProof E.w E.sc E.matrixInProof_11 E.B m b := fun h =>
    ⟨h.1, h.2.1, E.g, E.logBound, E.hMulLeB, h.2.2.2.1⟩
  have h1 : E.ℛ.fractionRingAlgebraMap a q (ArithmeticProofFramework.ResidueGeometry.moveVar g X) = g • E.ℛ.fractionRingAlgebraMap a q X :=
    ((E.ℛ.eqv (powDvdIdeal ha) ha.2.2.2.2) g X hX).symm
  have h2 : E.ℛ.fractionRingAlgebraMap Θ q (ArithmeticProofFramework.ResidueGeometry.moveVar g X) = g • E.ℛ.fractionRingAlgebraMap Θ q X :=
    ((E.ℛ.eqv (powDvdIdeal hΘ) hΘ.2.2.2.2) g X hX).symm
  rw [h1, h2, ← ArithmeticProofFramework.ResidueGeometry.sMulCommClassGe, ArtinLSeries.LamDenseIsDenseLamData.artinLSeriesEq E.S, ArtinLSeries.LamDenseIsDenseLamData.sumCongrEq E.S]

end ArtinLSeries.MemSuppDivLeSelfTheory

end
