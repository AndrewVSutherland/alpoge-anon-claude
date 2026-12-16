module

public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.ExistsGamPrimitiveElementConstant
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.PrimeDiscrLeSubalgebra

@[expose] public section

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem cardLog_7 (hH : ZeroFreeHalfPlane.Field.QuantitativeImpl.NeZeroMeasurableConditionCondition L) (hR : AlgebraMapToExtCondition L) (hC : IicPrimeCardCondition (frobeniusWeight L)) : QuantitativeLogCondition L := by
  intro w₀ β₀ filterInProof_54 hAddBound_15
  obtain ⟨K₀, Q, cH, hrunImpl⟩ := existsGamPrimitiveElementConstant hH hR hC
  refine ⟨K₀, Fintype.card (L ≃ₐ[ℚ] L) * Real.log Q, 12, fun a => ?_⟩
  by_cases ha : 0 ≤ a
  · obtain ⟨c₀, hmainImpl⟩ := SubalgebraGamPrimitiveElementData.rangeEqIdeal hH hR hC β₀ 12 a K₀ Q cH
    obtain ⟨gam_2, primitiveElementConstantImpl, c₁, hGamPrimitiveElementConstant⟩ := hrunImpl β₀ 12 a filterInProof_54 hAddBound_15 le_rfl ha c₀
    refine ⟨c₁, fun B => ?_⟩
    obtain ⟨x₁, hx₁⟩ := hGamPrimitiveElementConstant c₁ le_rfl B
    obtain ⟨x₂, hx₂⟩ := hmainImpl c₀ le_rfl gam_2 primitiveElementConstantImpl c₁ B
    refine ⟨max x₁ x₂, ?_⟩
    intro x hx η hOneBound_22 hLe_52 K hK w _ sc h hS q _ hq1Impl hq2Impl N I detEqFromCols hN hI hAddBound_18 start num ψ hψ hnum finsuppSingle_54 hst hap D J
      scInProof_7
    let subalgebraInProof : QuantitativeNeZeroStartScData L β₀ 12 a c₁ B :=
      { x := x, η := η, K := K, w := w, sc := sc, h := h, q := q, neZeroInProof := inferInstance, N := N, I := I,
        detEqFromCols := detEqFromCols, start := start, num := num, ψ := ψ, D := D, J := J, hPowBound_8 := hOneBound_22, hLe_3 := hLe_52, valuationIdentityIdentity_5 := hK,
        isDedekindDomainNeIsIntegral := hS, hPowLeLog := hq1Impl, logBound_14 := hq2Impl, expBound_3 := hN, bMembership_3 := hI, hUnivLeX := hAddBound_18, hNumBound := hψ,
        num_le := hnum, ψ_zero := finsuppSingle_54, powBoundInProof_61 := hst, matrixInProof_15 := hap, hNeZeroGt := scInProof_7 }
    by_cases hI0 : I = 0
    · exact QuantitativeNeZeroStartScData.primeDiscrLeSubalgebra subalgebraInProof hI0 K₀ _
    · obtain ⟨R⟩ := hx₁ subalgebraInProof (le_of_max_le_left hx) (Nat.one_le_iff_ne_zero.mpr hI0)
      exact hx₂ subalgebraInProof R (le_of_max_le_right hx)
  · refine ⟨0, fun B => ⟨1, ?_⟩⟩
    intro x hx η hOneBound_22 hLe_52
    have h1 : (1 : ℝ) ≤ x ^ (-a) := Real.one_le_rpow hx (by linarith)
    linarith

end ArtinLSeries
