module
public import P.FaltingsHeightBounds.NeronModels.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.NeronModels.ValuationExistsUniformizerMapZero
public import P.FaltingsHeightBounds.NeronModels.HcompHrankHrankValuation
public import P.FaltingsHeightBounds.NeronModels.ValuationSubringComap
public import P.FaltingsHeightBounds.NeronModels.IntermediateFieldAdjoin2

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Neron.ProCondition_2
open NumberField IsDedekindDomain Module
open scoped Nat

theorem neron (h1 : NumberFieldHeightOneSpectrum_37) (h2 : NumberFieldHeightOneSpectrum_51) (h3 : IntermediateFieldValuationSubring_2)
    (h4 : IsCompositumAlgebraMapCondition_3) : ProCondition_2 := by
  intro hG hC
  unfold PadicValNatCondition_2 ValuationAlgebraMapNatTraceDualData
  intro L K _ _ _ _ g δ l w u hl valuationInProof_86 hMapAlgebraMapIdentity halg hind hfin hdegImpl univInvFun
  obtain ⟨L', K', _, _, _, _, _, _, w', π, t, hcomp, isAbovePlace_4, hValueNeZero, primrecSuccPolynomial, hValuationEqBy_22, ht, hgen⟩ :=
    h1 L K w δ ! (Nat.factorial_pos δ) halg
  obtain ⟨linearIndependentInProof_55, hfin', coeffInProof_54⟩ := h4 L K L' K' g δ u hcomp hind hfin hdegImpl
  haveI := hfin'
  obtain ⟨O, kInProof_3, hres, hrank⟩ :=
    hG L' K' g (algebraMap K K' ∘ u) w' linearIndependentInProof_55 (Algebra.IsAlgebraic.of_finite _ _)
  have hvalImpl := h2 L K L' K' g δ l w w' u π t O hl valuationInProof_86 hMapAlgebraMapIdentity hfin hdegImpl hcomp isAbovePlace_4 hValueNeZero primrecSuccPolynomial hValuationEqBy_22 ht hgen
    kInProof_3 hres hrank
  have hValuationEqBy_7 : O.valuation (l : K') < 1 := by
    have hw : w.valuation L (l : L) < 1 := by
      simpa using (w.valuation_lt_one_iff_mem (K := L) (l : 𝓞 L)).2 valuationInProof_86
    have hw' : w'.valuation L' (l : L') < 1 := by
      simpa using (isAbovePlace_4 (l : L)).2 hw
    have hmem : (l : K') ∈ O := by
      simpa using (hres (l : L')).2 hw'.le
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hmem) fun h1 => ?_
    have hAlgebraMapNeZero : (l : L') ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
    have hinv : algebraMap L' K' (l : L')⁻¹ ∈ O := by
      rw [map_inv₀, ← O.valuation_le_one_iff, map_inv₀, map_natCast, h1, inv_one]
    have h2 := (hres _).1 hinv
    rw [map_inv₀] at h2
    have h3 :=
      one_lt_inv_iff₀.2 ⟨(Valuation.pos_iff _).2 hAlgebraMapNeZero, hw'⟩
    exact absurd h2 (not_le.2 h3)
  have hsep := h3 L' K' (IntermediateField.adjoin L' (Set.range (algebraMap K K' ∘ u))) O δ l hl hMapAlgebraMapIdentity hValuationEqBy_7 hfin'
    coeffInProof_54
  obtain ⟨O', hO', hchart⟩ := hC L' K' g w' O (algebraMap K K' ∘ u) linearIndependentInProof_55 hfin' kInProof_3 hvalImpl hsep
  refine univInvFun L' K' w' hcomp isAbovePlace_4 ⟨0, O', fun _ => by simp, ?_⟩
  simp only [Pi.zero_apply, map_zero, sub_zero, Nat.cast_one, div_one]
  exact hchart

end Arithmetic.AbelianHeights.Neron.ProCondition_2

namespace Arithmetic.AbelianHeights.Neron

public theorem proCondition : ProCondition_2 :=
  ProCondition_2.neron ProCondition_2.valuationExistsUniformizerMapZero ProCondition_2.hcompHrankHrankValuation ProCondition_2.valuationSubringComap
    ProCondition_2.intermediateFieldAdjoin_13

end Arithmetic.AbelianHeights.Neron
