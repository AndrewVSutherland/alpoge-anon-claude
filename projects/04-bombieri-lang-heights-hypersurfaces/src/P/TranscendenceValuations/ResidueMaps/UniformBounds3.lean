import P.TranscendenceValuations.PrimeReductionFilters.HImageDisjoint
import P.TranscendenceValuations.ResidueMaps.TransitionMap
import P.TranscendenceValuations.ResidueMaps.CenterInvariant2
import P.TranscendenceValuations.ResidueMaps.Image2MulLinearIndependentOption
import P.TranscendenceValuations.ResidueMaps.IsIntegralIdeal

set_option autoImplicit false
noncomputable section
namespace UniformBounds.KerSubtypeAndTheory
open Filter Submodule Set submoduleInProof_105
open UniformBoundedness.ReductionModP (filterInProof ValuationSubringOverCondition submoduleInProof_2 subringMvPolynomial_3 grpOver)
open UniformBoundedness.RelativeReductionModP (subringPadicAlgCl Wf KillingFormToSubmoduleCondition)
open DynamicalSetting (AlgebraicClosureCarrier)

theorem regMemBot {K : Type} [Field K] [Algebra AlgebraicClosureCarrier K] (h : IntermediateFieldCharZeroCondition AlgebraicClosureCarrier K) : subringPadicAlgCl AlgebraicClosureCarrier K :=
  have := zeroLocusGt AlgebraicClosureCarrier K
  ⟨h, idealMemAdjoin⟩

theorem uniformBounds_114 : UniformBounds.ValuationSubringCondition_15 := by
  intro pow aevalEqSpan Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D permInProof_13 tb isHomogeneousIdentity aMemIntermediateField gt
  obtain ⟨W, hW⟩ := UniformBoundedness.RelativeReductionModP.isIntegralIdeal (k := AlgebraicClosureCarrier)
  obtain ⟨m, m1, c, l, b, E, V, F, fVImpl, subalgebraInProof_4, MvPolynomialCardCondition_5, -, valuationLtOne, hF, h⟩ := aevalEqSpan Ω R τ κ t y D permInProof_13 tb isHomogeneousIdentity aMemIntermediateField gt W hW
  obtain ⟨r, ψ, li, rfl⟩ := linearIndependentMemSubmodule fVImpl
  refine ⟨m, by omega, c, l, r, b, ψ, fun i => valuationLtOne _ (subset_span ⟨i, rfl⟩), fun n L _ _ _ _ ι hι => ?_⟩
  obtain ⟨M, ptsImage, hM, ev⟩ := h (Fin n) L ι hι
  have r1 := regMemBot permInProof_13
  obtain ⟨fL, -, -, -, ind, -⟩ := pow.2 Ω R isHomogeneousIdentity.fg aMemIntermediateField L (Fin n) ι hι
  have r2 : subringPadicAlgCl AlgebraicClosureCarrier R := regMemBot (permInProof_13.trans isHomogeneousIdentity.fg)
  have addBound : subringPadicAlgCl AlgebraicClosureCarrier L := regMemBot (permInProof_13.trans fL)
  obtain ⟨e, cardInProof_2, e0⟩ := (Submodule.ne_bot_iff E).1 subalgebraInProof_4
  have mem : ∏ i, ι i e ∈ span Ω (M : Set L) := by
    obtain ⟨k1Impl, -, k3, k4⟩ := UniformBoundedness.RelativeReductionModP.evalEqPow W hW Ω L
    have fr : ∃ᶠ p in filterInProof, p % m = 1 := idealNeZero m1
    obtain ⟨p, p1, ⟨⟨o⟩, -⟩, p3Impl, primrecGtPair, primrecGt, mulVecAddMulVecSmul⟩ := (fr.and_eventually (k1Impl.and ((k3 _ (finite_singleton (∏ i, ι i e))).and
      ((k4 _ _ (fg_span (finite_singleton (∏ i, ι i e))) (intermediateFieldInProof_20 ptsImage)).1.and ((hW.mem R e).and ev))))).exists
    refine primrecGtPair.2.2 ?_ (mem_span_singleton_self _)
    rw [p3Impl.1, image_singleton, span_singleton_le_iff_mem]
    have := mulVecAddMulVecSmul p1 _ rfl (subset_span ⟨fun _ => e, fun _ => (hF p e).1 cardInProof_2 primrecGt, rfl⟩)
    refine span_mono ?_ this
    rintro a ⟨-, g, intermediateFieldInProof_7, rfl⟩
    exact ⟨g, subset_span intermediateFieldInProof_7, rfl⟩
  obtain ⟨a, elimInProof_8, a0⟩ := centerInvariant ψ ι (ind _ ψ li) (MvPolynomialCardCondition_5 cardInProof_2) e0 M (fun g hg => (hM g hg).2) mem
  exact ⟨a, (hM _ elimInProof_8).1, a0⟩

end UniformBounds.KerSubtypeAndTheory
