module

public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore
public import P.BoxTileEstimates.TiledBoxFamilies.XCoeProduct

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

theorem submoduleZMod_96 {q D Ω P : ℕ} [NeZero q] [NeZero D] (hP : 1 ≤ P) (mvPowerSeriesPderiv : 1 ≤ Ω) {X'' : MixedSampleSpace → ZMod q}
    {Y₀ : MixedSampleSpace → ZMod D} (hU : IsUniformLocal (pairVariables X'' Y₀)) :
    let X : MixedSampleSpace → ZMod q := fun ω => X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)
    let τ₀ : ℝ := 10 * ((P : ℝ) * D / q + (Ω : ℝ) / D + (P : ℝ) / Ω)
    ∃ (C : MixedSampleSpace → ℕ) (Y' : MixedSampleSpace → ZMod D), IsDeterminedBy C (pairVariables X'' Y₀) ∧ Indep C X'' ∧ IsDeterminedBy Y' (pairVariables X Y₀) ∧
      IsDeterminedBy Y₀ (pairVariables X Y') ∧ IsUniformLocal (pairVariables X Y') ∧
      ∃ (f : ZMod q × ℕ → ZMod P × ℕ × ZMod D) (g : ZMod P × ℕ × ZMod D → ZMod q × ℕ),
        eventProbability (fun ω => f (X'' ω, C ω) ≠ (((X ω).val : ZMod P), (X ω).val / Ω, Y' ω)) ≤ τ₀ ∧
        eventProbability (fun ω => g (((X ω).val : ZMod P), (X ω).val / Ω, Y' ω) ≠ (X'' ω, C ω)) ≤ τ₀ := by
  intro X τ₀
  have hPp : 0 < P := hP
  have hXInProof_18 : 0 < Ω := mvPowerSeriesPderiv
  refine ⟨fun ω => DivModUniqueSetOfOrTheory.oneLeValuation P Ω (X'' ω) (Y₀ ω), fun ω => DivModUniqueSetOfOrTheory.zMod_127 P Ω (X'' ω) (Y₀ ω),
    ?_, ?_, ?_, ?_, ?_, DivModUniqueSetOfOrTheory.evalIdentity_35 P Ω, DivModUniqueSetOfOrTheory.evalEqZero_21 P Ω, ?_, ?_⟩
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show DivModUniqueSetOfOrTheory.oneLeValuation P Ω (X'' ω) (Y₀ ω) = DivModUniqueSetOfOrTheory.oneLeValuation P Ω (X'' ω') (Y₀ ω')
    rw [h1, h2]
  · have hE2Impl : IsUniformLocal (pairVariables X'' fun ω => DivModUniqueSetOfOrTheory.zMod_97 P Ω (X'' ω) (Y₀ ω)) :=
      hU.comp (uniqueApplySymmApply (DivModUniqueSetOfOrTheory.zMod_160 P Ω))
    obtain ⟨-, -, hind⟩ := indepIff.1 hE2Impl
    refine hind.symm.mono ?_ (ExportDependsOnTheory.submoduleInjectiveSubmodule X'')
    intro ω ω' h
    have h' : DivModUniqueSetOfOrTheory.zMod_97 P Ω (X'' ω) (Y₀ ω) = DivModUniqueSetOfOrTheory.zMod_97 P Ω (X'' ω') (Y₀ ω') := h
    show DivModUniqueSetOfOrTheory.oneLeValuation P Ω (X'' ω) (Y₀ ω) = DivModUniqueSetOfOrTheory.oneLeValuation P Ω (X'' ω') (Y₀ ω')
    unfold DivModUniqueSetOfOrTheory.oneLeValuation
    rw [h']
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h1Impl : DivModUniqueSetOfOrTheory.zMod_114 P (X'' ω) (Y₀ ω) = DivModUniqueSetOfOrTheory.zMod_114 P (X'' ω') (Y₀ ω') := h1
    show DivModUniqueSetOfOrTheory.zMod_127 P Ω (X'' ω) (Y₀ ω) = DivModUniqueSetOfOrTheory.zMod_127 P Ω (X'' ω') (Y₀ ω')
    unfold DivModUniqueSetOfOrTheory.zMod_127
    rw [h1Impl, h2]
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h1Impl : DivModUniqueSetOfOrTheory.zMod_114 P (X'' ω) (Y₀ ω) = DivModUniqueSetOfOrTheory.zMod_114 P (X'' ω') (Y₀ ω') := h1
    have h2' : DivModUniqueSetOfOrTheory.zMod_127 P Ω (X'' ω) (Y₀ ω) = DivModUniqueSetOfOrTheory.zMod_127 P Ω (X'' ω') (Y₀ ω') := h2
    unfold DivModUniqueSetOfOrTheory.zMod_127 at h2'
    rw [h1Impl] at h2'
    exact add_right_cancel h2'
  · exact (hU.comp (uniqueApplySymmApply (DivModUniqueSetOfOrTheory.zMod_106 P))).comp (uniqueApplySymmApply (DivModUniqueSetOfOrTheory.zMod_108 P Ω))
  · refine le_trans (DivModUniqueSetOfOrTheory.unfoldMeasureRealMonoLe_2 ?_) (DivModUniqueSetOfOrTheory.valuationConditionLeAdd_2 P Ω hP mvPowerSeriesPderiv hU)
    intro ω hω hg
    exact hω (DivModUniqueSetOfOrTheory.evalIdentityEqZMod P Ω hPp hXInProof_18 hg).1
  · refine le_trans (DivModUniqueSetOfOrTheory.unfoldMeasureRealMonoLe_2 ?_) (DivModUniqueSetOfOrTheory.valuationConditionLeAdd_2 P Ω hP mvPowerSeriesPderiv hU)
    intro ω hω hg
    exact hω (DivModUniqueSetOfOrTheory.evalIdentityEqZMod P Ω hPp hXInProof_18 hg).2

end ZeroFreeHalfPlane
