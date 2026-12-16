import P.TranscendenceValuations.ReductionModPrimes.IsAlgebraicFieldDual
import P.TranscendenceValuations.SeparableDerivations.TopL
set_option autoImplicit false

namespace UniformBoundedness.ReductionModP

theorem move : IsAlgClosedCharZeroCondition_3 := by
  intro E L σ _ coeffIffRange _ _ _ _ _ ψ Z D₀ n D y hZImpl cr hy
  let _ := ψ.toAlgebra
  have := hZImpl.fin
  have memSupMapAddMem : IsTranscendenceBasis ℚ Z := hZImpl.ind.isTranscendenceBasis_iff_isAlgebraic.2
    (IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance)
  obtain ⟨al, e, j, j0Impl, hj⟩ := RangeFinSuccSubAddSubCommTheory.isDedekindDomainNeIsIntegral memSupMapAddMem hZImpl.dual cr.tb cr.dual hy
  refine ⟨j, j0Impl, fun O u ⟨hk, u0, ht, hw⟩ => ?_⟩
  have submoduleInProof_36 := RangeFinSuccSubAddSubCommTheory.isTranscendenceBasisInProof_8 cr.tb u0 ht hw
  obtain ⟨u', isTranscendenceBasisInProof_34, h1, h2, pr⟩ := RangeFinSuccSubAddSubCommTheory.comapEqValuation memSupMapAddMem e hk u0 ht hw
  obtain ⟨D', hD'⟩ := (isAlgebraicFieldDual E σ u' coeffIffRange.fg isTranscendenceBasisInProof_34).1
  refine ⟨RangeFinSuccSubAddSubCommTheory.matrixNeZero_17 submoduleInProof_36 cr.dual, u', e 0, D', hD', ⟨fun c => ?_, h1, h2⟩, (congrArg O.valuation hj).trans_le
    (RangeFinSuccSubAddSubCommTheory.algebraMapMemEval submoduleInProof_36 hk u0 ht hw (fun N K h c hc => ?_) e isTranscendenceBasisInProof_34 hD'.dual pr)⟩
  · have := hk c
    rw [ValuationSubring.mem_comap]
    simpa using this
  · exact Val.powDvdIdeal (D := D) (fun m => by simpa using hk (m : ℚ)⁻¹) (K := K) (fun a => h a a.2) hc

end UniformBoundedness.ReductionModP
