import P.ShafarevichVarieties.EffectiveDefinability.EncArr
import P.ShafarevichVarieties.EffectiveDefinability.DenumerableEncode

set_option autoImplicit false
namespace EffectiveDefinability.OptExistsFinSuccPiTheory
open subalgebraInProof_5

theorem mulEqPow_2 : SubalgebraEndCondition_2 := by
  intro Γ ι _ κ _ n
  refine ⟨primrecIff.2 zeroGt_5, fun h => primrecIff.2 (listRangeMemRangeGt h), fun h => ⟨primrecIff.2 (primrecIff.1 h).opt, fun h' => primrecIff.2 ((primrecIff.1 h).instMulIdentityCard h'),
    fun h' => ⟨primrecIff.2 ((primrecIff.1 h).inlMemInr (primrecIff.1 h')), primrecIff.2 ((primrecIff.1 h).mprInProof (primrecIff.1 h'))⟩⟩, fun _ => .rfl,
    fun v => natAbsEqFactorial (u := fun a => subalgebraEnd_2.cd (v a).1) (v := fun a => subalgebraEnd_2.cd (v a).2), fun w i h h' => ?_,
    fun v h => ⟨inrLeCard Primrec.succ h, (inrLeCard natDegreeNeEval_2 h :), (inrLeCard degreeOfEqMinpoly h :), fun v' h' => ?_, fun A h' => hasDerivAtGtEval primrecGtEncode h' h⟩, _, Primrec.const 0, fun _ => rfl⟩
  · obtain ⟨g, p, q⟩ := hasDerivAtGtEval (primrecGtDenumerable 0) h h'
    exact ⟨g, p, fun a => (denumerableIdentity (subalgebraEnd_2.cd ∘ w a) (i a)).trans (q a)⟩
  · obtain ⟨g, p, q⟩ := h
    obtain ⟨g', p', q'⟩ := h'
    exact ⟨_, Primrec.eq.comp p p', fun a => by rw [← q, ← q']; exact subalgebraEnd_2.inj.eq_iff.symm⟩

end EffectiveDefinability.OptExistsFinSuccPiTheory
