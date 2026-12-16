import Statements.EffectiveFaltingsDefinitions
import P.EffectiveFaltingsCosets.ExplicitCosetBounds.CutPresentationHgoodMono
import P.EffectiveFaltingsCosets.ExplicitCosetBounds.BirationalData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace PublishedStatementProof

open Arithmetic.V.EffectiveForm Arithmetic.VojtaEffective Corollaries.LogCotangent Arithmetic.AckermannBounds.LogCotangentImpl in
theorem addIdentity_1223 (a : ℕ → ℕ) : atSum a = fun g d => a (g + d) := rfl

theorem statement_eq_proof_type : EffectiveFaltings.AbelianSetting.OffCosetsWith (Arithmetic.V.EffectiveForm.jump^[5] Arithmetic.VojtaEffective.vojtaConst)
      (fun g d => Arithmetic.V.EffectiveForm.jump^[5] Arithmetic.VojtaEffective.vojtaConst (g + d)) ↔
    (type_of% @_root_.AbelianSetting.offCosetsWith_jump_iterate_vojtaConst) := by
  rw [addIdentity_1223]
  exact EffectiveFaltingsAdditionLawsExistTheory.effectiveFaltingsIffRoot _ _

theorem effectiveFaltingsStatementWith : EffectiveFaltings.StatementWith (Arithmetic.V.EffectiveForm.jump^[5] Arithmetic.VojtaEffective.vojtaConst) :=
  ⟨(Arithmetic.AckermannBounds.LogCotangentImpl.computable_jump_iterate_vojtaConst 5).1, statement_eq_proof_type.mpr _root_.AbelianSetting.offCosetsWith_jump_iterate_vojtaConst,
    fun b => Arithmetic.RetractionTorsionTheory.jump_iterate_vojtaConst_le_ack 5 b⟩

theorem theoremProved : EffectiveFaltings.Statement :=
  ⟨⟨_, effectiveFaltingsStatementWith⟩, EffectiveFaltingsAdditionLawsExistTheory.bGt.mpr _root_.AbelianSetting.additionLawsExist⟩

end PublishedStatementProof

end
