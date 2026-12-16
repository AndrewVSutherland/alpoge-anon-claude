import P.BombieriLangHeights.DivisorialModels.FramesCone
import P.EffectiveFunctionFields.SpecialisationHeights.Filter
import P.EffectiveFunctionFields.DivisorialForms.Filter
import P.BombieriLangHeights.DivisorialModels.SchemeSetting2
import P.EffectiveVojtaInequality.ModelProximityRelations.ComputableConst
import P.BombieriLangHeights.HeightTransferSites.IdxBasis
import P.BombieriLangHeights.HeightTransferSites.BGtSec
import P.BombieriLangHeights.HeightTransferSites.Chart
import P.BombieriLangHeights.HeightTransferSites.SmallSec
import P.BombieriLangHeights.HeightTransferSites.BGtFinrank
import P.BombieriLangHeights.HeightTransferSites.TopologicalSpaceCloseds

namespace Arithmetic.HeightTransfer

open V.EffectiveForm MilnorWood MilnorWood.TupleHeightInequality

theorem jumpGt {G₀ G : ℕ → ℕ} (h₀ : ValuationCondition G) (hLe_70 : ∀ b, G₀ b ≤ G b) (v : DivisorialModels.PairMvPolynomialCondition G₀) :
    ChainLiftValidData (jump^[11] G) fun H => MvPolynomialDataCondition_7 H ∧ MvPolynomialDataCondition_5 H := by
  have t := denNum (h₀.valuationConditionEffectiveForm 3) fun _ h => liftConditionHmonoHG _ _ ⟨h₀, h⟩
  have le := fun b => ((hLe_70 b).trans (h₀.jumpLeRoot 0 3 b)).trans ((h₀.valuationConditionEffectiveForm 3).xLeJump b)
  have hPowIdentity_259 : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[11] G = f (f (f (f (f (f (f (f (f^[3] G)))))))) := fun _ => rfl
  rw [hPowIdentity_259]
  generalize jump (jump^[3] G) = H at t le
  have h₄ := t.good
  have h₈ := h₄.jumpImpl.jumpImpl.jumpImpl.jumpImpl
  have up := fun b => (((h₄.xLeJump b).trans (h₄.jumpImpl.xLeJump b)).trans (h₄.jumpImpl.jumpImpl.xLeJump b)).trans
    (h₄.jumpImpl.jumpImpl.jumpImpl.xLeJump b)
  have small := Cone.jumpInProof_7 t TupleHeightInequality.filterInProof_2 Cone.filterInProof_2
  have bGt := (((t.bGt.next h₄).next h₄.jumpImpl).next h₄.jumpImpl.jumpImpl).next h₄.jumpImpl.jumpImpl.jumpImpl
  generalize jump (jump (jump (jump H))) = K at h₈ up small bGt
  have siImpl := h₈.liftInProof_3 0 fun _ h => bGtSec G₀ _ _ (fun b => (le b).trans (up b)) h (bGt.at h₈ 0) v
  have smImpl := h₈.liftInProof_3 1 fun _ h => bGtSmall _ _ h (bGt.at h₈ 1) (small.at h₈ 1)
  have mvPolynomialAddBound := (h₈.liftInProof_3 2 fun _ h => smallSec _ _ h (siImpl.at h₈ 2) (smImpl.at h₈ 2)).next h₈
  have h₉ := h₈.jumpImpl
  have hBGtIdentity_12 := (bGt.next h₈).at h₉ 0
  have tr := h₉.jumpImpl.liftInProof_3 0 fun _ h => bGtFinrank _ _ _ h₉ h hBGtIdentity_12
    (idxBasis _ _ (hboundEqn t.lift t.etale t.dual t.ext _ h₉ hBGtIdentity_12)) (mvPolynomialAddBound.at h₉ 0)
  exact fun H' h => ⟨((mvPolynomialAddBound.next h₉).next h₉.jumpImpl) H' h, (tr.next h₉.jumpImpl) H' h⟩

theorem localResolutionDataNeZero : ExplicitInequalitiesImpl := by
  have eq : const = jump^[11] DivisorialModels.finrankBound_6 := by
    rw [const, DivisorialModels.finrankBound_6, V.EffectiveLogDerivatives.jumpAck, ← Function.iterate_add_apply,
      ← Function.iterate_add_apply]
  have all : ∀ G : ℕ → ℕ, Computable G → ∀ i, Computable (jump^[i] G) := fun G hG i => by
    induction i with
    | zero => exact hG
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact computableConst _ ih
  have h := jumpGt (G := DivisorialModels.finrankBound_6) (Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory.hconstJumpBaseHG.1.valuationConditionEffectiveForm 3) (fun _ => le_rfl)
    DivisorialModels.localResolutionDataNeZero.2.2.1
  rw [ExplicitInequalitiesImpl, eq]
  exact ⟨all _ DivisorialModels.localResolutionDataNeZero.2.1 11, h _ fun _ => le_rfl⟩

end Arithmetic.HeightTransfer
