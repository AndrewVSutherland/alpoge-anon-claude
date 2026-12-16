import P.BombieriLangHeights.DivisorialModels.AbcStatementPair
import P.BombieriLangHeights.DivisorialModels.JumpGt
import P.PointedCurveHeights.RootDifferenceHeights.Filter
import P.PointedCurveHeights.RootDifferenceHeights.AddSubmonoid
import P.EffectiveVojtaInequality.SizedFunctionFields.FinrankFinrankPos
import P.EffectiveVojtaInequality.SizedFunctionFields.LiftCondition9
import P.EffectiveVojtaInequality.SizedFunctionFields.LiftCondition3
import P.EffectiveLogDerivatives.TangentVectorBounds.ValuationConditionIndep
import P.ArithmeticVariants.EtaleCoordinateSystems.LiftCondition3
import P.VarietiesOverNumberFields.PlacesAndVarieties.NormIdentityNormNonneg
import P.VarietiesOverNumberFields.SpecialisationAtPlaces.LangCondition
import P.VarietiesOverNumberFields.PlacesAndVarieties.HcardFinrank
import P.BombieriLangHeights.IdealSheafHeights.DualPole
import P.BombieriLangHeights.IdealSheafHeights.HPdimTIndep
import P.BombieriLangHeights.DivisorialModels.LiftCondition
import P.BombieriLangHeights.DivisorialModels.HPdimTHcard
import P.BombieriLangHeights.DivisorialModels.AlgOfSize
import P.BombieriLangHeights.DivisorialModels.KeyMatrixDet
import P.BombieriLangHeights.DivisorialModels.HgoodProper

namespace Arithmetic.MilnorWood.Cone
open Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.CompleteVarieties Arithmetic.DivisorialModels TupleHeightInequality

theorem jumpInProof_30 {G₀ G : ℕ → ℕ} (t : BallEtaleSizedIteratesData G) (le : ∀ b, G₀ b ≤ G b) (frames : MvPolynomialCardCondition_7 G₀ G₀) :
    SumsCurvesPairPresentData (jump (jump (jump (jump G)))) := by
  have h₀ := t.good
  have h₁ := h₀.jumpImpl
  have h₂ := h₁.jumpImpl
  have h₃ := h₂.jumpImpl
  have pl := normIdentityNormNonneg
  have fr : ChainLiftValidData G^[99 ^ 0] fun H => MvPolynomialCardCondition_7 H H := fun H h g σ ν _ _ _ _ ρ hc hρ F _ _ hF x v hx =>
    (frames g σ ν ρ hc hρ F hF x v hx).imp (ExplicitHeights.LiftLangCondition.exceptionalInProof ((le g).trans (h g)))
      fun b a a' ha ha' => (b a a' ha ha').trans (add_le_add le_rfl (Nat.cast_le.2 ((le g).trans (h g))))
  have subringMonomial := h₀.liftInProof_3 0 fun _ h => finrankFinrankPos_3 _ _ h
  have normLeC := h₀.liftInProof_3 0 fun _ h => Field.liftCondition_5 _ _ h (t.bGt.at h₀ 0)
  have algebraMapInProof_10 := h₀.liftInProof_3 0 fun _ h =>
    liftCondition_43 t.langInProof_2 _ _ h (t.bGt.at h₀ 0) (t.isTranscendenceBasisInProof.at h₀ 0) (t.intermediateFieldAlgebraicNumbers.at h₀ 0)
  have comapInProof_2 := h₀.liftInProof_3 1 fun _ h => Field.liftCondition _ _ h (t.bGt.at h₀ 1) (subringMonomial.at h₀ 1)
  have wittVector_6 := h₀.liftInProof_3 1 fun _ h => HeightTransferImpl.liftCondition_19 _ _ h (t.bGt.at h₀ 1) (normLeC.at h₀ 1)
  have rangeIdentity_3 := h₀.liftInProof_3 2 fun _ h => mvPolynomialMatrix.valuationConditionIndep _ _ h (t.bGt.at h₀ 2) (comapInProof_2.at h₀ 2) (fr.at h₀ 2)
  have pt := h₀.liftInProof_3 2 fun _ h => langCondition_13 pl _ _ h (t.bGt.at h₀ 2) (wittVector_6.at h₀ 2)
  have fs := h₀.liftInProof_3 3 fun _ h => (hcardFinrank pl _ _ h (t.bGt.at h₀ 3) (t.hcardToFinset.at h₀ 3)).1 (rangeIdentity_3.at h₀ 3)
  have sh := h₀.liftInProof_3 3 fun _ h => hPdimTHcard _ _ h (t.bGt.at h₀ 3) (t.hcardToFinset.at h₀ 3) (pt.at h₀ 3)
  have toPArithmeticAction := h₀.liftInProof_3 (P := fun H => EquivPermCondition_3 H (· = 1)) 4 fun _ h =>
    algOfSize_17 _ _ h (t.bGt.at h₀ 4) (sh.at h₀ 4) (algebraMapInProof_10.at h₀ 4)
  have l₁ := t.bGt.next h₀
  have c₁ := t.hcardToFinset.next h₀
  have differentiableOnGtEval := h₁.liftInProof_3 0 fun _ h => IdealSheafHeights.dualPole t.dual t.ext t.langInProof _ _ h (l₁.at h₁ 0)
    (c₁.at h₁ 0) (t.isAlgebraicAdjoin.at h₁ 0) (t.model.at h₁ 0)
  have pa := h₁.liftInProof_3 1 fun _ h => IdealSheafHeights.hPdimTIndep pl _ _ h (l₁.at h₁ 1) (c₁.at h₁ 1)
    ((pt.next h₀).at h₁ 1) (differentiableOnGtEval.at h₁ 1)
  have submoduleInProof_2 := h₁.effectiveFormJump (P := fun H => EquivPermCondition_3 H fun _ => True) fun _ h => keyMatrixDet pl _ _ h ((toPArithmeticAction.next h₀).at h₁ 0)
  have aevalMemSubmodule := h₂.liftInProof_3 0 fun _ h => hgoodProper pl _ _ h ((l₁.next h₁).at h₂ 0) ((pa.next h₁).at h₂ 0)
    (submoduleInProof_2.at h₂ 0)
  exact ⟨lamIdentityDistIdentity pl, CoversAndRothBounds.univIdentity_4,
    CoversAndRothBounds.sumsHSfin CoversAndRothBounds.mvPolynomialNorm CoversAndRothBounds.univIdentity_4, CurvesImpl.filterInProof_2.curvesInProof,
    ((pa.next h₁).next h₂).next h₃, (aevalMemSubmodule.next h₂).next h₃, (((fs.next h₀).next h₁).next h₂).next h₃⟩

theorem jumpInProof_12 (e : TupleHeightInequality.BirationalData) (p : Cone.BirationalData) {G₀ G : ℕ → ℕ} (h₀ : ValuationCondition G) (hLe_70 : ∀ b, G₀ b ≤ G b)
    (frames : MvPolynomialCardCondition_7 G₀ G₀) : ChainLiftValidData (jump^[10] G) SystemCondition := by
  have t := denNum (h₀.valuationConditionEffectiveForm 3) fun _ h => liftConditionHmonoHG _ _ ⟨h₀, h⟩
  have le := fun b => ((hLe_70 b).trans (h₀.jumpLeRoot 0 3 b)).trans ((h₀.valuationConditionEffectiveForm 3).xLeJump b)
  have evalEqSum : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[10] G = f (f (f (f (f (f (f (f^[3] G))))))) := fun _ => rfl
  rw [evalEqSum]
  generalize jump (jump^[3] G) = H at t le
  have h₄ := t.good
  exact jumpInProof_16 t p h₄.jumpImpl.jumpImpl.jumpImpl.jumpImpl (fun b => (((h₄.xLeJump b).trans (h₄.jumpImpl.xLeJump b)).trans
    (h₄.jumpImpl.jumpImpl.xLeJump b)).trans (h₄.jumpImpl.jumpImpl.jumpImpl.xLeJump b)) (jumpInProof_30 t le frames) (jumpInProof_7 t e p)

end Arithmetic.MilnorWood.Cone
