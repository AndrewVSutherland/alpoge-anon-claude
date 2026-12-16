import P.CanonicalClassInequality.NodalReduction.UnderRingsCentreRedData
import P.CurvesOverFunctionFields.LocalNodalReduction.RedHa
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct
import P.CurvesOverFunctionFields.SemistableReduction.Subring

noncomputable section

namespace Arithmetic.Parshin

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical

set_option linter.unusedSectionVars false

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem SchemeBranchSmoothCurveIntegralData.meanInProof (k : SchemeBranchSmoothCurveIntegralData) (h : ElimInrCondition L t) : BothOffVData L t := k.spanRange_3.mean L Ω t h

theorem SchemeBranchSmoothCurveIntegralData.scaleInProof_2 (k : SchemeBranchSmoothCurveIntegralData) (h : ElimInrCondition L t) (b : FieldPointAbsoluteValueStrictData L t) : ValuationCharCharZeroOffDiagData L b.1 := k.bundleInProof L Ω t h b

theorem SchemeBranchSmoothCurveIntegralData.starRingEndEqPadicAlgCl (k : SchemeBranchSmoothCurveIntegralData) (h : ElimInrCondition L t) (b : FieldPointAbsoluteValueStrictData L t) : ValuationCoeffGenIdentityOffDiagData L b.1 := k.valuationCondition_5 L Ω b.1 (k.scaleInProof_2 h b)

theorem SchemeBranchSmoothCurveIntegralData.algebraMapIff_4 (k : SchemeBranchSmoothCurveIntegralData) (h : ElimInrCondition L t) : Nonempty (FieldPointAbsoluteValueStrictData L t) := by
  obtain ⟨hc, π, hπ, -⟩ := (k.meanInProof h).maximalIdealEqLog ⟨⊥, inferInstance⟩
  obtain ⟨P⟩ := (@k.aevalEqAlgebraMap.ratFunc_8 L _ _ _ _ hc).nonempty
  exact ⟨(hπ P).choose⟩

theorem SchemeBranchSmoothCurveIntegralData.derivationIdentity (k : SchemeBranchSmoothCurveIntegralData) [h : IrreducibleSubmoduleCondition Ω F] : Nonempty (Frame Ω F) := by
  obtain ⟨x, hx, -⟩ := h.heightOneSpectrumEqAsIdeal
  obtain ⟨D, hD⟩ := k.aevalEqAlgebraMap.frameCondition Ω F x fun c hc => hx (hc ▸ isAlgebraic_algebraMap c)
  exact ⟨⟨x, D, hD⟩⟩

theorem SchemeBranchSmoothCurveIntegralData.scaleInProof (k : SchemeBranchSmoothCurveIntegralData) [IrreducibleSubmoduleCondition Ω F] (h : ElimInrCondition L t) {b : FieldPointAbsoluteValueStrictData L t} {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S}
    (hM : ValuationEtaleCoordinatesSlopePar b.1 M) : M.toValuationRedRedData.SchemeBranchSmoothCurveIntegralData b.1 :=
  k.heightInProof_4 L Ω F b.1 S M.toValuationRedRedData (k.scaleInProof_2 h b) hM.toValuationAlgebraMapInjRedData

theorem SchemeBranchSmoothCurveIntegralData.submoduleMembership_2 (k : SchemeBranchSmoothCurveIntegralData) [IrreducibleSubmoduleCondition Ω F] (h : ElimInrCondition L t) (X : Frame Ω F) {b : FieldPointAbsoluteValueStrictData L t} {S : FintFieldAlgRedData L}
    {M : EtaleCoordinates Ω F S} (hM : ValuationEtaleCoordinatesSlopePar b.1 M) : IdealMvPolynomialCutMoveData X b.1 M :=
  k.loc.fill L Ω F t h X b S M hM

theorem SchemeBranchSmoothCurveIntegralData.valuationIdentity_5 (k : SchemeBranchSmoothCurveIntegralData) [IrreducibleSubmoduleCondition Ω F] (h : ElimInrCondition L t) {b : FieldPointAbsoluteValueStrictData L t} {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S}
    (hM : ValuationEtaleCoordinatesSlopePar b.1 M) (β : S.endInProof) {a : F} (ha : a ≠ 0) : ∑ᶠ (x) (_ : M.Over x β), x.valuationIdentity a =
      M.idealInProof Ω β a + if β ∈ S.rangeBound then M.idealInProof Ω (S.topInProof β) a else 0 := by
  obtain ⟨c, hc⟩ := (k.scaleInProof h hM).scale β.1 a ha
  obtain ⟨c', hc'⟩ := (k.scaleInProof h hM).scale (S.topInProof β).1 a ha
  rw [hM.slope β a c c' hc hc', (k.scaleInProof h hM).qEqIdeal β a c hc, (k.scaleInProof h hM).qEqIdeal _ a c' hc']

theorem valuationSubringInProof_33 (b : Valuation Ω ℝ≥0) : ValuationConditionConjCondition b (⊤ : ValuationSubring F) := fun _ _ => trivial

theorem SignIdentityWittVectorCondition.mono {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S} {Φ Φ' : Finset F} (h : SignIdentityWittVectorCondition M Φ') (hΦ : Φ ⊆ Φ') : SignIdentityWittVectorCondition M Φ :=
  fun u hu => h u (hΦ hu)

theorem oneGt_9 (k : SchemeBranchSmoothCurveIntegralData) [IrreducibleSubmoduleCondition Ω F] {S : FintFieldAlgRedData L} (M : EtaleCoordinates Ω F S) : TopSizeFinModelData M fun _ => 1 := by
  have h : ∀ x : PlaceImpl Ω F, x.valuationIdentity (1 : F) = 0 := fun x => by simpa using k.aevalEqAlgebraMap.ratFunc Ω F x 1 one_ne_zero
  refine ⟨fun _ => one_ne_zero, fun β => ⟨fun x _ => Or.inr ?_, ?_, ?_⟩, fun _ _ _ => rfl, ?_⟩ <;> simp [h]

end Arithmetic.Parshin
