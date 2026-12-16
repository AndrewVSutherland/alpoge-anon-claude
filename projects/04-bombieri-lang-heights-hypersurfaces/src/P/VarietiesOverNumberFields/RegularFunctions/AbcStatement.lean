import P.VarietiesOverNumberFields.KaehlerDifferentials.HspanHprimHrank
import P.VarietiesOverNumberFields.ProjBasicOpens.ElimHidealResidueIso

namespace Arithmetic.V.SchemeSetting
open SchemeToBaseSpecToBaseData

theorem hspanInProof_3 : NumberFieldIdealSheafDataCondition_13 :=
  hspanInProof (hprimHrank existsPrimitiveElementOneNeZero chartFunctionFieldIsFractionRingOf
    smoothExistsIsStandardSmoothOf_2 finiteOfRankEqNatFinrank zeroLocusChart hcoefMvPolynomial_2 hspanIdealIdentity)
    smoothExistsIsStandardSmoothOf_2 isAffineOpenChart jacobsonSpaceIsLocallyClosed smoothOfRelativeDimensionExistsIs

theorem xNePoint : IsStrictNormalCrossingsDivisor idealSheafData_2 ∧
    (∀ i, toBaseDim.ChartAffineOpensCondition idealSheafData_2 0 (dimInProof_11 i)) ∧
    (∃ (g : ℕ) (d : toBaseDim.ModelMvPolynomialDualIsHomogeneous idealSheafData_2)
      (T : Fin toBaseDim.dim → Fin (toBaseDim.M + 1)), QuotOfSizeExteriorPowerCondition g d T dimInProof_11) ∧
    ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
      ∃ (P : toBaseDim.PointImpl (IntermediateField.adjoin ℚ {x})) (ξ : IntermediateField.adjoin ℚ {x}),
        (ξ : F) = x ∧ P.pt ∉ idealSheafData_2.support ∧ PresheafStalkCondition P toBaseDim.coord ![1, ξ] ∧
          PresheafStalkCondition P dimInProof_11 ![1, ξ] := by
  have chartImpl := isoProj
  have kerEqIdeal := hgermScheme (forallFinTwoPolynomial chartImpl)
  have sncImpl : IsStrictNormalCrossingsDivisor idealSheafData_2 := fun y =>
    ⟨affineOpensInProof_2 chartImpl y, elimHideal chartImpl kerEqIdeal y⟩
  obtain ⟨g, d, T, h⟩ := hspanInProof_3 ℚ toBaseDim idealSheafData_2 sncImpl _ dimInProof_11
  refine ⟨sncImpl, coordRegAt kerEqIdeal, ⟨g, d, T, h.1, h.2.1, h.2.2.2⟩, fun F _ _ x h₀ h₁ => ?_⟩
  obtain ⟨P, s, hs, hP⟩ := intermediateFieldAdjoin_17 chartImpl F x
  exact ⟨P, _, rfl, residueIso kerEqIdeal _ P s _ hs hP (fun h => h₀ (congrArg Subtype.val h))
    (fun h => h₁ (congrArg Subtype.val h)), coordKaehlerDifferential _ P s _ hs hP⟩

theorem abcStatement_6 (G : ℕ → ℕ) (h : ArithmeticSchemeSettingCondition_3 G) : AbcStatement.SharpInequalityAtCondition :=
  elimHidealResidueIso (existsNatGtBoundedDegree hspanInProof_3 G h)

end Arithmetic.V.SchemeSetting
