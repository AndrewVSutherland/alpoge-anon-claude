import P.MumfordTateHeights.EffectiveLieBounds.FinrankSubalgebra
import P.MumfordTateHeights.EffectiveLieBounds.WithReducibleToR
import P.MumfordTateHeights.EffectiveLieBounds.ExtTUCondition
import P.MumfordTateHeights.EffectiveLieBounds.AddGtTrue
import P.MumfordTateHeights.EffectiveLieBounds.ExistsValuationSubringMatrix
import P.MumfordTateHeights.EffectiveLieBounds.ProdIdentityPolyConst
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.EffectiveLieBounds
open SiegelModularVarieties OptimalSubvarieties.ThetaGaloisOrbits OptimalSubvarieties.ThetaValueBounds
theorem extTUCondition_2 (E : Ext) (h0 : submoduleField) (h1 : PolynomialMonicCondition) (grpOverEqSpan : OnePointCenterInvariantCondition) (nz : MatrixIntermediateFieldCondition_7) : ElimCardContainsSpecialLinear := hPowIdentity_8.extSubmoduleField nz E h0 h1 grpOverEqSpan (cardFactorial_13 E.fr.hL1Impl)
theorem prodIdentityExtTUCondition (E : Ext) (modelInProof_5 : LieSubmoduleSubmoduleCondition_4) (hCardBound_3 : LieCondition) (g2 : TUCondition) (h0 : submoduleField) (h1 : PolynomialMonicCondition) (grpOverEqSpan : OnePointCenterInvariantCondition) (nz : MatrixIntermediateFieldCondition_7) : ElimCardContainsSpecialLinear_2 :=
  have morSubalgebraEndGt := prodIdentity_33 E hCardBound_3 intermediateFieldTsumMulTsumOf lowOneApply
  extTUCondition E g2 h0 (extInProof_106 E hCardBound_3 (extInProof_103 existsValuationSubringMatrix E)) (extMatrixCondition E finrankSubalgebra (cardFactorial_13 E.fr.hL1Impl) (extInProof_104 existsValuationSubringMatrix E) (hPowIdentity_8.elimCard_8 E)) morSubalgebraEndGt
    (extInProof_79 modelInProof_5 hCardBound_3 E cardSubring morSubalgebraEndGt) (hPowIdentity_8.hqnImpl E h0 h1 grpOverEqSpan) (ProjectivizationRepTheory.submoduleExt_7 E h0 h1 finrankSubalgebra morSubalgebraEndGt (extTUCondition_2 E h0 h1 grpOverEqSpan nz))
    (insFib E modelInProof_5 hCardBound_3 lowOneApply morSubalgebraEndGt)
theorem rBoundContainsSpecialLinear_2 (E : Ext) (h0 : submoduleField) (wt : kroneckerMapTraceEnd) (zilberPinkHeightsIdentity : NumberFieldValuationSubringCondition_2) (hCardBound_3 : LieCondition) (rc : ContainsSpecialLinearValuation) (fractionRingAlgebraMap : ContainsSpecialLinearNumberField_2) (d1 : ContainsSpecialLinearSubCondition_2) (d2 : ElimCardContainsSpecialLinear_2)
    {j : ℕ} (hj : j ≤ 55) (lw : ∀ g M, MixedSiegelBounds.subringInProof 8 g M → Lw g M)
    (evalEqFderiv : ∀ g M, MixedSiegelBounds.subringInProof 8 g M → ∀ r R, MixedSiegelBounds.repEqTop g r M R → ContainsSpecialLinearCharZero_6 g r M (SiegelOptimalBounds.E j R)) : MixedSiegelBounds.SubringSubCondition_5 := by
  intro g M lv r R finiteTypeEqSpec
  have hM : M ≤ R := (SiegelOptimalBounds.rBound 95 M).trans finiteTypeEqSpec.1
  have hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R := le_trans (Nat.le_add_left _ g) ((SiegelOptimalBounds.rBound 8 _).trans ((Nat.self_le_factorial _).trans
    ((Nat.le_of_dvd lv.1 lv.2).trans hM)))
  have hg : g ≤ R := (Nat.le_add_right g r).trans finiteTypeEqSpec.2
  have la : ∀ a ≤ g, MixedSiegelBounds.subringInProof 8 a M := fun a ha =>
    ⟨lv.1, (Nat.factorial_dvd_factorial (SiegelOptimalBounds.stepIffWIdentityLe 8 (Nat.add_le_add_right ha _))).trans lv.2⟩
  obtain ⟨c, toAffinePoint, h⟩ := addGtTrue E h0 wt zilberPinkHeightsIdentity hCardBound_3 rc fractionRingAlgebraMap d1 d2 (hR.E 55) (SiegelOptimalBounds.cardLeMinpoly _ ((Nat.le_add_left r g).trans finiteTypeEqSpec.2))
    (SiegelOptimalBounds.cardLeMinpoly _ hM) g (SiegelOptimalBounds.cardLeMinpoly _ hg) fun a ha => ⟨lw a M (la a ha), fun m n R₀ x y => evalEqFderiv a M (la a ha) r R
      ⟨finiteTypeEqSpec.1, (Nat.add_le_add_right ha r).trans finiteTypeEqSpec.2⟩ m n R₀ x ((SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe hj R).trans y)⟩
  rw [SiegelOptimalBounds.addIdentity_3] at toAffinePoint h
  have b : SiegelOptimalBounds.iteratedTower (198 * (g + 1)) (SiegelOptimalBounds.E (71 + 55) R) ≤ SiegelOptimalBounds.E 128 R := by
    have := SiegelOptimalBounds.isHomogeneousEqMatrix (n := 2 * (g + 1)) (hR.E 126) (SiegelOptimalBounds.polynomialIdentity_2 (k := 125) hR (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12)))
    rwa [SiegelOptimalBounds.addIdentity_3, ← mul_assoc] at this
  refine ⟨c, SiegelOptimalBounds.up (toAffinePoint.trans b), fun A A2 R' l1 l2Impl 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  obtain ⟨B, addBound_13, h⟩ := h A A2
  obtain ⟨r1, r2⟩ := h 𝔲 T T' k y y' hu hT hT'
  refine ⟨r1.imp_left fun w => prodLeProdPowLePowLeftLe w (fun _ x => ⟨x, trivial⟩) le_rfl,
    r2.imp (fun w => prodLeProdPowLePowLeftLe w (fun _ x => ⟨x.1, trivial, x.2⟩) le_rfl) fun w => subInProof_107 w (addBound_13.trans ?_)⟩
  have x1 := b.trans (SiegelOptimalBounds.stepIffWIdentityLe 128 l1)
  have x2Impl := Nat.ceil_le.2 l2Impl
  have := SiegelOptimalBounds.stepIffWIdentityLe 31 (SiegelOptimalBounds.polynomialIdentity_2 (k := 128) (hR.mono l1) ((SiegelOptimalBounds.Le.subInProof_2 x1).add (SiegelOptimalBounds.Le.succPos x2Impl)))
  rw [SiegelOptimalBounds.addIdentity_3] at this
  exact SiegelOptimalBounds.up this
end OptimalSubvarieties.EffectiveLieBounds
