module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.BoxMap
public import P.ResidueBoxProfiles.RationalPointProperty.Chart
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

theorem gcdCondition : GcdCondition onePointZMod_3 (0, 1) := by
  unfold GcdCondition onePointZMod_3
  decide

theorem hrUnfold {q q' : ℕ} [NeZero q] [NeZero q'] {h : ℝ} (hh : 0 < h) (hr : 1 ≤ r) (R₀ : ℕ)
    (Y : FamImpl w (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => q)) {S' : ℝ}
    (hS : Real.log (∏ _x : SubringOrderExponentTestData Φ β r, (q : ℝ)) ≤ S') :
    distLeAdd (famBox_3 h q' R₀ Y) S' 2 (2 / (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r)) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hρ : (0 : ℝ) < (artinLSeriesCutOutInWeight β r : ℝ) + 2 * r := by positivity
  have ht : 0 < artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r := by
    unfold artinLSeriesCutOutInWeight_3 artinLSeriesCutOutInWeight_2
    push_cast
    positivity
  have hValueNeZero_21 : ∀ v : Fin 3, distLeAdd (setoidInProof (some (onePointZMod_3 v)) q' Y) S' 2 0 := by
    intro v
    have h1 := ShiftedCoefficientFamilies.evalIdentity_53 (q' := fun _ : SubringOrderExponentTestData Φ β r => q') (some (onePointZMod_3 v)) (2 * r : ℝ≥0)
      (FamImpl.smul (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) Y) hS
    have h2 := FamilyOperations.smulInProof ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹) h1
    unfold setoidInProof
    convert h2 using 1
    · unfold artinLSeriesCutOutInWeight_2
      push_cast
      field_simp
    · simp
  have hc := FamilyOperations.hXSub injectiveInProof_13 gcdCondition (by norm_num)
    (t := Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r)) (by simpa using ht) R₀ hValueNeZero_21
  unfold famBox_3
  convert hc using 1
  rw [Real.coe_toNNReal _ ht.le]
  ring

end ArtinLSeries.CutOutInWeightImpl
