import P.NumberFieldHouses.GaussianGeometryEstimates.PrimesIntegralIdentityCondition
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RelIdentity

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.ConvIndexTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace SubValuationConditionCondition
variable {A : SubmoduleMaskElimMaskData}

theorem comapMatrixEq (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.grpOver ℓ (S ⊓ S') = A.B.grpOver ℓ S ⊓ A.B.grpOver ℓ S' := by
  have h1 : intMatrixCast A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  simpa only [h1, SubmoduleSystem.Sub.comapIffValuation_4] using A.B.grpOverIdentity ℓ 1 S S'

theorem matrixEqRel_2 (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.relGrpOver ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.directSum S') =
      (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ (S ⊔ S')) (A.B.grpOver ℓ S ⊔ A.B.grpOver ℓ S') := by
  have : intMatrixCast A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp [intMatrixCast]
  rw [NumberFieldPrimesPlaceDegData.relGrpOver, this, A.B.subInProof_17, SubmoduleSystem.Sub.directSumSubmodulesIdentity, SubmoduleSystem.Sub.directSumSubmodulesIdentity]
  simp only [SubmoduleSystem.Sub.matrixEqS]

theorem relGt_8 {S S' : A.M.Sub Unit} (h : A.SubGenBotBotMemCases S) (h' : A.SubGenBotBotMemCases S') :
    PrimesENNRealCondition fun ℓ => (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ (S ⊔ S')) (A.B.grpOver ℓ S ⊔ A.B.grpOver ℓ S') := by
  simp only [← matrixEqRel_2]
  exact A.dg.summable _ _ (SubmoduleSystem.GeneratedBy.directSumSubmodules h h')

theorem indexEqZero (S : A.M.Sub Unit) (ℓ : Nat.Primes) : (cutOutInWeightGt S).index ℓ = 0 :=
  (A.natDegreeNeEval_2 ℓ).T.rel_eq_zero_of_le le_rfl

theorem valuationCondition_12 {S : A.M.Sub Unit} (h : A.SubGenBotBotMemCases S) : (cutOutInWeightGt S).ValuationCondition :=
  ⟨h, fun _ => le_rfl, PrimesENNRealCondition.aevalIff.mono fun ℓ => (indexEqZero S ℓ).le⟩

variable {a b : InrInlCondition_3 A}

theorem indexIdentity_11 (ha : a.ValuationCondition) (hb : b.ValuationCondition) (ℓ : Nat.Primes) :
    (a ⊔ b).index ℓ + (a ⊓ b).index ℓ =
      a.index ℓ + b.index ℓ + (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ (a.1 ⊔ b.1)) (A.B.grpOver ℓ a.1 ⊔ A.B.grpOver ℓ b.1) := by
  have hle : A.B.grpOver ℓ a.1 ⊔ A.B.grpOver ℓ b.1 ≤ A.B.grpOver ℓ (a.1 ⊔ b.1) := (A.B.grpOver ℓ).mono.le_map_sup _ _
  simp only [InrInlCondition_3.index, Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf, Pi.sup_apply, Pi.inf_apply]
  rw [comapMatrixEq, (A.natDegreeNeEval_2 ℓ).T.rel_add (sup_le_sup (ha.le ℓ) (hb.le ℓ)) hle, add_assoc,
    ← (A.natDegreeNeEval_2 ℓ).T.relIdentity_5 (ha.le ℓ) (hb.le ℓ), add_comm]

theorem ValuationCondition.submoduleEqTop (ha : a.ValuationCondition) (hb : b.ValuationCondition) : (a ⊔ b).ValuationCondition where
  word := SubmoduleSystem.GeneratedBy.sup ha.word hb.word
  le ℓ := (sup_le_sup (ha.le ℓ) (hb.le ℓ)).trans ((A.B.grpOver ℓ).mono.le_map_sup _ _)
  fin := ((ha.fin.add hb.fin).add (relGt_8 ha.word hb.word)).mono fun ℓ =>
    le_self_add.trans (indexIdentity_11 ha hb ℓ).le

theorem ValuationCondition.degreeOfLeN (ha : a.ValuationCondition) (hb : b.ValuationCondition) : (a ⊓ b).ValuationCondition where
  word := SubmoduleSystem.GeneratedBy.inf ha.word hb.word
  le ℓ := (inf_le_inf (ha.le ℓ) (hb.le ℓ)).trans (comapMatrixEq ℓ _ _).ge
  fin := ((ha.fin.add hb.fin).add (relGt_8 ha.word hb.word)).mono fun ℓ =>
    le_add_self.trans (indexIdentity_11 ha hb ℓ).le

theorem indexIdentity_6 (ha : a.ValuationCondition) (hb : b.ValuationCondition) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    ∑' ℓ, w ℓ * ((a ⊔ b).index ℓ).toReal + ∑' ℓ, w ℓ * ((a ⊓ b).index ℓ).toReal =
      ∑' ℓ, w ℓ * (a.index ℓ).toReal + ∑' ℓ, w ℓ * (b.index ℓ).toReal + ∑' ℓ, w ℓ * A.B.relGrpOver_2 ℓ a.1 b.1 := by
  have hs := relGt_8 ha.word hb.word
  have hsup := ValuationCondition.submoduleEqTop ha hb
  have hinf := ValuationCondition.degreeOfLeN ha hb
  rw [← (hsup.fin.summableGtToReal hw).tsum_add (hinf.fin.summableGtToReal hw),
    ← (ha.fin.summableGtToReal hw).tsum_add (hb.fin.summableGtToReal hw)]
  refine Eq.trans (tsum_congr fun ℓ => ?_)
    (((ha.fin.summableGtToReal hw).add (hb.fin.summableGtToReal hw)).tsum_add (hs.summableGtToReal hw))
  rw [← mul_add, ← ENNReal.toReal_add (hsup.fin.comapAtTop ℓ) (hinf.fin.comapAtTop ℓ),
    indexIdentity_11 ha hb, ENNReal.toReal_add ((ha.fin.add hb.fin).comapAtTop ℓ) (hs.comapAtTop ℓ),
    ENNReal.toReal_add (ha.fin.comapAtTop ℓ) (hb.fin.comapAtTop ℓ), mul_add, mul_add]
  rfl

end SubValuationConditionCondition

open SubValuationConditionCondition in
theorem valuationConditionValuation : SubValuationConditionCondition := fun _ =>
  ⟨fun _ h => valuationCondition_12 h, fun _ _ ha hb =>
    ⟨ValuationCondition.submoduleEqTop ha hb, ValuationCondition.degreeOfLeN ha hb, fun _ _ hw => indexIdentity_6 ha hb hw⟩⟩

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.ConvIndexTheory
