import P.AbcPolynomialMethod.ArtinHasseExponentials.ArithmeticCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.WittCellGeometry ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.E.ConstantFamily
open FiniteMassSubmoduleSystem

namespace DepDepConditionCondition_5
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem subDepLeMax (depInProof_146 : DepDepConditionCondition_8) (depInProof_144 : DepDepConditionCondition_2) (depInProof_143 : DepDepConditionCondition_3) (S : SubringGenEvalCanData dep) (hS : S.P.ε ≤ 1)
    {C₀ : ℝ} {t : elimInr dep → ℕ} (ht : S.GeneralPositionImpl t C₀) {Z : S.Ω.Sub Unit}
    {b : Submodule (intermediateFieldAlgebraicClosure S.p) (DualSubmoduleDepCarrier S.p dep (intermediateFieldAlgebraicClosure S.p) S.P.N)} (pair : ExpAlgebraMapCondition S Z b) :
    (S.X.idealMvPowerSeries S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧
      RealValuedLattice.rankDistance (S.existsAlgebraicIndepOnInjective t Z) (S.subDep t b) ≤ max (maxInProof_22 (subgroupEquivEval dep) C₀) (maxInProof_37 (subgroupEquivEval dep) C₀) * S.P.ε * S.X.analyticAtInProof S.P := by
  rcases pair with ⟨y, T, Y, θ, hT, hY, rfl, rfl⟩ | pair
  · exact ⟨⟨le_sup_right, sup_le inf_le_left S.interSubsetLeftEventuallyLELe⟩,
      (depInProof_146 dep C₀ S hS t ht y T Y θ hT hY).trans (analyticAtBound_2 S (le_max_left _ _))⟩
  · exact subDepLeMax_2 depInProof_144 depInProof_143 dep C₀ S hS t ht Z b pair

end DepDepConditionCondition_5

theorem depMax_3 : ComparisonConstantDiagonalCondition_2 := by
  intro depInProof_141 depInProof_146 depInProof_144 depInProof_143 depInProof_140 encardBound_21 ι _ _ dep S hS α Z b x y hx hy
  have hD : maxInProof_15 (subgroupEquivEval dep) = 6 * max (max (max (maxInProof_22 (subgroupEquivEval dep) (coeffEqF (subgroupEquivEval dep))) (maxInProof_37 (subgroupEquivEval dep) (coeffEqF (subgroupEquivEval dep))))
      (maxInProof_28 (subgroupEquivEval dep) (coeffEqF (subgroupEquivEval dep)))) (maxInProof_30 (subgroupEquivEval dep) (coeffEqF (subgroupEquivEval dep))) := rfl
  show _ ≤ maxInProof_15 (subgroupEquivEval dep) * (subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y) * S.P.ε * S.X.analyticAtInProof S.P
  rw [hD]
  set C := max (max (max (maxInProof_22 (subgroupEquivEval dep) (coeffEqF (subgroupEquivEval dep))) (maxInProof_37 (subgroupEquivEval dep) (coeffEqF (subgroupEquivEval dep))))
      (maxInProof_28 (subgroupEquivEval dep) (coeffEqF (subgroupEquivEval dep)))) (maxInProof_30 (subgroupEquivEval dep) (coeffEqF (subgroupEquivEval dep)))
  obtain ⟨t, ht⟩ := depInProof_141 dep S hS
  have encodeBound : ∀ a, ExpAlgebraMapCondition S (Z a) (b a) → (S.X.idealMvPowerSeries S.P ≤ Z a ∧ Z a ≤ S.X.M S.P) ∧
      RealValuedLattice.rankDistance (S.existsAlgebraicIndepOnInjective t (Z a)) (S.subDep t (b a)) ≤ C * S.P.ε * S.X.analyticAtInProof S.P := fun a pa =>
    have isOpenMemTarget := DepDepConditionCondition_5.subDepLeMax depInProof_146 depInProof_144 depInProof_143 S hS ht pa
    ⟨isOpenMemTarget.1, isOpenMemTarget.2.trans (analyticAtBound_2 S (le_max_of_le_left (le_max_of_le_left le_rfl)))⟩
  have addBound_58 : ∀ Z', S.X.idealMvPowerSeries S.P ≤ Z' → Z' ≤ S.X.M S.P →
      |rank (S.existsAlgebraicIndepOnInjective t Z') - (rank Z' - rank (S.X.idealMvPowerSeries S.P))| ≤ C * S.P.ε * S.X.analyticAtInProof S.P := fun Z' low high =>
    (depInProof_140 dep _ S hS t ht Z' low high).trans (analyticAtBound_2 S (le_max_of_le_left (le_max_right _ _)))
  have mass := (encardBound_21 dep _ S hS t ht).trans (analyticAtBound_2 S (le_max_right _ _) : _ ≤ C * S.P.ε * S.X.analyticAtInProof S.P)
  have uniformMordellCountSharpEqRoot := relEval (f := S.existsAlgebraicIndepOnInjective t) (b := fun a => S.subDep t (b a)) (fun Z _ => S.liftInfMatrixDepEq t Z) addBound_58
    (hx.mono fun a => encodeBound a) (hy.mono fun a => encodeBound a)
  have finrankDim_2 := analyticAtFinrank_2 S t (x.eval b) (y.eval b) mass
  have err : 0 ≤ C * S.P.ε * S.X.analyticAtInProof S.P := (abs_nonneg _).trans finrankDim_2
  have size : (1 : ℝ) ≤ subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y := by exact_mod_cast (oneBound_17 x).trans (Nat.le_add_right ..)
  rw [S.relEqEval] at uniformMordellCountSharpEqRoot
  calc _ ≤ _ := abs_sub_le _ (finrankInProof (x.eval b) (y.eval b) * rank (S.oneLeValuation t)) _
    _ ≤ 5 * (subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y) * (C * S.P.ε * S.X.analyticAtInProof S.P) + (subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y) * (C * S.P.ε * S.X.analyticAtInProof S.P) :=
      add_le_add uniformMordellCountSharpEqRoot (finrankDim_2.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring

end Arithmetic.AllDegreesForm
