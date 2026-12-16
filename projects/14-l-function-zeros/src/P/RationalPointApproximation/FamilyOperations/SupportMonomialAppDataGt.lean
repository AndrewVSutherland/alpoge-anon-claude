module

public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SumIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.PairwiseActTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem supportMonomialAppDataGt {k : ℕ} (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1)
    (hap : Pairwise fun v v' => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0 ≠ 0) (g : mixedRenamingGroup)
    (y : Fin k → w.A.M.F) (R : ℕ) (hy : ∀ v, BinaryForms.IsIntegerStepWithin (y v) R) (hgy : ∀ v, BinaryForms.IsIntegerStepWithin (g • y v) R)
    {p : ℚ × ℚ} (hp : p ≠ 0) :
    (supportMonomialData existsIsUnitFactorial hdetImpl hap (fun v => g • y v) R hgy).saturatedFiltration.fiber p = g • (supportMonomialData existsIsUnitFactorial hdetImpl hap y R hy).saturatedFiltration.fiber p := by
  exact BinaryForms.appData (w.A.act.hom g) (w.A.rank_act g Unit) (supportMonomialData existsIsUnitFactorial hdetImpl hap y R hy)
    (supportMonomialData existsIsUnitFactorial hdetImpl hap (fun v => g • y v) R hgy) rfl (fun v => rfl) p

end ArtinLSeries.PairwiseActTheory
