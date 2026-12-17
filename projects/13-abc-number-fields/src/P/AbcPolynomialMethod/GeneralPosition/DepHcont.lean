import P.AbcPolynomialMethod.GeneralPosition.ArithmeticAllDegreesFormCondition

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFrobeniusTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.WittCellGeometry ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure ResidueGaussianGeometry)

theorem depHcont : DepPrimeCondition_4 := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E P s hMulEqOne_2 hBSubsetO hp2 hDepPos_3 hcont hunif hok
  obtain ⟨d, c, logHeightLeFinrank⟩ := hBSubsetO p W n ζ ξ κ l dep E s hp2 hDepPos_3 hcont hunif
  obtain ⟨D, ⟨u, hu⟩, hmodImpl⟩ := (logHeightLeFinrank.and (hMulEqOne_2 p (elimInr dep) (fIff dep) W.M κ d.aMemIntermediateField P hok c)).exists
  obtain ⟨m, hm⟩ := hmodImpl u
  refine ⟨d, D, m, fun y hy x hx T hT d' a ha => ?_⟩
  refine hm x (aevalEqZero_3 dep T) _ hT (fun b => ?_) d' a ha
  exact hu y hy x hx (aevalEqZero_3 dep T) b
