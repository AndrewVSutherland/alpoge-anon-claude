import P.ArithmeticHyperbolicity.HyperbolicCones.Hyperbolic
import P.BombieriLangHeights.SearchProcedures.IsAdmissible

noncomputable section

namespace Arithmetic.LogarithmicHeights

open MvPolynomial V.SchemeSetting V.EffectiveForm HeightTransfer

def ToLinearMapSmulEqZModAddRightData : Prop := ∃ (g : ℕ) (Y : Site 1), Y.n = 1 ∧ Data (M := 1) g ![X 0 * X 1 * (X 1 - X 0)] (fun _ => 3) ![] ∧
  Y.CardNatAbsCondition g ∧ aeval Y.x (X 0 * X 1 * (X 1 - X 0) : MvPolynomial (Fin 2) ℤ) ≠ 0 ∧
  LogIsLogGeneralTypeCondition Y ![X 0 * X 1 * (X 1 - X 0)] 3 ∧ ∀ (F : Type) [Field F] (t : F), Specialises Y.x ![1, t]

def LiftEtaleCoordinatesCondition_2 : Prop := SearchHeights.NumberFieldDimCondition → ToLinearMapSmulEqZModAddRightData

end Arithmetic.LogarithmicHeights
