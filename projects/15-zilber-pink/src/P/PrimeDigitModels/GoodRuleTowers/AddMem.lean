module
public import P.PrimeDigitModels.GoodRuleTowers.HGToNNReal
import P.PrimeDigitModels.GoodRuleTowers.ToFunInvFun
import P.PrimeDigitModels.GoodRuleTowers.SLeStep

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section
open MeasureTheory
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules
open _root_.ArithmeticProofFramework
open RadialMetricAction ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} {η l η' l' : ℝ} [W.IsDense]

theorem add_memInProof (h : ResidueGeometry.IsAdmissibleWindow p η l) (h' : ResidueGeometry.IsAdmissibleWindow p η' l') (sub : window η' l' ⊆ window η l)
    (L : GoodRuleTower D η l) (L' : GoodRuleTower D η' l') (j : ℕ) : Le (L'.G j) (L.G j) := by
  induction j with
  | zero => rw [L.zero, L'.zero]; exact fun _ _ _ => rfl
  | succ j ih =>
    exact AddEquivToEquivTheory.sLeStep h h' (L.good j) (L'.good j) ih sub (L.good _) (L.step j) (L'.step j)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules
