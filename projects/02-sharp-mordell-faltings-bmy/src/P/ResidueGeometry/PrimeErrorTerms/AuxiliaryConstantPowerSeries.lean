import P.ResidueGeometry.PrimeErrorTerms.AnalyticAt
import P.AbcPolynomialMethod.AllDegreesAbc.DerivativeConstant

noncomputable section
namespace Arithmetic.E
open ArithmeticProofFramework

def AuxiliaryConstantCondition : Prop := ∀ n m : ℕ, n ≤ m → submoduleInProof_72 2000 n ≤ auxiliaryConstant m

def AuxiliaryConstantPowerSeries : Prop := ∀ {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A), d.NumberFieldAlgebraMapCondition 2000 →
  ∀ (n m : ℕ) (J : ℝ), n ≤ m → (auxiliaryConstant m : ℝ) ≤ J →
    ∃ W : PairMemDomUpperData d n, W.J = J ∧ W.c₀ = 2000 ∧ W.b = rootsInProof_2 2000 n ∧ W.C = maxInProof_13 2000 n ∧ W ∈ {W : PairMemDomUpperData d n | powerSeries ≤ W.t}

theorem leTransInProof_6 (hW : SubmoduleMaxCondition) (hF : AuxiliaryConstantCondition) : AuxiliaryConstantPowerSeries := by
  intro A d hd n m J hnm hJImpl
  refine hW d 2000 2000 hd (by norm_num) n J ?_
  exact le_trans (by exact_mod_cast hF n m hnm) hJImpl

end Arithmetic.E
