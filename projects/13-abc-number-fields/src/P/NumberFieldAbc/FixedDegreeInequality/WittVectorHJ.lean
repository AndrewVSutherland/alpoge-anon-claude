import P.AbcPolynomialMethod.WittCoordinatePolynomials.AvoidsCenters
import P.NumberFieldHouses.IdealNormBounds.HTFinsumNonneg

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.RationalPointInProof
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.Core
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
def WittVectorCoeffCondition : Prop := ∀ {ι : Type} (c : ℕ) (Dv : WittVector p (MatrixCoeffCarrier K n ι)), 0 < n →
    Dv.coeff 0 ≠ 0 →
  (∀ j < n, Dv.coeff j ∈ submoduleDep p _ K 1 (c * (p : ℝ) ^ (j + 1) / p ^ n)) →
  ∀ E : WittVector p (FractionRing (MatrixCoeffCarrier K n ι)), WittVector.map (algebraMap _ _) Dv * E = 1 →
      ∀ j < n,
    ∃ B ∈ submoduleDep p (fun _ : ι => n) K 1 (n * c * (p : ℝ) ^ (j + 1) / p ^ n),
      algebraMap _ _ (Dv.coeff 0 ^ (n * p ^ j)) * E.coeff j = algebraMap _ _ B
end

end Arithmetic.WittVectorMethod.RationalPointInProof

end

end

section

noncomputable section
namespace Arithmetic
open modularFormCard

theorem FinDecDepRulesData.ValuationConditionConjCondition.mono {T : FinDecDepRulesData} {J₀ Q J₁ Q₁ : ℕ} (h : T.ValuationConditionConjCondition J₀ Q) (hJImpl : J₀ ≤ J₁)
    (hQ : Q ≤ Q₁) :
    T.ValuationConditionConjCondition J₁ Q₁ := by
  intro J hJ' y hy
  refine h J (le_trans (Nat.cast_le.2 hJImpl) hJ') y
      ⟨hy.zero, hy.adm, fun v hvImpl l => le_trans ?_ (hy.small v hvImpl l), hy.wt, hy.mvPolynomialIffValuation⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (Real.log_nonneg (le_max_left _ _))

end Arithmetic

end

end
