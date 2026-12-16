import P.AbcPolynomialMethod.ExplicitFieldCounting.BirationalData
import P.AbcPolynomialMethod.ExplicitFieldCounting.CoreCondition

section

namespace ExplicitBounds.CountingFieldsBounds.TowerConstants
open Arithmetic Arithmetic.V Arithmetic.V.PadicNormVectorTheory _root_.AbcStatement Arithmetic.Variants.ExplicitInequalities.Torsion CountingFieldsBounds.IsAlgClosedCharZeroCondition_6

def fiveExponentialsConstant (d g : ℕ) : ℕ := tower 5 (2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6)

def CountsFiveExponentials : Prop := UnramifiedOutsideWith fiveExponentialsConstant ∧
  DiscriminantMultiplicityWith fiveExponentialsConstant ∧ NearlyLinearWith fiveExponentialsConstant ∧ MalleUpperWith fiveExponentialsConstant ∧
      ClassGroupTorsionWith fun d l g => fiveExponentialsConstant ((d + 1) * l) g

def towerInProof_9 (n c g : ℕ) : ℕ := tower 4 (10 ^ 7 * (2 ^ (n + 4) ^ 4 * (c + g + 1)) ^ 6)

def TowerCondition_11 : Prop :=
  ExplicitBoundsExpCondition → MvPolynomialCardCondition_44 → MvPolynomialFactorialCondition_2 → MvPolynomialCardCondition_53 →
      IsAlgClosedCharZeroCondition_6.ExpCardCondition_4 towerInProof_9

def TowerFiveExponentialsConstant : Prop := (∀ d g, arithmeticVariants_10 (IsAlgClosedCharZeroCondition_6.coreInProof_37 IsAlgClosedCharZeroCondition_6.explicitBoundsCountingFieldsBounds
    towerInProof_9) d g ≤
  fiveExponentialsConstant d g) ∧ ∀ d l g, rangeInProof_29 fiveExponentialsConstant d l g ≤ fiveExponentialsConstant ((d + 1) * l) g

end ExplicitBounds.CountingFieldsBounds.TowerConstants
