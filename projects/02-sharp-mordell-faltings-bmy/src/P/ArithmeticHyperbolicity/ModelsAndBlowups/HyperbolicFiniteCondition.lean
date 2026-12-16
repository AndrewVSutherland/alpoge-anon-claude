import P.ArithmeticHyperbolicity.ModelsAndBlowups.Dominates

open Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic

def ArithmeticHyperbolicCondition_17 : Prop := ModelIdealCondition_4 → ModelSchemeCondition_2

def SmoothModelCondition : Prop := ModelSchemeCondition → ModelSchemeCondition_2 → SmoothModelInProof

def ArithmeticHyperbolicCondition_43 : Prop := CharZeroHasTrdegCondition → CharZeroModelCondition_22

def ArithmeticHyperbolicCondition_29 : Prop := AlgebraicIndependentDominates → CharZeroModelCondition_4

def ArithmeticHyperbolicCondition_41 : Prop := PolynomialMvPolynomialCondition → MvPolynomialPolynomialCondition_2

def ArithmeticHyperbolicCondition_23 : Prop := IsDomainFiniteTypeCondition_3 → MvPolynomialPolynomialCondition_3

def SubmonoidConditionCondition_3 : Prop := DepLamAllDepData → PolynomialMvPolynomialCondition → SubmonoidCondition_3 → MvPolynomialDerivationCondition → MvPolynomialPolynomialCondition_2 →
    ModelPairCondition

def ArithmeticHyperbolicCondition_16 : Prop := MvPolynomialPolynomialCondition_2 → ConeMvPolynomialCondition → ModelPairCondition_2

def AbcRelativeFixedDegreeCondition : Prop := MvPolynomialPolynomialCondition_3 → PrimeCharPCondition

def ArithmeticHyperbolicCondition_30 : Prop := CharZeroModelCondition_22 → CharZeroModelCondition_9 → CharZeroModelCondition_4 → ModelPairCondition →
    ModelPairCondition_2 → PrimeCharPCondition → ConePtsCondition → PolynomialMvPolynomialCondition_9 → ModelConeCondition

def SmoothModelBirationalCondition_2 : Prop := ModelFunctionFieldCondition → SmoothModelInProof → ModelHasTrdegCondition → BirationalImpl → ConeSpaceCondition →
    ModelConeCondition → HasTrdegFunctionFieldCondition

def SmoothModelBirationalCondition : Prop := ModelFunctionFieldCondition → SmoothModelInProof → ModelHasTrdegCondition → BirationalImpl → ConeSpaceCondition_4 →
    ModelConeCondition → ModelMvPolynomialCondition

def HyperbolicFiniteCondition : Prop := BombieriLang → ProjectivizationInfiniteCondition → HasTrdegFunctionFieldCondition → HyperbolicFinite

end Arithmetic.Hyperbolic
