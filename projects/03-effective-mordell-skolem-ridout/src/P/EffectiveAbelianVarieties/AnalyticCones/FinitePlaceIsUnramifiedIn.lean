import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.FinitePlaceIsUnramifiedIn

namespace AllData

open NumberField AlgebraicNumberSetting
variable {K : snocLast}
section
variable {R M M' Γ : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [Group Γ] {ρ : Representation R (DualCondition K) M} {ρ' : Representation R (DualCondition K) M'}
  {e : M →+ M' →+ Additive AlgebraicNumbersˣ} {i : Γ →* DualCondition K}
variable [NumberField K] [Finite M] {w : MatrixSubmoduleArithmeticAction K} {E : RankMatrixCondition w}

theorem finitePlaceIsUnramifiedIn {N : Subgroup (DualCondition K)} (ho : AlgebraicNumbersCondition_5 N) :
    {w : MatrixSubmoduleArithmeticAction K | ∃ g, ValuationCondition_2 w g ∧ g ∉ N}.Finite :=
  CardMvPolynomialCondition.finitePlaceIsUnramifiedIn ho

end

end AllData
