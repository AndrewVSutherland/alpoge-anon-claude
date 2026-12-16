import P.IntegralShimuraModels.EtaleCompletions.AlgebraicNumbers2

set_option autoImplicit false
namespace PureShimura.IntegralAffineCharts
def CoprimeIsAlgebraicCondition : Prop := ElimInrCondition_3 fun p V {_ R} _ _ => ∀ (R' : Type) [CommRing R'] (ι : R →+* R'), affineHeightIdeal p ι → ∃ (q : ℕ) (ω : R'), q.Coprime p ∧ ω ^ q = 1 ∧
  ∀ x x' : R' →+* V, x' ω = x ω → ∀ a, IsAlgebraic ℤ a → x' a = x a
end PureShimura.IntegralAffineCharts
