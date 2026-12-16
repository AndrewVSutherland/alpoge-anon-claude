import P.ArithmeticMiyaokaYau.SmoothCurveCharts.Chart5
noncomputable section
namespace Arithmetic.Parshin.SchemeSetting.reduceSpecIdentity
open CategoryTheory AlgebraicGeometry SmoothCurve

def IsDomainCharZeroCondition_3 : Prop := NumberFieldIsDedekindDomainCondition_4 fun {E A} _ _ _ _ C _ {𝒳} f i =>
  ∀ y, (f y).asIdeal = ⊥ → (f.stalkMap y).hom.FormallySmooth

theorem reduce (evalEqPow : CMFieldPropertiesCentreSmoothCurve_2) (hint : Integral) (hgen : IsDomainCharZeroCondition_3) : StalkMapFormallySmoothCondition := by
  intro E A _ _ _ _ _ _ C _ _ 𝒳 f i hm U δ hc y hy
  obtain ⟨hI, e, -, he, -, -, -⟩ := hint E A C 𝒳 f i hm
  have key := chartImpl evalEqPow C f e he U δ hc y hy
  exact ⟨key, fun h0 => key.mp (hgen E A C 𝒳 f i hm y h0)⟩

end Arithmetic.Parshin.SchemeSetting.reduceSpecIdentity
