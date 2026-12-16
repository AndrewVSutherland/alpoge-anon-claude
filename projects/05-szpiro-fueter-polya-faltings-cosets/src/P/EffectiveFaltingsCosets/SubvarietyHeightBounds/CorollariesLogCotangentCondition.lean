module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.CorollariesLogCotangent
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.GroupConditionCondition

@[expose] public section

namespace Corollaries.LogCotangent

def CorollariesLogCotangentCondition_5 : Prop := CharZeroMvPolynomialCondition → ∀ A B, NumberFieldMvPolynomialCondition_22 A B →
  NumberFieldMvPolynomialCondition_110 (fun g => 3 * A (corollariesLogCotangent g)) fun g d => B (corollariesLogCotangent g) d + A (corollariesLogCotangent g) * corollariesLogCotangent g * d

def CorollariesLogCotangentCondition_7 : Prop := ∀ A B, NumberFieldMvPolynomialCondition_110 A B →
  NumberFieldMvPolynomialCondition_93 (fun g => A (corollariesLogCotangent g) * corollariesLogCotangent g ^ 4)
    fun g d => B (corollariesLogCotangent g) d + A (corollariesLogCotangent g) * corollariesLogCotangent g ^ 5 * d

end Corollaries.LogCotangent
