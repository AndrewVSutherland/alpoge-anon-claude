import P.EffectiveAbelianVarieties.EtaleCoordinates.FoundationsLemmas
import P.EffectiveAbelianVarieties.EtaleCoordinates.AlgSmulPointsData
import P.EffectiveAbelianVarieties.EtaleCoordinates.ProductMapOfId
import P.EffectiveAbelianVarieties.EtaleCoordinates.RangeIdentity
import P.EffectiveAbelianVarieties.EtaleCoordinates.MvPolynomialEqAeval
import P.EffectiveAbelianVarieties.EtaleCoordinates.EtaleCoordinates
import P.EffectiveAbelianVarieties.ComplexUniformization.OpensScheme

namespace AllData

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain AlgebraicNumberSetting
variable {K F : snocLast}

def OpensDimCondition_2 : Prop :=
  ∀ (K : snocLast) (X : OverSpecGrpGaloisData K) (U : X.X.left.Opens) (t : Fin (dim X) → Γ(X.X.left, U))
    (σ τ : K →+* ℂ) (u : (Fin (dim X) → ℂ) →+ Pt X σ), OpensSurjSurjectiveData t u →
    ∃ v : (Fin (dim X) → ℂ) →+ Pt X τ, OpensSurjSurjectiveData t v

end AllData
