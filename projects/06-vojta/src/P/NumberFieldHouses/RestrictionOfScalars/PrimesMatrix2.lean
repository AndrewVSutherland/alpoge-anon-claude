import P.NumberFieldHouses.RestrictionOfScalars.PrimesMatrix3
import P.NumberFieldHouses.RestrictionOfScalars.PrimesMatrixCondition

namespace Arithmetic.AllDegreesForm

theorem primesMatrix_5 : NumberFieldBasisCondition_8 := fun _ _ _ _ _ _ h =>
  ⟨fun ℓ _ _ _ _ t X Y => h.primesMatrix ℓ t X Y, fun ℓ _ _ _ t t' S n httImpl hn => h.primesMatrix_3 ℓ t t' S n httImpl hn,
    fun ℓ y hy => h.primesMatrixCondition ℓ y hy⟩

end Arithmetic.AllDegreesForm
