module
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

namespace Arithmetic.MatrixConditionSubmonoidSingleData



def FractionRingCarrier_2 (A : Type) [CommRing A] : Type := FractionRing A

variable (k A : Type) [CommRing k] [CommRing A] [IsDomain A] [Algebra k A]

noncomputable instance : Field (FractionRingCarrier_2 A) := inferInstanceAs (Field (FractionRing A))

noncomputable instance : Algebra A (FractionRingCarrier_2 A) := inferInstanceAs (Algebra A (FractionRing A))

instance : IsFractionRing A (FractionRingCarrier_2 A) := inferInstanceAs (IsFractionRing A (FractionRing A))

noncomputable abbrev FractionRingCarrier_2.algebraMapToAlgebra_6 : Algebra k (FractionRingCarrier_2 A) :=
  ((algebraMap A (FractionRingCarrier_2 A)).comp (algebraMap k A)).toAlgebra

end Arithmetic.MatrixConditionSubmonoidSingleData
