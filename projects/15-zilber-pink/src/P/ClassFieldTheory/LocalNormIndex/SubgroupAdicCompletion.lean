import Mathlib
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

namespace LocalImpl

open scoped TensorProduct

open NumberField

variable (K : Type) [Field K] [NumberField K]

noncomputable def subgroupAdicCompletion_3 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (k : ℕ) : Subgroup (v.adicCompletion K)ˣ :=
  Subgroup.closure {u | Valued.v (u : v.adicCompletion K) = 1 ∧
    Valued.v ((u : v.adicCompletion K) - 1) ≤
      ((Multiplicative.ofAdd (-(k : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))}

end LocalImpl

end NormIndex

end ArtinReciprocity

end DeductionImpl
