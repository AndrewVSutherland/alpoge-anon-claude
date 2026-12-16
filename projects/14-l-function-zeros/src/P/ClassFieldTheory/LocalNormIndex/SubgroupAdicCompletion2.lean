import Mathlib
import P.ClassFieldTheory.LocalNormIndex.ArithmeticAction

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

namespace LocalImpl

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

def withZeroMultiplicative_2 (j : ℤ) : WithZero (Multiplicative ℤ) :=
  ((Multiplicative.ofAdd (-j) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))

noncomputable def weierstrassPIdentity (α : M) (j : ℤ) : AddSubgroup (v.adicCompletion K ⊗[K] M) :=
  AddSubgroup.closure {x | ∃ (c : v.adicCompletion K) (τ : Gal(M/K)), Valued.v c ≤ withZeroMultiplicative_2 j ∧
    x = c ⊗ₜ[K] τ α}

noncomputable def subgroupAdicCompletion (α : M) (j : ℤ) : Subgroup (v.adicCompletion K ⊗[K] M)ˣ :=
  Subgroup.closure {u | (u : v.adicCompletion K ⊗[K] M) - 1 ∈ weierstrassPIdentity K M v α j}

noncomputable def subgroupAdicCompletion_2 [FiniteDimensional K M] : Subgroup (v.adicCompletion K)ˣ :=
  Subgroup.closure {x | ∃ u : (v.adicCompletion K ⊗[K] M)ˣ,
    algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) x =
      idealEqLog K M (v.adicCompletion K) u}

end LocalImpl

end NormIndex

end ArtinReciprocity

end DeductionImpl
