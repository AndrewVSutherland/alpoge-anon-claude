module

public import P.Framework.SubmoduleSystems.MeasuredSystems.SizeBound

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.UltrafilterLeNhdsLimTheory
universe u
open SubmoduleSystem
variable {R : Type} [CommRing R] {I : Type} {M : I → SubmoduleSystem.{u} R} {ι : Type} [Fintype ι]

theorem subForallCongrGt (S : ∀ i, (M i).Sub Unit) : productSubmodulesSub (fun i => (S i).pow ι) = (productSubmodulesSub S).pow ι := by
  apply Subtype.ext
  ext x
  rw [iffSubmoduleMemIInf_2]
  simp only [Sub.pow, Submodule.mem_iInf, Submodule.mem_comap]
  constructor
  · intro h j
    exact iffSubmoduleMemIInf_2.2 fun i => h i j
  · intro h i j
    exact iffSubmoduleMemIInf_2.1 (h j) i

end ArithmeticProofFramework.UltrafilterLeNhdsLimTheory
