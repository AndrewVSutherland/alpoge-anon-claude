module
public import P.EllipticGaloisImages.WeilRepresentationForms.DerivEval
public import P.EllipticGaloisImages.ModularPolynomials.HasSumIdentity

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups Manifold

private lemma mDiff_2 : MDiff modularFormDiscriminant :=
  ((ModularFormClass.holo ModularForm.E₄).pow 3).div
    (ModularFormClass.holo CuspForm.discriminant) ModularForm.discriminant_ne_zero

theorem existsModularFormMDiff :
    ∃ a : ℕ → ℤ, a 0 = 1 ∧ MDiffHasSumCondition 1 1 modularFormDiscriminant (fun k => (a k : ℂ)) := by
  obtain ⟨c, hc0, -, hc⟩ := ModularForm.hasSumIdentity
  refine ⟨c, hc0, mDiff_2, fun τ => ?_⟩
  simpa [modularFormDiscriminant, ModularForm.discriminantInProof_2] using hc τ

end Corollaries
