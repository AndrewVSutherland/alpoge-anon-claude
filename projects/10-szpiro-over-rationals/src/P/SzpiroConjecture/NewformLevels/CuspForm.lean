module
public import P.SzpiroConjecture.NewformLevels.CorollariesCondition

@[expose] public section

namespace Corollaries

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma isCusp {M : ℕ} (hM : 1 ≤ M) {Γ : Subgroup SL(2, ℤ)}
    {c : OnePoint ℝ} (hc : IsCusp c Γ) : IsCusp c (Gamma0 M) := by
  have : NeZero M := ⟨by omega⟩
  have hSLImpl : IsCusp c 𝒮ℒ := hc.mono (by
    rintro _ ⟨g, -, rfl⟩
    exact ⟨g, rfl⟩)
  exact hSLImpl.of_isFiniteRelIndex

private noncomputable def cuspFormInProof_2 {M N : ℕ} (hM : 1 ≤ M)
    (f : CuspForm (Gamma0 M) 2)
    (hinv : ∀ γ ∈ Gamma0 N, (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f) : CuspForm (Gamma0 N) 2 where
  toFun := f
  slash_action_eq' := by
    rintro _ ⟨g, hg, rfl⟩
    have h := hinv g hg
    rw [ModularForm.SL_slash] at h
    exact h
  holo' := f.holo'
  zero_at_cusps' hc := f.zero_at_cusps' (isCusp hM hc)

theorem cuspFormInProof : CuspFormCondition_4 := by
  intro M N f a hM _ hf hinv
  exact ⟨cuspFormInProof_2 hM f hinv, hf⟩

end Corollaries
