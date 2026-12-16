import Mathlib
import P.MumfordTateHeights.ThetaFunctions.RepeatWithReducible
set_option autoImplicit false

namespace ThetaFunctions
open Matrix

private lemma subringIdentityIdentity_24 {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (a b : ι → ℤ) :
    subringIdentity E (toSubmoduleInProof a) (toSubmoduleInProof b) = ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) := by
  simp [subringIdentity, toSubmoduleInProof, dotProduct, mulVec, Matrix.map_apply]

private lemma dualFinrankIdentity {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (L : AddSubgroup (ι → ℤ))
    (hL : ∀ a ∈ L, ∃ b : ι → ℤ, a = 2 • b) (a : ι → ℤ) : Dual E L (finrankIdentity 2 a) := by
  intro b hb
  obtain ⟨b', rfl⟩ := hL b hb
  refine ⟨a ⬝ᵥ E *ᵥ b', ?_⟩
  rw [← subringIdentityIdentity_24]
  have h1 : finrankIdentity 2 a = (1 / 2 : ℝ) • toSubmoduleInProof a := by
    ext i; simp [finrankIdentity, toSubmoduleInProof]; ring
  have h2 : toSubmoduleInProof (2 • b') = (2 : ℝ) • toSubmoduleInProof b' := by
    ext i; simp [toSubmoduleInProof]
  rw [h1, h2]
  simp only [subringIdentity, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]
  ring

theorem submoduleMatrix_102 : submoduleMatrix_10 → C2Impl → logHeightDistinct → matrixLeSubmodule → ContainsSpecialLinearCardCondition_39 := by
  intro hA1 submoduleMatrix_8 submoduleMatrix_21 submoduleMatrix_28 ι _ _ R₀ hR hκ
  obtain ⟨c, b1Impl, hc⟩ := repeatWithReducible (Fintype.card ι) R₀ hR hκ
  refine ⟨c, SiegelOptimalBounds.up b1Impl, ?_⟩
  clear b1Impl hκ hR
  intro E J θ k _ η L N' ω W hθ hdom hN' hNlt hPowEqPowLePowRight_3 hω hValueNeZero_18 hMem_20 hW
  have hzvImpl : toSubmoduleInProof ω ≠ 0 := by
    intro h
    apply hValueNeZero_18
    funext i
    simpa [toSubmoduleInProof] using congrFun h i
  have hs : 0 < detIdentity E J (toSubmoduleInProof ω) := hθ.mNePolynomial.pos _ hzvImpl
  obtain ⟨M, hM, hineq, hbound⟩ :=
    hc (Module.finrank ℚ k) η (detIdentity E J (toSubmoduleInProof ω)) hdom.nonneg hs
  have hDepPos_3 : ∀ y : Fin (2 * M ^ Fintype.card ι + 1) → ι → ℝ, (∀ i, Dual E L (y i)) →
      ∃ ξ : Fin (2 * M ^ Fintype.card ι + 1) → ℂ, ξ ≠ 0 ∧
        ∀ x ∈ W, ∑ i, ξ i * subringInProof_7 E (y i) θ x = 0 := by
    intro y hy
    exact submoduleMatrix_21 ι E J _ (fun i => subringInProof_7 E (y i) θ) L N' ω W hN' hNlt
      (fun i => (hA1 ι E J).2.1 (y i) θ hθ.differentiableAtGtTop) hW
      (submoduleMatrix_8 ι E J θ k η L N' M ω y hθ hdom hN' hNlt hω hValueNeZero_18 hMem_20 hM hy hineq)
  obtain ⟨a, ha⟩ := hdom.ne
  obtain ⟨δ, hValueNonneg, hδr, hδ⟩ :=
    submoduleMatrix_28 ι E θ L W _ hθ.mNePolynomial.equivPerm_3 ⟨finrankIdentity 2 a, dualFinrankIdentity E L hPowEqPowLePowRight_3 a, ha⟩ hDepPos_3
  refine ⟨δ, hValueNonneg, ?_, hδ⟩
  have hle : δ ≤ 2 * M ^ Fintype.card ι := by omega
  calc (δ : ℝ) ≤ ((2 * M ^ Fintype.card ι : ℕ) : ℝ) := by exact_mod_cast hle
    _ = 2 * (M : ℝ) ^ Fintype.card ι := by push_cast; ring
    _ ≤ _ := hbound

end ThetaFunctions

