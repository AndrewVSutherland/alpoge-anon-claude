module
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.ArithmeticAbelianHeightsCondition2
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.Matrix
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.CastToBlocks
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.IdxUnitAddTorus
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.LamBoundAlgebraMap

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private lemma mulEdivCancelLeftTwoNeZeroGt {u : Fin g → ℤ} (hu : ∀ i, 2 ∣ u i) :
    (fun i => ((u i : ℤ) : ℂ) / 2) = eqnInProof (fun i => u i / 2) := by
  ext i
  obtain ⟨k, hk⟩ := hu i
  simp only [eqnInProof, hk, Int.mul_ediv_cancel_left k two_ne_zero]
  push_cast
  ring

private lemma expIdentity_160 (τ : Matrix (Fin g) (Fin g) ℂ) (u v : Fin g → ℤ)
    (z : Fin g → ℂ) : expInProof_18 τ (eqnInProof u) (eqnInProof v) z = expInProof_18 τ 0 0 z := by
  have h1 := expIdentity_28 τ 0 (eqnInProof v) z u
  have h2 := expIdentity_30 τ 0 0 z v
  rw [zero_add] at h1 h2
  rw [h1, h2, zero_dotProduct, mul_zero, Complex.exp_zero, one_mul]

private lemma toBlocksDivisibility {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : ArithmeticAbelianHeightsCondition_3 2 γ) (i j : Fin g) : 2 ∣ γ.toBlocks₂₁ i j := by
  have := h (Sum.inr i) (Sum.inl j)
  simpa [toBlocks₂₁] using this

private lemma toBlocksDivisibility_2 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : ArithmeticAbelianHeightsCondition_3 2 γ) (i j : Fin g) : 2 ∣ γ.toBlocks₁₂ i j := by
  have := h (Sum.inl i) (Sum.inr j)
  simpa [toBlocks₁₂] using this

private lemma dvdTransDvd_2 {n m : ℕ} {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : ArithmeticAbelianHeightsCondition_3 (n * m) γ) : ArithmeticAbelianHeightsCondition_3 m γ := fun i j =>
  dvd_trans (by exact_mod_cast Dvd.intro_left n rfl) (h i j)

theorem sDistinct_3 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (h2 : ArithmeticAbelianHeightsCondition_3 2 γ) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelImpl τ) : ∃ s : ℂ, s ≠ 0 ∧ ExpMatrixCondition γ τ s := by
  obtain ⟨s, hs0, hs⟩ := expIdentity_34 castToBlocks_2
    haNe lamBoundAlgebraMap hγ hτ
  have hCD : ∀ i, 2 ∣ (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i := fun i => by
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum fun k _ => (toBlocksDivisibility h2 i k).mul_right _
  have hAB : ∀ i, 2 ∣ (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i := fun i => by
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum fun k _ => by
      simpa [transpose_apply] using (toBlocksDivisibility_2 h2 i k).mul_left (γ.toBlocks₁₁ i k)
  have e1 : (fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2) =
      eqnInProof (fun i => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i / 2) := mulEdivCancelLeftTwoNeZeroGt hCD
  have e2 : (fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2) =
      eqnInProof (fun i => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i / 2) := mulEdivCancelLeftTwoNeZeroGt hAB
  refine ⟨s, hs0, fun z => ?_⟩
  have hz := hs z
  rw [e1, e2, expIdentity_160] at hz
  exact hz

theorem hFHcong (hF : MatrixSymplecticGroupCondition_22) :
    MatrixSymplecticGroupCondition_20 := by
  intro g
  obtain ⟨K, hK, hF'⟩ := hF g
  refine ⟨2 * K, by omega, fun γ hγ hcong τ hτ z => ?_⟩
  have hK' : ArithmeticAbelianHeightsCondition_3 K γ := dvdTransDvd_2 hcong
  have h2 : ArithmeticAbelianHeightsCondition_3 2 γ := dvdTransDvd_2 (by rwa [mul_comm] at hcong)
  obtain ⟨s, -, hs⟩ := sDistinct_3 hγ h2 hτ
  have hsq := hF' γ hγ hK' τ hτ s hs
  set q := z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ * (matrixInProof_87 γ τ)⁻¹ᵀ) *ᵥ z with hq
  have hθ : expInProof_18 (matrixInProof_64 γ τ) 0 0 ((matrixInProof_87 γ τ)⁻¹ᵀ *ᵥ z) =
      s * expInProof_18 τ 0 0 z * exp (Real.pi * I * q) := by
    rw [← hs z, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hexpImpl : exp (2 * Real.pi * I * q) = exp (Real.pi * I * q) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hθ, ← hsq, hexpImpl]
  ring

theorem hVHcong : ArithmeticAbelianHeightsCondition_378 := by
  intro hC hV g
  obtain ⟨K, hK, hV'⟩ := hV g
  refine ⟨2 * K, by omega, fun γ hγ hcong τ hτ s hs => ?_⟩
  have hK' : ArithmeticAbelianHeightsCondition_3 K γ := dvdTransDvd_2 hcong
  have h2 : ArithmeticAbelianHeightsCondition_3 2 γ := dvdTransDvd_2 (by rwa [mul_comm] at hcong)
  obtain ⟨c, hc⟩ := hC g γ hγ h2
  obtain ⟨τ₀, isSymmInProof_32, s₀, hs₀, hSymplecticGroup_5⟩ := hV' γ hγ hK'
  have hdetImpl : (matrixInProof_87 γ τ₀).det ≠ 0 :=
    (castToBlocks_2 g γ hγ τ₀ isSymmInProof_32).1.ne_zero
  have hc₀ := hc τ₀ isSymmInProof_32 s₀ hs₀
  rw [hSymplecticGroup_5] at hc₀
  have hc1 : c = 1 := by
    have h0 : (c - 1) * (matrixInProof_87 γ τ₀).det = 0 := by linear_combination -hc₀
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hdetImpl)
  rw [hc τ hτ s hs, hc1, one_mul]

end Arithmetic.AbelianHeights

