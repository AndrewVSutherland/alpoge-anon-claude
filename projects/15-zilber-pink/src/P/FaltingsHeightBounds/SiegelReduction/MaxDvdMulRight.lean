module
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition3

public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix

private theorem matrixIdentity_143 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixInProof_70 (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) τ = τ := by
  have h11Impl : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    rw [← fromBlocks_one, toBlocks_fromBlocks₁₁]
  have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    rw [← fromBlocks_one, toBlocks_fromBlocks₁₂]
  have h21 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    rw [← fromBlocks_one, toBlocks_fromBlocks₂₁]
  have memComplSingletonIff_2 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    rw [← fromBlocks_one, toBlocks_fromBlocks₂₂]
  simp [matrixInProof_70, matrixInProof_98, matrixInProof_79, h11Impl, h12, h21, memComplSingletonIff_2]

private theorem symplecticGroupEqOne {g : ℕ} (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (((⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ)⁻¹ : symplecticGroup (Fin g) ℤ) :
      Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) * γ = 1 := by
  exact congrArg Subtype.val (inv_mul_cancel (⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ))

theorem maxDvdMulRight : ArithmeticAbelianHeightsCondition_88 := by
  intro hact hred hjacImpl htrImpl g
  obtain ⟨c, hc, hτ⟩ := hred g
  obtain ⟨M₁, hM₁⟩ := hjacImpl g c hc
  refine ⟨2 * max M₁ 1, by positivity, ?_⟩
  intro M hM hdvd τ tendstoAtTop_25
  have h2 : 2 ∣ M := (dvd_mul_right 2 _).trans hdvd
  have hle : M₁ ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    have := le_max_left M₁ 1
    omega
  obtain ⟨γ, hγ, hr⟩ := hτ τ tendstoAtTop_25
  obtain ⟨-, hs, hcomp⟩ := hact g γ hγ τ tendstoAtTop_25
  obtain ⟨f, hf⟩ := hM₁ M hle _ hs hr
  set γ' : symplecticGroup (Fin g) ℤ :=
    (⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ)⁻¹ with hγ'
  have htrans := htrImpl g M h2 γ'.1 γ'.2 _ hs ⟨f, hf⟩
  rwa [← hcomp γ'.1 γ'.2, hγ', symplecticGroupEqOne, matrixIdentity_143] at htrans

end Arithmetic.AbelianHeights
