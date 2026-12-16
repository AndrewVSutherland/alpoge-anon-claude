module
public import P.SerreUniformityBounds.WeilRepresentationForms.ArithmeticVariantsCondition3

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries Real Matrix UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace HTypeEtaNeZeroTheory

variable {p : ℕ} [Fact p.Prime]

theorem prodIdentity_187 (x : Fin 3 → ZMod p) :
    ∏ i, zModStdAddChar_4 (1 * 1 * x i ^ 2) = zModStdAddChar_4 (x ⬝ᵥ x) := by
  unfold zModStdAddChar_4
  rw [Fin.prod_univ_three, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  simp only [dotProduct, Fin.sum_univ_three]
  ring

theorem zModEqMul_6 (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (hρ : SubringZModCondition ρ)
    (φ : (Fin 3 → ZMod p) → ℂ) (x : Fin 3 → ZMod p) :
    zMod_13 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.T) φ x =
      zModStdAddChar_4 (x ⬝ᵥ x) * φ x := by
  set g := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.T
  have h10Impl : g 1 0 = 0 := by
    change (Int.castRingHom (ZMod p)).mapMatrix (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0
    simp [ModularGroup.coe_T]
  have h00Impl : g 0 0 = 1 := by
    change (Int.castRingHom (ZMod p)).mapMatrix (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1
    simp [ModularGroup.coe_T]
  have h01Impl : g 0 1 = 1 := by
    change (Int.castRingHom (ZMod p)).mapMatrix (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 1
    simp [ModularGroup.coe_T]
  obtain ⟨c, hc, rankOneInProof_2⟩ := hρ.2.2.2 g h10Impl
  have hc1 : c = 1 := hc h00Impl
  have hentry : ∀ a b, ρ g a b = if b = a then zModStdAddChar_4 (1 * 1 * a ^ 2) else 0 := by
    intro a b
    rw [rankOneInProof_2, hc1, h00Impl, h01Impl, one_mul, one_mul]
  unfold zMod_13
  rw [Finset.sum_eq_single x]
  · simp only [hentry, ite_true]
    rw [prodIdentity_187]
  · intro y _ hy
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
      by_contra h
      exact hy (funext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hentry, hi]), zero_mul]
  · simp

end HTypeEtaNeZeroTheory

theorem hTypeDual : ArithmeticVariantsCondition_86 := by
  intro hT hS cardCondition_61 hTypeInProof_28 hTypeInProof_22 p n s k _ κ ρ hp hType signThresholdEffective_3 hρ
  refine ⟨?_, cardCondition_61 p n s k κ hp hType signThresholdEffective_3⟩
  obtain ⟨C, hC⟩ := hS p n s k κ ρ hp hType signThresholdEffective_3 hρ
  have fieldRangeInProof_4 := hTypeInProof_22 p k ρ (fun x τ => dualInProof κ s τ x) C ?_ ?_ ?_
  · intro γ τ x
    exact fieldRangeInProof_4 γ x τ
  · obtain ⟨x, τ, hx⟩ := hTypeInProof_28 p n κ hp hType.1 signThresholdEffective_3
    refine ⟨x, τ, ?_⟩
    exact mul_ne_zero hx (pow_ne_zero _ (ModularForm.eta_ne_zero τ.2))
  · intro x τ
    rw [hT p n s k κ hp hType signThresholdEffective_3 τ x, HTypeEtaNeZeroTheory.zModEqMul_6 ρ hρ]
  · intro x τ
    exact hC τ x

end Arithmetic.Variants.ModularFormHeights
