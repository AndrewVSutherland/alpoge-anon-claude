module
public import P.VarietiesOverNumberFields.RegularFunctions.ArithmeticCondition
public import P.VarietiesOverNumberFields.RegularFunctions.LocalRing
public import P.VarietiesOverNumberFields.PlacesAndVarieties.NumberFieldLeBound

@[expose] public section

namespace Arithmetic.CompleteVarieties
open Variety

theorem adjoinInductionMem : ArithmeticCondition_175 := by
  intro hL k _ _ V ι t f hf
  induction hf using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact fun N => ⟨N, fun F _ _ _ P w hreg hb => ⟨hreg j, hb j⟩⟩
  | algebraMap c =>
    intro N
    obtain ⟨N', hN'⟩ := ArithmeticCondition_175.numberFieldLeBound k c
    exact ⟨N', fun F _ _ _ P w _ _ => ⟨regAtAlgebraMap _ c, P.schemeIdentity c ▸ hN' F w⟩⟩
  | add x y _ _ hx hy =>
    intro N
    obtain ⟨N₁, h₁⟩ := hx N
    obtain ⟨N₂, h₂⟩ := hy N
    refine ⟨2 * (N₁ * N₂), fun F _ _ _ P w hreg hb => ?_⟩
    obtain ⟨r₁, b₁⟩ := h₁ F P w hreg hb
    obtain ⟨r₂, b₂⟩ := h₂ F P w hreg hb
    obtain ⟨-, -, -, -, haddImpl⟩ := (hL F).1 w (P.value x) (P.value y)
    obtain ⟨h2, hWithTopIdentity_3, -, -⟩ := (hL F).2.1 w 2 (N₁ * N₂)
    obtain ⟨hCoeffIdentity_21, hHNInProof_11, -, -⟩ := (hL F).2.1 w N₁ N₂
    have hCoeffIdentity_54 := ((hL F).2.1 w N₂ 1).1
    refine ⟨(localRingImpl P.pt).add_mem r₁ r₂, ?_⟩
    rw [P.valueIdentity_2 r₁ r₂, hWithTopIdentity_3, hHNInProof_11]
    refine haddImpl.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans h2))
    exact max_le (b₁.trans (le_mul_of_one_le_right (zero_le_one.trans hCoeffIdentity_21) hCoeffIdentity_54))
      (b₂.trans (le_mul_of_one_le_left (zero_le_one.trans hCoeffIdentity_54) hCoeffIdentity_21))
  | mul x y _ _ hx hy =>
    intro N
    obtain ⟨N₁, h₁⟩ := hx N
    obtain ⟨N₂, h₂⟩ := hy N
    refine ⟨N₁ * N₂, fun F _ _ _ P w hreg hb => ?_⟩
    obtain ⟨r₁, b₁⟩ := h₁ F P w hreg hb
    obtain ⟨r₂, b₂⟩ := h₂ F P w hreg hb
    obtain ⟨hmul, -, hnn, -, -⟩ := (hL F).1 w (P.value x) (P.value y)
    obtain ⟨-, hHNInProof_11, -, -⟩ := (hL F).2.1 w N₁ N₂
    have hCoeffIdentity_21 := ((hL F).2.1 w N₁ 1).1
    refine ⟨(localRingImpl P.pt).mul_mem r₁ r₂, ?_⟩
    rw [P.mulDistinct r₁ r₂, hmul, hHNInProof_11]
    exact mul_le_mul b₁ b₂ ((hL F).1 w (P.value y) 0).2.2.1 (zero_le_one.trans hCoeffIdentity_21)

end Arithmetic.CompleteVarieties
