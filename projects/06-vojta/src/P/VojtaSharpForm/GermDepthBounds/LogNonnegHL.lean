module
public import P.VojtaSharpForm.GermDepthBounds.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm

namespace GermSizeCondition_2

private theorem sizeBound_23 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' := by
  unfold size
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem logNonneg_104 {X : ℕ} (hX : 2 ≤ X) : 0 ≤ Real.log X :=
  Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))

private theorem mulBoundInProof_405 {n N : ℕ} {t : ℝ} (h : n ≤ N) (ht : 0 ≤ t) :
    (n : ℝ) * t ≤ (N : ℝ) * t :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) ht

private theorem arithmeticInProof_80 {ι : Type} {k k' Q : ℕ} {J : ℝ} {H : MvPolynomial ι ℤ} (hk : k ≤ k')
    (h : Arithmetic.CharZeroCondition k Q J H) : Arithmetic.CharZeroCondition k' Q J H :=
  ⟨h.1.trans hk, h.2⟩

end GermSizeCondition_2

open GermSizeCondition_2 in
theorem logNonnegHL : GermSizeCondition_2 := by
  intro F _ 𝒢 a X L L' J hD
  obtain ⟨_, _, _, hX, m, hm, hH⟩ := hD
  have differentiableOnEqExp := logNonneg_104 hX
  refine ⟨?_, fun a₁ L₁ L₁' hs ha hL hL' ↦ ⟨hs, ha, hL, hX, m, ?_, ?_⟩⟩
  · exact (mulBoundInProof_405 (Nat.pow_le_pow_left (by omega) _) differentiableOnEqExp).trans hm
  · exact (mulBoundInProof_405 (Nat.pow_le_pow_right (by omega) (sizeBound_23 hL')) differentiableOnEqExp).trans hm
  · exact fun H hNeInProof toNatInProof_17 ↦ hH H hNeInProof (arithmeticInProof_80 (sizeBound_23 hL') toNatInProof_17)

end Arithmetic.V.SharpForm
