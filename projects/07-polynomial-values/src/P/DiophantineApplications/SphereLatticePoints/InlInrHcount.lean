module

public import P.DiophantineApplications.SphereLatticePoints.LiftCardConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.MFourierUnitAddTorusTheory

namespace CardConditionIccConditionCondition

theorem addBound_513 {ε : ℝ} (hε : 0 < ε) : (1 / ((⌈1 / ε⌉₊ : ℕ) + 1) : ℝ) ≤ ε := by
  have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have hpos : (0 : ℝ) < (⌈1 / ε⌉₊ : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hpos]
  rw [div_le_iff₀ hε] at h1
  nlinarith

end CardConditionIccConditionCondition

open CardConditionIccConditionCondition in
theorem inlInrHcount : CardConditionIccConditionCondition := by
  intro K hK ε hε N hN s c
  have inlInr : 0 < N := hN
  have hcountImpl := hK ⌈1 / ε⌉₊ N inlInr s c
    ((Fintype.piFinset fun _ : Fin 4 => Finset.Icc (N : ℤ) (2 * N)).filter
      fun x => ∑ i, x i = s ∧ ∑ i, x i ^ 3 = c) (by
    intro x hx
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
    exact ⟨fun i => Finset.mem_Icc.mp (hx.1 i), hx.2⟩)
  refine hcountImpl.trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (addBound_513 hε)

end Arithmetic.IntegerPointCounting.MFourierUnitAddTorusTheory
