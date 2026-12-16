module

public import P.IntegralSubmoduleSystems.IntegralModelReduction.OneBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction BinaryForms

theorem lowPowBoundLe {𝔽 : Type} [Field 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽} (hM : M.mass = 1) {z : M.F} {R : ℕ}
    (h : IsIntegerStepWithin z R) : radius z ≤ R := by
  have hsq := h.powEqFinrank
  set g : ℝ → ℝ := fun a => FiniteMassSubmoduleSystem.rank (z.step a) with hg
  have hanti : ∀ a b : ℝ, a ≤ b → g b ≤ g a := fun a b hab =>
    FiniteMassSubmoduleSystem.strictMono_rank.monotone (z.anti hab)
  have hS : ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * FiniteMassSubmoduleSystem.rank (z.step (R - i)) ≤ 0 := by
    have hrefl := Finset.sum_range_reflect
      (fun i : ℕ => (2 * (R - i : ℝ) - 1) * FiniteMassSubmoduleSystem.rank (z.step (R - i))) (2 * R)
    have h2 : 2 * ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * FiniteMassSubmoduleSystem.rank (z.step (R - i)) =
        ∑ i ∈ Finset.range (2 * R), ((2 * (R - i : ℝ) - 1) * FiniteMassSubmoduleSystem.rank (z.step (R - i)) +
          (2 * (R - ((2 * R - 1 - i : ℕ) : ℝ)) - 1) * FiniteMassSubmoduleSystem.rank (z.step (R - ((2 * R - 1 - i : ℕ) : ℝ)))) := by
      rw [Finset.sum_add_distrib, hrefl]; ring
    have htermImpl : ∀ i ∈ Finset.range (2 * R), ((2 * (R - i : ℝ) - 1) * FiniteMassSubmoduleSystem.rank (z.step (R - i)) +
          (2 * (R - ((2 * R - 1 - i : ℕ) : ℝ)) - 1) * FiniteMassSubmoduleSystem.rank (z.step (R - ((2 * R - 1 - i : ℕ) : ℝ)))) ≤ 0 := by
      intro i hi
      have hi' : i < 2 * R := Finset.mem_range.1 hi
      have hc : (((2 * R - 1 - i : ℕ)) : ℝ) = 2 * R - 1 - i := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [hc]
      have key : ∀ a b : ℝ, (a - b) * (g a - g b) ≤ 0 := by
        intro a b
        rcases le_total a b with hab | hab
        · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hanti a b hab])
        · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hanti b a hab])
      have := key (R - i) (R - (2 * R - 1 - i))
      simp only [hg] at this
      nlinarith [this]
    linarith [Finset.sum_nonpos htermImpl]
  rw [hM, mul_one] at hsq
  have h0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  nlinarith [valueNonneg z, sq_nonneg (radius z - R), sq_nonneg (radius z + R)]

theorem rBound_14 {𝔽 : Type} [Field 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽} (hM : M.mass = 1) {z : M.F} {R : ℕ}
    (h : IsIntegerStepWithin z R) : radius z.shiftByNegFirstMoment ≤ R :=
  (L2Filtration.rBound_2 (by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact hM) z).trans (lowPowBoundLe hM h)

end ZeroFreeHalfPlane.Field
