module

public import P.BinaryFormInterpolation.InterpolationDegreeBounds.AbsAddLeGcongr

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.mvPolynomialInProof_54

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem natAbsLeMul (hM : M.mass = 1) {z : M.F} {intermediateFieldFrame : ℕ} (hz : IsIntegerStepWithin z intermediateFieldFrame) :
    radius (z.shift intermediateFieldFrame) ≤ ((2 * intermediateFieldFrame : ℕ) : ℝ) := by
  obtain ⟨hc, htop, hbot⟩ := hz
  have hR : (0 : ℝ) ≤ ((2 * intermediateFieldFrame : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : (z.shift intermediateFieldFrame).step (-((2 * intermediateFieldFrame : ℕ) : ℝ)) = ⊤ := by
    rw [L2Filtration.natAbsEqStep]
    refine top_le_iff.mp (htop ▸ z.anti ?_)
    push_cast
    linarith [(Nat.cast_nonneg intermediateFieldFrame : (0 : ℝ) ≤ intermediateFieldFrame)]
  have h2 : ∀ a > ((2 * intermediateFieldFrame : ℕ) : ℝ), (z.shift intermediateFieldFrame).step a = ⊥ := by
    intro a ha
    rw [L2Filtration.natAbsEqStep, hc]
    refine le_bot_iff.mp (hbot ▸ z.anti ?_)
    have : ((intermediateFieldFrame : ℤ) : ℝ) + 1 < a - intermediateFieldFrame + 1 := by push_cast at ha ⊢; linarith
    have hclImpl : (intermediateFieldFrame : ℤ) + 1 ≤ ⌈a - (intermediateFieldFrame : ℝ)⌉ := by
      rw [Int.le_ceil_iff]; push_cast at this ⊢; linarith
    exact_mod_cast hclImpl
  have hsq := L2Filtration.powBoundInProof_60 h1 h2
  rw [FiniteMassSubmoduleSystem.matrixEqRange, hM, mul_one] at hsq
  have hn : 0 ≤ radius (z.shift intermediateFieldFrame) := dist_nonneg
  nlinarith

theorem iccImageNonneg {intermediateFieldFrame b : ℕ} (B : ℕ → SaturatedFamily M) : 0 ≤ iccImage_2 intermediateFieldFrame b B := by
  unfold iccImage_2
  refine Finset.sum_nonneg fun i hi => ?_
  have hrk : 0 ≤ (B i).rank := by
    rw [← (B i).tendstoNhdsUniqueEq (p := ((1 : K), (0 : K))) (by simp)]
    exact FiniteMassSubmoduleSystem.valueNonneg_5 _
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have hw : 0 ≤ 2 * ((k * b : ℕ) : ℝ) * b - (b : ℝ) ^ 2 := by
    push_cast
    nlinarith [sq_nonneg (b : ℝ)]
  exact mul_nonneg hrk hw

end ArtinLSeries.NodeInterpolation.mvPolynomialInProof_54
