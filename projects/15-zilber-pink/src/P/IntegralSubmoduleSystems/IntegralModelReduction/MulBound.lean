module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.OneBound
public import P.IntegralSubmoduleSystems.IntegralModelReduction.RBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction BinaryForms

variable {𝔽 : Type} [Field 𝔽] [Infinite 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}

theorem distLeOne (hM : M.mass = 1) {h : M.F} {dEqAdd R₀ k : ℕ} (hk : 1 ≤ k) (hh : IsIntegerStepWithin h dEqAdd)
    (hCardLeR : dEqAdd ≤ k * R₀) : dist (roundedTruncation (R₀ + 1) ((k : ℝ≥0)⁻¹ • h)) ((k : ℝ≥0)⁻¹ • h) ≤ 1 := by
  have hm : totalRank (M.Sub Unit) = 1 := by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact hM
  have hk0Impl : ((k : ℝ≥0)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast (show k ≠ 0 by omega))
  have hValueEqZero_15 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hMulIdentity_21 : (dEqAdd : ℝ) ≤ k * R₀ := by exact_mod_cast hCardLeR
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hSupIdentity : ((k : ℝ≥0)⁻¹ • h).truncate ((R₀ + 1 : ℕ) : ℝ≥0) = (k : ℝ≥0)⁻¹ • h := by
    apply L2Filtration.ext
    funext a
    rw [L2Filtration.stepIdentity]
    have hs : ((k : ℝ≥0)⁻¹ • h).step a = h.step (a * k) := by
      rw [L2Filtration.stepBoundInProof hk0Impl]
      congr 1
      simp [div_eq_mul_inv]
    split_ifs with h1 h2
    · rw [hs]
      refine (top_le_iff.1 ?_).symm
      rw [← hh.2.1]
      apply h.anti
      have : a ≤ -((R₀ : ℝ) + 1) := by have h1Impl := h1; push_cast at h1Impl; linarith
      nlinarith
    · rfl
    · rw [hs]
      refine (le_bot_iff.1 ?_).symm
      rw [← hh.2.2]
      apply h.anti
      have : ((R₀ : ℝ) + 1) < a := by have h2' := h2; push Not at h2'; push_cast at h2'; linarith
      nlinarith
  unfold roundedTruncation
  rw [hSupIdentity, dist_comm]
  refine (L2Filtration.distLeMul one_pos _).trans ?_
  rw [hm]
  simp

theorem sqrtSqValueNonnegEq (hM : M.mass = 1) {k : ℕ} (D : Data M k) {p p' : 𝔽 × 𝔽} (hp : p ≠ 0) (hp' : p' ≠ 0) :
    radius (D.saturatedFiltration.fiber p).shiftByNegFirstMoment = radius (D.saturatedFiltration.fiber p').shiftByNegFirstMoment := by
  have hm : totalRank (M.Sub Unit) = 1 := by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact hM
  have h1 := L2Filtration.powIdentity_3 hm (D.saturatedFiltration.fiber p)
  have h2 := L2Filtration.powIdentity_3 hm (D.saturatedFiltration.fiber p')
  rw [D.saturatedFiltration.oneMulSqrtSqEq hp, D.sumIdentity_3 hp] at h1
  rw [D.saturatedFiltration.oneMulSqrtSqEq hp', D.sumIdentity_3 hp'] at h2
  exact (pow_left_inj₀ (valueNonneg _) (valueNonneg _) two_ne_zero).1 (h1.trans h2.symm)

theorem rBoundLe (hM : M.mass = 1) {k : ℕ} (D : Data M k) {p : 𝔽 × 𝔽} (hp : p ≠ 0) :
    radius (D.saturatedFiltration.fiber p).shiftByNegFirstMoment ≤ D.sumR :=
  rBound_14 hM (D.onePointInfty hp)

theorem mulBoundInProof_11 {k : ℕ} (D : Data M k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) : D.sumR ≤ k * R₀ := by
  unfold Data.sumR
  calc ∑ v, D.R v ≤ ∑ _v : Fin k, R₀ := Finset.sum_le_sum fun v _ => hR v
    _ = k * R₀ := by simp

end ZeroFreeHalfPlane.Field
