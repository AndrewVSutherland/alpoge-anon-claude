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

variable {𝔽 : Type} [Field 𝔽] [Infinite 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}

theorem stepEqConst {k : ℕ} (D : Data M k) {a : ℝ} (ha : a ≤ -(D.sumR : ℝ)) : D.saturatedFiltration.step a = SaturatedFamily.const ⊤ := by
  show D.saturatedHull (D.sectionCoeffCountAt a) = SaturatedFamily.const ⊤
  have hc : ⌈a⌉ ≤ -(D.sumR : ℤ) := Int.ceil_le.2 (by exact_mod_cast ha)
  have hi : 2 * D.sumR < D.sectionCoeffCountAt a := by unfold Data.sectionCoeffCountAt; omega
  apply SaturatedFamily.ext
  funext e'
  rw [SaturatedFamily.constEqTop]
  exact D.topIdentity_5 hi e'

theorem stepEqConst_2 {k : ℕ} (D : Data M k) {a : ℝ} (ha : (D.sumR : ℝ) < a) : D.saturatedFiltration.step a = SaturatedFamily.const ⊥ := by
  show D.saturatedHull (D.sectionCoeffCountAt a) = SaturatedFamily.const ⊥
  have hc : (D.sumR : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  have hi : D.sectionCoeffCountAt a = 0 := by unfold Data.sectionCoeffCountAt; omega
  rw [hi]
  apply SaturatedFamily.ext
  funext e'
  rw [SaturatedFamily.constEqBot_2]
  exact D.botIdentity_3 e'

theorem oneBound_46 (hM : M.mass = 1) (𝔟 : SaturatedFamily M) : 𝔟.rank ≤ 1 := by
  rw [← 𝔟.tendstoNhdsUniqueEq (p := ((1 : ℚ), (0 : ℚ))) (by simp)]
  calc _ ≤ FiniteMassSubmoduleSystem.rank (⊤ : M.Sub Unit) := FiniteMassSubmoduleSystem.strictMono_rank.monotone le_top
    _ = 1 := by rw [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, hM]; simp

end ZeroFreeHalfPlane.Field
