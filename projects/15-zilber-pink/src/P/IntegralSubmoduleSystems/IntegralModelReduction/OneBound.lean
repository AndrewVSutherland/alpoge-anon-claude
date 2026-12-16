module

public import P.IntegralSubmoduleSystems.IntegralModelReduction.SumLeValuationIdentity2
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.StepConst
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.RBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction BinaryForms

theorem stepBoundMulIdentityEq {L : Type*} [CompleteRankLattice L] {t : ℝ≥0} (ht : t ≠ 0) (x : L2Filtration L) : (t • x).shiftByNegFirstMoment = t • x.shiftByNegFirstMoment := by
  apply L2Filtration.ext
  funext a
  simp only [L2Filtration.shiftByNegFirstMoment, L2Filtration.natAbsEqStep, L2Filtration.stepBoundInProof ht, L2Filtration.mulIdentity_2]
  congr 1
  field_simp

variable {A : ArithmeticGaussianGeometry}

theorem distLeOne {h : A.M.F} {dEqAdd R₀ k : ℕ} (hk : 1 ≤ k) (hh : IsIntegerStepWithin h dEqAdd) (hCardLeR : dEqAdd ≤ k * R₀) :
    dist (roundedTruncation (R₀ + 1) ((k : ℝ≥0)⁻¹ • h)) ((k : ℝ≥0)⁻¹ • h) ≤ 1 := by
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
      have : ((R₀ : ℝ) + 1) < a := by have h2' := h2; push_neg at h2'; push_cast at h2'; linarith
      nlinarith
  unfold roundedTruncation
  rw [hSupIdentity, dist_comm]
  refine (L2Filtration.distLeMul one_pos _).trans ?_
  rw [ResidueGeometry.subEqOne A]
  simp

theorem sqrtSqValueNonnegEq {k : ℕ} (D : Data A.M k) {p p' : ℚ × ℚ} (hp : p ≠ 0) (hp' : p' ≠ 0) :
    radius (D.saturatedFiltration.fiber p).shiftByNegFirstMoment = radius (D.saturatedFiltration.fiber p').shiftByNegFirstMoment := by
  have hm : totalRank (A.M.Sub Unit) = 1 := ResidueGeometry.subEqOne A
  have h1 := L2Filtration.powIdentity_3 hm (D.saturatedFiltration.fiber p)
  have h2 := L2Filtration.powIdentity_3 hm (D.saturatedFiltration.fiber p')
  rw [D.saturatedFiltration.oneMulSqrtSqEq hp, D.sumIdentity_3 hp] at h1
  rw [D.saturatedFiltration.oneMulSqrtSqEq hp', D.sumIdentity_3 hp'] at h2
  exact (pow_left_inj₀ (valueNonneg _) (valueNonneg _) two_ne_zero).1 (h1.trans h2.symm)

theorem rBoundLe {k : ℕ} (D : Data A.M k) {p : ℚ × ℚ} (hp : p ≠ 0) : radius (D.saturatedFiltration.fiber p).shiftByNegFirstMoment ≤ D.sumR :=
  IsCoprimePadicValIntTheory.rBound_2 (D.onePointInfty hp)

theorem mulBoundInProof_11 {k : ℕ} (D : Data A.M k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) : D.sumR ≤ k * R₀ := by
  unfold Data.sumR
  calc ∑ v, D.R v ≤ ∑ _v : Fin k, R₀ := Finset.sum_le_sum fun v _ => hR v
    _ = k * R₀ := by simp

theorem stepEqConst {k : ℕ} (D : Data A.M k) {a : ℝ} (ha : a ≤ -(D.sumR : ℝ)) : D.saturatedFiltration.step a = SaturatedFamily.const ⊤ := by
  show D.saturatedHull (D.sectionCoeffCountAt a) = SaturatedFamily.const ⊤
  have hc : ⌈a⌉ ≤ -(D.sumR : ℤ) := Int.ceil_le.2 (by exact_mod_cast ha)
  have hi : 2 * D.sumR < D.sectionCoeffCountAt a := by unfold Data.sectionCoeffCountAt; omega
  apply SaturatedFamily.ext
  funext e'
  rw [SaturatedFamily.constEqTop]
  exact D.topIdentity_5 hi e'

theorem stepEqConst_2 {k : ℕ} (D : Data A.M k) {a : ℝ} (ha : (D.sumR : ℝ) < a) : D.saturatedFiltration.step a = SaturatedFamily.const ⊥ := by
  show D.saturatedHull (D.sectionCoeffCountAt a) = SaturatedFamily.const ⊥
  have hc : (D.sumR : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  have hi : D.sectionCoeffCountAt a = 0 := by unfold Data.sectionCoeffCountAt; omega
  rw [hi]
  apply SaturatedFamily.ext
  funext e'
  rw [SaturatedFamily.constEqBot_2]
  exact D.botIdentity_3 e'

theorem oneBound_46 (𝔟 : SaturatedFamily A.M) : 𝔟.rank ≤ 1 := by
  rw [← 𝔟.tendstoNhdsUniqueEq (p := ((1 : ℚ), (0 : ℚ))) (by simp)]
  calc FiniteMassSubmoduleSystem.rank (𝔟.fiber (1, 0)) ≤ FiniteMassSubmoduleSystem.rank (⊤ : A.M.Sub Unit) := FiniteMassSubmoduleSystem.strictMono_rank.monotone le_top
    _ = 1 := by rw [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.mass]; simp

end ZeroFreeHalfPlane
