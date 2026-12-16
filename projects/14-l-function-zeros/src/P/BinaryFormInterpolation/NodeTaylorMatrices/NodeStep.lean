module

public import P.BinaryFormInterpolation.NodeTaylorMatrices.NodeSub
public import P.BinaryFormInterpolation.NodeTaylorMatrices.Submodule
public import P.BinaryFormInterpolation.NodeTaylorMatrices.UnivLeDist
public import P.BinaryFormInterpolation.NodeTaylorMatrices.StepLePow
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction

namespace TaylorMatrix

namespace NodeH2Theory

variable {A : ArithmeticGaussianGeometry} {k : ℕ}

theorem sumIdentity_824 {b : ℕ} (U : Fin k → Fin (2 * b) → A.M.Sub Unit) :
    FiniteMassSubmoduleSystem.rank (subInProof_96 U) = ∑ v, ∑ m, FiniteMassSubmoduleSystem.rank (U v m) := by
  unfold subInProof_96
  rw [FiniteMassSubmoduleSystem.submoduleSystemEqSum]
  simp only [BinaryForms.sumIdentity_7]

theorem sumEqAdd_13 (f : Fin (2 * 1) → ℝ) : ∑ m, f m = f ⟨0, by norm_num⟩ + f ⟨1, by norm_num⟩ :=
  Fin.sum_univ_two f

def subInProof_187 (z : Fin k → A.M.F) : Fin k → Fin (2 * 1) → A.M.Sub Unit :=
  fun v m => if (m : ℕ) = 0 then ⊥ else (z v).step 0

def subInProof_182 : Fin k → Fin (2 * 1) → A.M.Sub Unit :=
  fun _ m => if (m : ℕ) = 0 then ⊥ else ⊤

def subInProof_181 (z : Fin k → A.M.F) : Fin k → Fin (2 * 1) → A.M.Sub Unit :=
  fun v m => (z v).step (((1 : ℕ) : ℝ) - m)

theorem nodeEq (z : Fin k → A.M.F) : subInProof_64 z 1 = subInProof_96 (subInProof_181 z) := rfl

theorem stepIdentity_96 (z : Fin k → A.M.F) :
    FiniteMassSubmoduleSystem.rank (subInProof_96 (subInProof_181 z)) = ∑ v, (FiniteMassSubmoduleSystem.rank ((z v).step 1) + FiniteMassSubmoduleSystem.rank ((z v).step 0)) ∧
    FiniteMassSubmoduleSystem.rank (subInProof_96 (subInProof_187 z)) = ∑ v, FiniteMassSubmoduleSystem.rank ((z v).step 0) ∧
    FiniteMassSubmoduleSystem.rank (subInProof_96 (subInProof_182 (A := A) (k := k))) = ∑ _v : Fin k, (1 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sumIdentity_824]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [sumEqAdd_13]
    simp [subInProof_181]
  · rw [sumIdentity_824]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [sumEqAdd_13]
    simp [subInProof_187, FiniteMassSubmoduleSystem.rank_bot]
  · rw [sumIdentity_824]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [sumEqAdd_13]
    simp [subInProof_182, FiniteMassSubmoduleSystem.rank_bot, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.toGaussianGeometry.mass]

theorem stepLeOne (y : A.M.F) (a : ℝ) : FiniteMassSubmoduleSystem.rank (y.step a) ≤ 1 := by
  calc FiniteMassSubmoduleSystem.rank (y.step a) ≤ FiniteMassSubmoduleSystem.rank (⊤ : A.M.Sub Unit) := FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe le_top
    _ = 1 := by simp [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.toGaussianGeometry.mass]

theorem monotoneInProof_2 (z : Fin k → A.M.F) (hz : ∀ v, A.IsFiniteStepGenerated (z v)) :
    (∀ v, Monotone (subInProof_181 z v)) ∧ (∀ v, Monotone (subInProof_187 z v)) ∧ (∀ v, Monotone (subInProof_182 (A := A) (k := k) v)) ∧
    (∀ v m, subInProof_187 z v m ≤ subInProof_181 z v m) ∧ (∀ v m, subInProof_187 z v m ≤ subInProof_182 (A := A) (k := k) v m) ∧
    (∀ v m, A.IsStepGenerated (subInProof_181 z v m)) ∧ (∀ v m, A.IsStepGenerated (subInProof_187 z v m)) ∧ (∀ v m, A.IsStepGenerated (subInProof_182 (A := A) (k := k) v m)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v m m' h
    show (z v).step _ ≤ (z v).step _
    apply (z v).anti
    have : ((m : ℕ) : ℝ) ≤ ((m' : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  · intro v m m' h
    have h' : (m : ℕ) ≤ m' := h
    simp only [subInProof_187]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact bot_le
    · omega
    · exact le_rfl
  · intro v m m' h
    have h' : (m : ℕ) ≤ m' := h
    simp only [subInProof_182]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact bot_le
    · omega
    · exact le_rfl
  · intro v m
    simp only [subInProof_187, subInProof_181]
    split_ifs with h1
    · exact bot_le
    · apply (z v).anti
      have : (1 : ℝ) ≤ ((m : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h1
      push_cast
      linarith
  · intro v m
    simp only [subInProof_187, subInProof_182]
    split_ifs
    · exact le_rfl
    · exact le_top
  · intro v m
    exact (hz v).2 _
  · intro v m
    simp only [subInProof_187]
    split_ifs
    · exact ArithmeticGaussianGeometry.subInProof_21
    · exact (hz v).2 _
  · intro v m
    simp only [subInProof_182]
    split_ifs
    · exact ArithmeticGaussianGeometry.subInProof_21
    · exact ArithmeticGaussianGeometry.subInProof_24

end NodeH2Theory

open NodeH2Theory

theorem nodeLeLog : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (k : ℕ) (node : Fin k → ℤ) (H R : ℕ)
    (z : Fin k → A.M.F), Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → (∀ v, A.IsFiniteStepGenerated (z v)) →
    (∀ v, IsIntegerStepWithin (z v) R) →
      matrixPowerSeries node d 1 (subInProof_64 z 1) ≤ C * k * Real.log (2 * H) * ∑ v, radius (z v) ^ 2 + C * lamBinEntropy (6 * k) := by
  obtain ⟨C0, hC0Impl⟩ := univLeDist
  refine ⟨2 * max C0 0, by positivity, fun A d k node H R z hinj hH elimNode hz hR => ?_⟩
  have hHImpl : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have differentiableOnEqExp : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hmgImpl : 0 ≤ lamBinEntropy (6 * k) := valueNonneg_22 _
  have hMaxEqLeMaxRight_5 : 0 ≤ max C0 0 := le_max_right _ _
  have hAlgebraMapNeMapZero : C0 ≤ max C0 0 := le_max_left _ _
  obtain ⟨hmSImpl, hmM, hmBImpl, hle1, hle2, hwS, hWMemM, hwB⟩ := monotoneInProof_2 z hz
  have h1 := hC0Impl A d k node H 1 (subInProof_181 z) (subInProof_187 z) hinj hH elimNode le_rfl hmSImpl hmM hle1 hwS hWMemM
  have h2 := hC0Impl A d k node H 1 (subInProof_182 (A := A)) (subInProof_187 z) hinj hH elimNode le_rfl hmBImpl hmM hle2 hwB hWMemM
  have h0 : matrixPowerSeries node d 1 (subInProof_96 (subInProof_182 (A := A) (k := k))) = 0 := nodeEqZero_2 node d hinj
  obtain ⟨liftInProof_8, valueEqZero_22, linearIndependentInProof_56⟩ := stepIdentity_96 z
  rw [liftInProof_8, valueEqZero_22] at h1
  rw [linearIndependentInProof_56, valueEqZero_22] at h2
  have hA : ∑ v, (FiniteMassSubmoduleSystem.rank ((z v).step 1) + FiniteMassSubmoduleSystem.rank ((z v).step 0)) - ∑ v, FiniteMassSubmoduleSystem.rank ((z v).step 0) =
      ∑ v, FiniteMassSubmoduleSystem.rank ((z v).step 1) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hB : ∑ _v : Fin k, (1 : ℝ) - ∑ v, FiniteMassSubmoduleSystem.rank ((z v).step 0) = ∑ v, (1 - FiniteMassSubmoduleSystem.rank ((z v).step 0)) := by
    rw [← Finset.sum_sub_distrib]
  rw [hA] at h1
  rw [hB] at h2
  simp only [Nat.cast_one, mul_one] at h1 h2
  have h1Impl := (abs_le.1 h1).2
  have h2' := (abs_le.1 h2).1
  rw [h0] at h2'
  have ha : 0 ≤ ∑ v, FiniteMassSubmoduleSystem.rank ((z v).step 1) := Finset.sum_nonneg fun v _ => FiniteMassSubmoduleSystem.valueNonneg_5 _
  have hb : 0 ≤ ∑ v, (1 - FiniteMassSubmoduleSystem.rank ((z v).step 0)) :=
    Finset.sum_nonneg fun v _ => by linarith [stepLeOne (z v) 0]
  have hD : ∑ v, FiniteMassSubmoduleSystem.rank ((z v).step 1) + ∑ v, (1 - FiniteMassSubmoduleSystem.rank ((z v).step 0)) ≤ ∑ v, radius (z v) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have := MeasurableSetIioIntegralIndicatorTheory.stepLePow_2 (hR v)
    linarith
  have hN : 0 ≤ ∑ v, radius (z v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hK : C0 * k * Real.log (2 * H) ≤ max C0 0 * k * Real.log (2 * H) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAlgebraMapNeMapZero hk) differentiableOnEqExp
  have hK0 : 0 ≤ max C0 0 * k * Real.log (2 * H) := by positivity
  have e1 := mul_le_mul_of_nonneg_left hK (add_nonneg ha hb)
  have e2 := mul_le_mul_of_nonneg_right hD hK0
  have e3Impl := mul_le_mul_of_nonneg_right hAlgebraMapNeMapZero hmgImpl
  have e4 := mul_nonneg hN hK0
  rw [nodeEq]
  nlinarith [e1, e2, e3Impl, e4, h1Impl, h2']

end TaylorMatrix

end ArtinLSeries.NodeInterpolation
