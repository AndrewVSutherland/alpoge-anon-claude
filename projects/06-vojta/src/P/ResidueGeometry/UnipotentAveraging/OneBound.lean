module
public import P.Framework.PrimePowerFiltrations.EquivariantRules.Box
public import P.ResidueGeometry.ScaleRegimes.SitesLam
public import P.ResidueGeometry.ScaleRegimes.DerivIdealSheafIteratePowLe

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
variable [Arithmetic.AbsoluteValueCastCondition.subringInProof]
open RadialMetricAction
theorem _root_.Arithmetic.AbsoluteValueCastCondition.subIff_6 : ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, toAffinePoint_2 s := by
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.evalEqDep 100 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)),
    Arithmetic.AbsoluteValueCastCondition.aevalIdentity_9 100 2 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.lamBound_2] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩
namespace toAffinePoint_2
variable {s : Sc} (h : toAffinePoint_2 s)
include h
end toAffinePoint_2
theorem _root_.Arithmetic.AbsoluteValueCastCondition.logBound_62 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ)
    [Arithmetic.AbsoluteValueCastCondition.Bd (n : ℝ)] [Arithmetic.AbsoluteValueCastCondition.Bd (C₀ : ℝ)] (hm : m ≤ 2 * n + 51) : ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ k ≤ m,
    400 * Real.log (s.algebraMapIdentity n C₀ ^ k + 2 : ℕ) ≤ s.t ^ 2 := by
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.mulLePow_2 n h,
    Arithmetic.AbsoluteValueCastCondition.evalEqDep (400 * ((m + 1) * ((n + 4) * C₀ + 21))) (Arithmetic.AbsoluteValueCastCondition.addLeSubring_8 n C₀ hm),
    Arithmetic.AbsoluteValueCastCondition.evalEqDep 1 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num))] with s hD ht h1 k hk
  have hb : (3 : ℝ) ≤ s.algebraMapIdentity n C₀ := by
    have := Real.log_le_self (x := s.algebraMapIdentity n C₀) (Nat.cast_nonneg _)
    have := hD.1
    unfold Sc.logSubIff at this
    linarith
  have hpowImpl : (1 : ℝ) ≤ s.algebraMapIdentity n C₀ ^ k := one_le_pow₀ (by linarith)
  have hle : ((s.algebraMapIdentity n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.algebraMapIdentity n C₀ ^ (m + 1) :=
    calc ((s.algebraMapIdentity n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.algebraMapIdentity n C₀ * s.algebraMapIdentity n C₀ ^ k := by push_cast; nlinarith
      _ ≤ s.algebraMapIdentity n C₀ ^ (m + 1) := by rw [← pow_succ']; exact pow_le_pow_right₀       (by linarith) (by omega)
  calc 400 * Real.log (s.algebraMapIdentity n C₀ ^ k + 2 : ℕ) ≤ 400 * ((m + 1) * s.logSubIff n C₀) := by
        have := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at this
        push_cast at this ⊢
        unfold Sc.logSubIff
        linarith
    _ ≤ 400 * ((m + 1) * (((n + 4) * C₀ + 21) * s.t)) := by gcongr; exact hD.2.1
    _ = 400 * ((m + 1) * ((n + 4) * C₀ + 21)) * s.t := by ring
    _ ≤ s.t ^ 2 := by rw [sq]; gcongr
theorem _root_.Arithmetic.AbsoluteValueCastCondition.oneBound_31 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [Arithmetic.AbsoluteValueCastCondition.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, 1 ≤ s.algebraMapIdentity n C₀ := by
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.mulLePow_2 n h,
    Arithmetic.AbsoluteValueCastCondition.evalEqDep 1 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num))] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.logSubIff, h0, Nat.cast_zero, Real.log_zero] at this
  linarith
end ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
