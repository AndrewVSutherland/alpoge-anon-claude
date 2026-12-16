module
public import P.Framework.PrimePowerFiltrations.EquivariantRules.ZilberPinkHeightsIdentity
public import P.ResidueGeometry.ScaleRegimes.SitesLam
public import P.ResidueGeometry.ScaleRegimes.AddNeLog
public import P.ResidueGeometry.TowerStepDistances.PowBoundAddBoundLamSqLeData

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
variable [Arithmetic.AbsoluteValueCastCondition.subringInProof]
open RadialMetricAction
theorem _root_.Arithmetic.AbsoluteValueCastCondition.lamBound_11 (c : ℕ)
    (hAddLeArithmetic : 4 * c + 1 ≤ Arithmetic.AbsoluteValueCastCondition.subringInProof.be) : ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, s.lam ^ c * zilberPinkHeightsIdentity s ≤ s.tiImpl c := by
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.nLeLam c (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.cBound 0 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num))] with s h h0
  clear hAddLeArithmetic
  exact h _ _ (by positivity) le_rfl le_rfl
theorem _root_.Arithmetic.AbsoluteValueCastCondition.subIff_12 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [Arithmetic.AbsoluteValueCastCondition.Bd (n : ℝ)] [Arithmetic.AbsoluteValueCastCondition.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ p : submoduleInProof_12 C₀ s.J, PowBoundAddBoundLamSqLeData s n C₀ p.1 := by
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.cBound 10 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)),
    Arithmetic.AbsoluteValueCastCondition.lamBound_2,
    Arithmetic.AbsoluteValueCastCondition.evalEqDep (n + 1) (Arithmetic.AbsoluteValueCastCondition.addLeSubring n),
    Arithmetic.AbsoluteValueCastCondition.aevalIdentity_9 1 2 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.lamBound_11 3 (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.cLeLam 16 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)),
    Arithmetic.AbsoluteValueCastCondition.mulLePow_2 n (by omega : 1 ≤ C₀),
    Arithmetic.AbsoluteValueCastCondition.aevalIdentity_9 ((2 * n + 52) * ((n + 4) * C₀ + 21)) 1 (Arithmetic.AbsoluteValueCastCondition.addLeSubring_4 n C₀) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.evalEqDep ((n + 4) * C₀ + 21) (Arithmetic.AbsoluteValueCastCondition.addLeSubring_7 n C₀)]
    with s hJImpl ⟨ht, htlImpl, hLamEqDivEqMulInv⟩ hn hsq hκ expInProof_148 ⟨_, hMulEqBy_2, hbase⟩ differentiableOnEqExp hc p
  set b : ℝ := (s.algebraMapIdentity n C₀ : ℝ) with hb
  set A := 2 * s.J ^ C₀ with hA
  have hp : ((p.1 : ℕ) : ℝ) ≤ A := p.2.2
  have hp1 : 1 ≤ (p.1 : ℕ) := p.1.2.one_le
  have hA2 : 2 ≤ A := by linarith [one_le_pow₀ (n := C₀) (by linarith : 1 ≤ s.J)]
  have isCMCondition_4 : 10 * s.J ^ 5 ≤ s.J ^ 20 :=
    calc 10 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = s.J ^ 6 := by ring
      _ ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJ1 : 1 ≤ s.J ^ 5 := one_le_pow₀ (by linarith)
  have hb1 : 10 * s.J ^ 5 ≤ b :=
    isCMCondition_4.trans ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))).trans hbase)
  have hb2 : 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ b :=
    calc 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ (A * A) * A ^ (n + 1) * s.J ^ 20 := by
          gcongr <;> nlinarith
      _ = A ^ (n + 3) * s.J ^ 20 := by ring
      _ ≤ b := hbase
  have heightLeFinrank : ∀ k, (s.logHeightLeFinrank_2 n C₀ k : ℝ) = b ^ k + 2 := fun k => by simp [Sc.logHeightLeFinrank_2, hb]
  have hbkImpl : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ (by linarith)
  refine ⟨hJImpl, ht, hn, htlImpl, by linarith, ?_, fun k hk => ?_, ?_, fun k => ?_, fun k => ?_, hp1⟩
  · have hti : s.tiImpl 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    calc 16 * s.lam ^ 2 * zilberPinkHeightsIdentity s ≤ s.lam * s.lam ^ 2 * zilberPinkHeightsIdentity s := by gcongr; exact valueNonneg_23 s
      _ = s.lam ^ 3 * zilberPinkHeightsIdentity s := by ring
      _ ≤ 1 := hκ.trans hti
  · have hk' : (k : ℝ) + 1 ≤ 2 * n + 52 := by exact_mod_cast (by omega : k + 1 ≤ 2 * n + 52)
    calc Real.log (s.logHeightLeFinrank_2 n C₀ k) ≤ Real.log (b ^ (k + 1)) :=
          Real.log_le_log (by rw [heightLeFinrank]; positivity) (by rw [heightLeFinrank, pow_succ]; nlinarith [hbkImpl k])
      _ = (k + 1) * s.logSubIff n C₀ := by rw [Real.log_pow, Sc.logSubIff]; push_cast; rfl
      _ ≤ (2 * n + 52) * (((n + 4) * C₀ + 21) * s.t) := by
          gcongr
          exact Real.log_natCast_nonneg _
      _ ≤ s.J := by linarith
  · have hP : ((p.1 : ℕ) : ℝ) ^ n ≤ b :=
      calc ((p.1 : ℕ) : ℝ) ^ n ≤ ((p.1 : ℕ) : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast hp1) (by omega)
        _ ≤ b := by nlinarith [pow_pos (show (0 : ℝ) < (p.1 : ℕ) by exact_mod_cast hp1) (n + 1)]
    calc Real.log ((p.1 : ℕ) ^ n : ℕ) ≤ s.logSubIff n C₀ :=
          Real.log_le_log (by positivity) (by rwa [Nat.cast_pow])
      _ ≤ s.t ^ 2 := by nlinarith
  · rw [heightLeFinrank, heightLeFinrank, pow_succ b]
    nlinarith [hbkImpl k, mul_le_mul_of_nonneg_left hb1 (zero_le_one.trans (hbkImpl k))]
  · rw [heightLeFinrank, pow_succ b]
    nlinarith [hbkImpl k]
namespace PowBoundAddBoundLamSqLeData
variable {s : Sc} {n C₀ p : ℕ} (h : PowBoundAddBoundLamSqLeData s n C₀ p)
include h
end PowBoundAddBoundLamSqLeData
end ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
