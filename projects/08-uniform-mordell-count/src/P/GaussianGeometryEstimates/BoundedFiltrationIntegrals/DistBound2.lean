module
public import P.ResidueGeometry.ScaleRegimes.GoodLam
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.UnivFilterCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.DoubleFactorialLePow
public import P.ResidueGeometry.ScaleRegimes.SitesLam2
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
variable [Arithmetic.ScaleRegime.subringInProof]
open RadialMetricAction
section Exact
variable {L : Type*} [CompleteRankLattice L]
private theorem iffTopLeIffAnti {z : L2Filtration L} {R : ℝ} : StepCondition z R ↔ z.LowStepFtopData R :=
  ⟨fun h => ⟨fun _ ha => top_le_iff.1 (h.1.ge.trans (z.anti ha)), h.2⟩, fun h => ⟨h.low _ le_rfl, h.high⟩⟩
private theorem maxLePow_5 {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    max (|t| - a) 0 ^ 2 ≤ a ^ 2 / a ^ (2 * k) * t ^ (2 * k) := by
  rw [← (even_two_mul k).pow_abs t]
  rcases le_or_gt |t| a with h | h
  · rw [max_eq_right (sub_nonpos.2 h), zero_pow two_ne_zero]
    positivity
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  calc max (|t| - a) 0 ^ 2 ≤ |t| ^ 2 := by
        gcongr
        exact max_le (by linarith) (abs_nonneg t)
    _ = a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * a ^ (2 * m)) := by field
    _ ≤ a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * |t| ^ (2 * m)) := by gcongr
    _ = _ := by ring
private theorem powLeExp_6 {t σ a : ℝ} (ht : 2 ≤ t) (ha : 0 < a) (hσ : 0 ≤ σ) (h : 10 * √t * σ ≤ a) :
    (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-t) := by
  have hk : (⌈t⌉₊ : ℝ) ≤ 2 * t := by linarith [Nat.ceil_lt_add_one (show 0 ≤ t by linarith)]
  have sq : 100 * t * σ ^ 2 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt (by linarith), show (10 : ℝ) ^ 2 = 100 by norm_num] at this
  have ratio : 2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2 ≤ Real.exp (-1) := by
    refine le_trans ?_ (Real.exp_neg_one_gt_d9.le.trans' (show (1 : ℝ) / 25 ≤ _ by norm_num))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg σ)]
  calc (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-1) ^ ⌈t⌉₊ := by gcongr
    _ = Real.exp (-⌈t⌉₊) := by rw [← Real.exp_nat_mul, mul_neg_one]
    _ ≤ Real.exp (-t) := Real.exp_le_exp.2 (neg_le_neg (Nat.le_ceil t))
theorem _root_.Arithmetic.ScaleRegime.distBound_23 (c : ℕ)
    (hAddLeArithmetic : 4 * c + 1 ≤ Arithmetic.ScaleRegime.subringInProof.be) : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ {L : Type} [CompleteRankLattice L] (x : L2Filtration L) (a : ℝ≥0), IntegrableDoubleFactorialCondition x →
    (a : ℝ) ≤ s.lam ^ c → 10 * √(Arithmetic.ScaleRegime.sumIffAeval s) * radius x ≤ a → dist x (x.truncate a) ≤ s.tiImpl c := by
  filter_upwards [Arithmetic.ScaleRegime.logLeArithmetic,
    Arithmetic.ScaleRegime.lamBound_2,
    Arithmetic.ScaleRegime.lamBound 1 (4 * c) (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.antitoneStrictBound] with s hLogIdentity_9 ⟨ht, hl, hJImpl⟩ hJcImpl ⟨_, _, tiImpl, _⟩ L _ x a hx ha hσ
  clear hAddLeArithmetic
  have hAlgebraMapNeZero : 0 < s.lam := by linarith
  have hJ0Impl : 0 < s.J := by linarith
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | pos
  · have root : 0 < 10 * √(Arithmetic.ScaleRegime.sumIffAeval s) := by positivity
    have zero : x = 0 := iffDistEqZeroDistIdentity.1 (le_antisymm              (nonpos_of_mul_nonpos_right hσ root) (valueNonneg x))
    have range : StepCondition x (0 : ℝ≥0) := zero ▸ ⟨L2Filtration.constEqTop_2 (by simp), fun _ => L2Filtration.constEqBot_3⟩
    rw [range.lamIdentity_2, dist_self]
    exact (tiImpl c).le
  refine (pow_le_pow_iff_left₀ dist_nonneg (tiImpl c).le two_ne_zero).1 ?_
  calc dist x (x.truncate a) ^ 2 ≤ a ^ 2 * (2 * ⌈(Arithmetic.ScaleRegime.sumIffAeval s)⌉₊ * radius x ^ 2 / a ^ 2) ^ ⌈(Arithmetic.ScaleRegime.sumIffAeval s)⌉₊ :=
        hx.distIdentity_15 le_rfl pos (Nat.ceil_pos.2 (by linarith))
    _ ≤ (s.lam ^ c) ^ 2 * Real.exp (-(Arithmetic.ScaleRegime.sumIffAeval s)) := by
        gcongr
        exact powLeExp_6 ht pos (valueNonneg x) hσ
    _ ≤ (s.lam ^ c) ^ 2 * s.J⁻¹ := mul_le_mul_of_nonneg_left (by
        rw [Real.exp_neg]; exact inv_anti₀ hJ0Impl ((Real.log_le_iff_le_exp hJ0Impl).1 hLogIdentity_9)) (sq_nonneg _)
    _ ≤ (s.lam ^ c) ^ 2 * (s.lam ^ (4 * c))⁻¹ := by gcongr; simpa using hJcImpl
    _ = s.tiImpl c ^ 2 := by rw [Sc.tiImpl, inv_pow]; field
end Exact
section Model
variable {K : Type} [Field K] {W : GaussianGeometry K}
end Model
end ArithmeticProofFramework.ResidueGeometry
