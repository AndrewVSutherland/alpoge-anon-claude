module
public import P.GaloisPrimeEstimates.BumpProfiles.NeZeroAlgebraMapCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
namespace MvPolynomialReflMoveIntegerCases
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

def toNNRealInProof_16 (l : ℝ) (e : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => l.toNNReal * e (μ / l)

theorem measurableNNRealEqToNNReal {l : ℝ} (hl : 0 < l) (k : ℕ) (e : ℝ → ℝ≥0) :
    measurableNNReal k (toNNRealInProof_16 l e) = toNNRealInProof_16 l (measurableNNReal k e) := by
  funext μ
  simp only [measurableNNReal, toNNRealInProof_16]
  have h1 : Real.toNNReal μ = l.toNNReal * Real.toNNReal (μ / l) := by
    rw [← Real.toNNReal_mul hl.le, mul_div_cancel₀ μ hl.ne']
  rw [h1, mul_div_assoc, ← mul_tsub, mul_div_assoc (l.toNNReal) (e (μ / l)) 2,
    ← mul_max_of_nonneg _ _ (by positivity)]

theorem toNNRealIdentity_8 {l : ℝ} (hl : 0 < l) (e : ℝ → ℝ≥0) (μ : ℝ) : toNNRealInProof_16 l e μ / l.toNNReal = e (μ / l) := by
  unfold toNNRealInProof_16
  exact mul_div_cancel_left₀ _ (Real.toNNReal_pos.mpr hl).ne'

theorem toNNRealEqIntegral {l : ℝ} (hl : 0 < l) (e : ℝ → ℝ≥0) :
    ∫ μ, (toNNRealInProof_16 l e μ : ℝ) = l * (l * ∫ x, (e x : ℝ)) := by
  have h : ∀ μ, (toNNRealInProof_16 l e μ : ℝ) = l * (e (μ / l) : ℝ) := fun μ => by
    simp [toNNRealInProof_16, Real.coe_toNNReal l hl.le]
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_div (fun x => (e x : ℝ)) l, abs_of_pos hl, smul_eq_mul]

theorem maxLeTsubLeSelfLe (k : ℕ) (e : ℝ → ℝ≥0) (x : ℝ) : measurableNNReal k e x ≤ e x :=
  max_le tsub_le_self (half_le_self (by positivity))

theorem measurableInProof_2 (k : ℕ) {e : ℝ → ℝ≥0} (he : Measurable e) : Measurable (measurableNNReal k e) := by
  unfold measurableNNReal
  exact (he.sub (measurable_real_toNNReal.div_const _)).max (he.div_const _)

theorem monoInProof (w : PairMemDomUpperData) {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.SrcCompatAevalIffTgtData ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : w.SrcCompatAevalIffTgtData ω S n a q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, rEqZero, hsum, hP⟩ := h X hX
  exact ⟨y, f, { hy with ht := hy.ht.trans hB }, rEqZero, hsum.trans he, hP⟩


end MvPolynomialReflMoveIntegerCases
end ZeroFreeHalfPlane
