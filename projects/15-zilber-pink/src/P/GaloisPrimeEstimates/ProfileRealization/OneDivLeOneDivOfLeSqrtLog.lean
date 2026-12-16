module
public import P.GaloisPrimeEstimates.ProfileRealization.SrcCompatAevalIffTgtData
public import P.ResidueConePoints.PrimewiseSpans.InlIdentity
public import P.ResidueConePoints.PrimewiseSpans.DistEqCone
import P.GaloisPrimeEstimates.ParameterInequalities.DistLeMul
import P.GaloisPrimeEstimates.ParameterInequalities.SqrtLog2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem PairMemDomUpperData.powBoundInProof_78 (w : PairMemDomUpperData L) {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → MixedSampleSpace → 𝓞 L} (ht : w.lamInProof ω S n a V) {P : Nat.Primes}
    (hP : P ∈ ω.S) {E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal fun o α => E α o) :
    radius (w.derivationInProof.lNeCard P n (a P) E) ≤ S ^ 2 := by
  obtain ⟨-, hcard, htP⟩ := ht
  obtain ⟨hst, hb, hnl, -⟩ := htP P hP
  have hS0 : 0 ≤ S := le_trans (Nat.cast_nonneg _) hcard
  have h := w.derivationInProof.sqrtBound_2 P (ω.naturalInProof P hP) hst (ϱ := S.toNNReal)
    (fun α μ _ => by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hS0]; exact hb α 0 μ) hE
  rw [Real.coe_toNNReal _ hS0] at h
  have differentiableOnEqExp : 0 ≤ (n : ℝ) * Real.log P :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
  have hprodImpl : (Fintype.card σ : ℝ) * n * Real.log P ≤ S * S := by
    rw [mul_assoc]; exact mul_le_mul hcard hnl differentiableOnEqExp hS0
  have hsq : Real.sqrt ((Fintype.card σ : ℝ) * n * Real.log P) ≤ S := by
    calc Real.sqrt ((Fintype.card σ : ℝ) * n * Real.log P) ≤ Real.sqrt (S * S) := Real.sqrt_le_sqrt hprodImpl
      _ = S := Real.sqrt_mul_self hS0
  calc radius (w.derivationInProof.lNeCard P n (a P) E) ≤ S * Real.sqrt ((Fintype.card σ : ℝ) * n * Real.log P) := h
    _ ≤ S * S := mul_le_mul_of_nonneg_left hsq hS0
    _ = S ^ 2 := by ring

theorem PairMemDomUpperData.sqrtLog_2 (w : PairMemDomUpperData L) {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → MixedSampleSpace → 𝓞 L} (ht : w.lamInProof ω S n a V) {y : w.W.M.F} {R B : ℝ}
    (hy : w.IsRat y R B) (hR : R ≤ S ^ 7) {ν : ℝ} (hν : 1 ≤ ν) (hPowBound_82 : ν ≤ S ^ 2)
    (sqrtLog_7 : ∀ P ∈ ω.S, ∀ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n), (IsUniformLocal fun o α => E α o) →
      radius (w.derivationInProof.lNeCard P n (a P) E) ≤ ν)
    (E : (P : Nat.Primes) → σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : ∀ P ∈ ω.S, w.SubmoduleCondition_2 P n (4 * rankLeMinpoly S) (E P) V)
    {g : Nat.Primes → ℝ} (hg : ∀ P, 0 ≤ g P) {e : ℝ} (he : e ≤ 3 / 2) (hgeImpl : ∑ P ∈ ω.S, ω.w P * g P ≤ e)
    (aevalInProof_80 : ω.EvalGtNcardCondition (S⁻¹ ^ 9) fun P => dist (w.polynomialIdentity P y) (w.derivationInProof.lNeCard P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2) :
    w.PrimesIsRatCondition ω S n a V (20 * ν * Real.sqrt (1 + Real.log (ν * S)) + 2) B (e + 1 / S) := by
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : 0 < S := by linarith
  have hMatrixEqLeRfl : 1 / S ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hS
  have hc := w.sqrtLog_3 hreg ht hy hν hPowBound_82 sqrtLog_7 E hE hg (by linarith) hgeImpl aevalInProof_80
  obtain ⟨y', f, hy', rEqZero, hsum, hd⟩ := hc
  have he0 : 0 ≤ e := le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (hg P)) hgeImpl
  refine ⟨y', f, ⟨hy'.fin, hy'.mean, hy'.range.mono ?_, hy'.ht⟩, rEqZero, hsum, hd⟩
  have : e * (1 + 1 / S) ≤ 3 / 2 * (1 + 1 / 100) := mul_le_mul he (by linarith) (by positivity) (by norm_num)
  linarith

theorem PairMemDomUpperData.oneDivLeOneDivOfLeSqrtLog (w : PairMemDomUpperData L) {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → MixedSampleSpace → 𝓞 L} (ht : w.lamInProof ω S n a V) {y : w.W.M.F} {R B : ℝ}
    (hy : w.IsRat y R B) (hR : R ≤ S ^ 7)
    (E : (P : Nat.Primes) → σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : ∀ P ∈ ω.S, w.SubmoduleCondition_2 P n (4 * rankLeMinpoly S) (E P) V)
    {g : Nat.Primes → ℝ} (hg : ∀ P, 0 ≤ g P) {e : ℝ} (he : e ≤ S + 1) (hgeImpl : ∑ P ∈ ω.S, ω.w P * g P ≤ e)
    (aevalInProof_80 : ω.EvalGtNcardCondition (S⁻¹ ^ 9) fun P => dist (w.polynomialIdentity P y) (w.derivationInProof.lNeCard P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2) :
    w.FamilyCondition ω S n a V B (e + 1 / S) := by
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : 0 < S := by linarith
  have hMatrixEqLeRfl : 1 / S ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hS
  have hν : (1 : ℝ) ≤ S ^ 2 := by nlinarith
  have hc := w.sqrtLog_3 hreg ht hy hν le_rfl (fun P hP E' hEImpl => w.powBoundInProof_78 ht hP hEImpl) E hE hg he
    hgeImpl aevalInProof_80
  obtain ⟨y', f, hy', rEqZero, hsum, hd⟩ := hc
  refine ⟨y', f, ⟨hy'.fin, hy'.mean, hy'.range.mono ?_, hy'.ht⟩, rEqZero, hsum, hd⟩
  have hA := sqrtLePow_2 hS hν le_rfl
  have : e * (1 + 1 / S) ≤ (S + 1) * (1 + 1 / 100) := mul_le_mul he (by linarith) (by positivity) (by linarith)
  nlinarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
