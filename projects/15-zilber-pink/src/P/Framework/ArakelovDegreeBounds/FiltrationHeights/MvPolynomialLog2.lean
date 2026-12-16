module

public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.HasSumLogMulPadicValInt
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

namespace GeometryPlace
variable {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏)

theorem boundedDegreeMvPolynomial_7 (n : v.T.toLatticeSystem.X) : v.b 0 n = 0 := by
  have h := v.natAbsEqMul 0 0 0 n
  rwa [L2Filtration.natAbsEqX, RadialMetricAction.valueEqZero_3, NNReal.coe_zero, zero_mul] at h

theorem distBound_26 (y y' : L2Filtration 𝔏) : dist (v.isUnitIffEval y) (v.isUnitIffEval y') ≤ dist y y' :=
  (v.integralIdentityIdentity y y').1.trans (L2Filtration.distBound_2 v.totalRank_eq_one y y')

private theorem distSubZero_3 (y z z' : L2Filtration 𝔏) :
    |v.b y (v.isUnitIffEval z) - v.b y (v.isUnitIffEval z')| ≤ radius y * dist z z' := by
  have h := (v.integralIdentityIdentity y 0).2.2.2.2 (v.isUnitIffEval z) (v.isUnitIffEval z') (v.integralIdentityIdentity z z).2.1
    (v.integralIdentityIdentity z' z').2.1
  rw [v.boundedDegreeMvPolynomial_7, v.boundedDegreeMvPolynomial_7, sub_zero, sub_zero] at h
  exact h.trans (mul_le_mul (L2Filtration.distBound_2 v.totalRank_eq_one y 0) (v.distBound_26 z z') dist_nonneg
    dist_nonneg)

theorem subLeDist_20 (y y' z z' : L2Filtration 𝔏) :
    v.b y (v.isUnitIffEval z) - v.b y' (v.isUnitIffEval z') ≤ dist y y' * radius z + radius y' * dist z z' := by
  have h₁ := (v.integralIdentityIdentity y y').2.2.2.2 (v.isUnitIffEval z) L2Point.o (v.integralIdentityIdentity z z).2.1 v.integralIdentityEqZero
  rw [v.valueEqZero_16, v.valueEqZero_16, sub_zero, sub_zero, v.distIdentity_5] at h₁
  have h₂ := (le_abs_self _).trans (v.distSubZero_3 y' z z')
  have h₃ : dist y.shiftByNegFirstMoment y'.shiftByNegFirstMoment * radius z.shiftByNegFirstMoment ≤ dist y y' * radius z :=
    mul_le_mul (L2Filtration.distBound_2 v.totalRank_eq_one y y') (L2Filtration.rBound_2 v.totalRank_eq_one z) (RadialMetricAction.valueNonneg _)
      dist_nonneg
  linarith [(le_abs_self _).trans h₁]

end GeometryPlace

namespace ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry}

theorem valueEqZero_725 {ℓ : Nat.Primes} {u : ℤ} (h : padicValInt ℓ u = 0) (y z : A.M.F) :
    A.logPadicValInt ℓ u y z = 0 := by
  rw [logPadicValInt, h, Nat.cast_zero, ((A.pl ℓ).integralIdentityIdentity z z).2.2.2.1, (A.pl ℓ).valueEqZero_16, mul_zero]

private theorem supportGt_6 (u : ℤ) (y z : A.M.F) :
    (Function.support fun ℓ => A.logPadicValInt ℓ u y z).Finite := by
  refine (u.natAbs.primeFactors.finite_toSet.preimage Subtype.val_injective.injOn).subset
    fun ℓ hℓ => ?_
  have hvImpl : padicValNat ℓ u.natAbs ≠ 0 := fun h => hℓ (valueEqZero_725 h y z)
  exact Nat.mem_primeFactors.2 ⟨ℓ.2, dvd_of_one_le_padicValNat (by omega),
    fun h => hvImpl (by rw [h, padicValNat_zero_right])⟩

theorem hasSumGtMvPolynomial (u : ℤ) (y z : A.M.F) :
    HasSum (fun ℓ => A.logPadicValInt ℓ u y z) (A.mvPolynomialInProof_4 u y z) := by
  rw [mvPolynomialInProof_4, finsum_eq_sum _ (supportGt_6 u y z)]
  exact hasSum_sum_of_ne_finset_zero fun ℓ hℓ => by simpa using hℓ

private theorem bBound_46 {f g : Nat.Primes → ℝ} {a b : ℝ} (hf : HasSum f a)
    (hg : HasSum g b) (h : ∀ ℓ, |f ℓ| ≤ g ℓ) : |a| ≤ b :=
  abs_le.2 ⟨hasSum_le (fun ℓ => (neg_le_neg (h ℓ)).trans (neg_abs_le (f ℓ))) hg.neg hf,
    hasSum_le (fun ℓ => (le_abs_self _).trans (h ℓ)) hf hg⟩

theorem mvPolynomialLeLog_2 (u : ℤ) (y y' z z' : A.M.F) :
    A.mvPolynomialInProof_4 u y z - A.mvPolynomialInProof_4 u y' z' ≤
      Real.log |(u : ℝ)| * (dist y y' * radius z + radius y' * dist z z') := by
  refine hasSum_le (fun ℓ => ?_) ((hasSumGtMvPolynomial u y z).sub (hasSumGtMvPolynomial u y' z'))
    ((hasSum_log_mul_padicValInt u).mul_right _)
  have hl : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h := (A.pl ℓ).subLeDist_20 y y' ((padicValInt ℓ u : ℝ≥0) • z)
    ((padicValInt ℓ u : ℝ≥0) • z')
  rw [RadialMetricAction.valuationIdentity_3, RadialMetricAction.distIdentity] at h
  simp only [logPadicValInt, ← mul_sub, mul_assoc]
  refine mul_le_mul_of_nonneg_left (h.trans_eq ?_) hl
  push_cast
  ring

theorem mvPolynomialEqZero_22 (u : ℤ) (z : A.M.F) : A.mvPolynomialInProof_4 u 0 z = 0 := by
  simp only [mvPolynomialInProof_4, logPadicValInt, GeometryPlace.boundedDegreeMvPolynomial_7, mul_zero, finsum_zero]

theorem mvPolynomialLeLog_4 (u : ℤ) (y z : A.M.F) :
    |A.mvPolynomialInProof_4 u y z| ≤ Real.log |(u : ℝ)| * (radius y * radius z) := by
  have h₁ := mvPolynomialLeLog_2 u y 0 z z
  have h₂ := mvPolynomialLeLog_2 u 0 y z z
  rw [mvPolynomialEqZero_22, sub_zero] at h₁
  rw [mvPolynomialEqZero_22, dist_comm (0 : A.M.F)] at h₂
  simp only [dist_self, mul_zero, add_zero, RadialMetricAction.valueEqZero_8] at h₁ h₂
  change _ ≤ Real.log |(u : ℝ)| * (radius y * radius z) at h₁ h₂
  exact abs_le.2 ⟨by linarith, h₁⟩

theorem mvPolynomialLog_2 {v' u : ℤ} (hvImpl : v' ≠ 0) (hu : u ≠ 0) (r : ℕ) (y z w : A.M.F) :
    |A.mvPolynomialInProof_4 (v' * u ^ r) y z - A.mvPolynomialInProof_4 u y w| ≤
      Real.log |(v' : ℝ)| * (radius y * radius z) +
        Real.log |(u : ℝ)| * (radius y * dist w ((r : ℝ≥0) • z)) := by
  refine bBound_46 ((hasSumGtMvPolynomial _ y z).sub (hasSumGtMvPolynomial u y w))
    (((hasSum_log_mul_padicValInt v').mul_right _).add ((hasSum_log_mul_padicValInt u).mul_right _))
    fun ℓ => ?_
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  have hl : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have hk : padicValInt ℓ (v' * u ^ r) = padicValInt ℓ v' + r * padicValInt ℓ u := by
    rw [padicValInt.mul hvImpl (pow_ne_zero r hu), padicValInt, padicValInt, Int.natAbs_pow,
      padicValNat.pow]
    rfl
  set a := padicValInt ℓ v'
  set c := padicValInt ℓ u
  have e : ((r * c : ℕ) : ℝ≥0) • z = (c : ℝ≥0) • (r : ℝ≥0) • z := by
    rw [← mul_smul, Nat.cast_mul, mul_comm]
  have hd : dist (((a + r * c : ℕ) : ℝ≥0) • z) ((c : ℝ≥0) • w) ≤
      a * radius z + c * dist w ((r : ℝ≥0) • z) := by
    refine (dist_triangle _ (((r * c : ℕ) : ℝ≥0) • z) _).trans_eq ?_
    rw [RadialMetricAction.dist_smul_smul_eq_abs_sub, e, RadialMetricAction.distIdentity, dist_comm w]
    push_cast
    rw [add_sub_cancel_right, abs_of_nonneg (by positivity)]
    rfl
  simp only [logPadicValInt, hk, ← mul_sub, abs_mul, abs_of_nonneg hl]
  calc _ ≤ Real.log ℓ * (radius y * (a * radius z + c * dist w ((r : ℝ≥0) • z))) :=
        mul_le_mul_of_nonneg_left (((A.pl ℓ).distSubZero_3 y _ _).trans
          (mul_le_mul_of_nonneg_left hd (RadialMetricAction.valueNonneg _))) hl
    _ = _ := by ring

end ArithmeticGaussianGeometry

end ArithmeticProofFramework
