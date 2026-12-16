module
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.RBound
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.FromColsHS
import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace IsCoprimePadicValIntTheory
open ArithmeticGaussianGeometry BinaryForms SubmoduleSystem.Sub
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {p : ℤ × ℤ}

theorem oneLeMax_2 (h : IsCoprime p.1 p.2) : 1 ≤ max p.1.natAbs p.2.natAbs := by
  by_contra
  exact not_isCoprime_zero_zero (by rwa [show p.1 = 0 by omega, show p.2 = 0 by omega] at h)

theorem logIdentity_15 (h : p.1.natAbs < p.2.natAbs) : ht p = Real.log |(p.2 : ℝ)| := by
  rw [ht, max_eq_right h.le, Nat.cast_natAbs, Int.cast_abs]

theorem maxNatAbsInProof (p : ℤ × ℤ) (j : ℕ) :
    StepLogCondition_2 (monomialRow (atTopElim p) (j + 1)) (((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ j) := by
  intro _ i
  have le : ∀ x : ℤ, x.natAbs ≤ max p.1.natAbs p.2.natAbs → |(x : ℝ)| ≤ (max p.1.natAbs p.2.natAbs : ℕ) :=
    fun x hx => by rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast hx
  simp only [monomialRow, atTopElim, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, abs_mul, abs_pow, Nat.add_sub_cancel]
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le _ (le_max_left _ _)) _)
    (pow_le_pow_left₀ (abs_nonneg _) (le _ (le_max_right _ _)) _) (by positivity) (by positivity)).trans_eq ?_
  rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 i.2)]

theorem degSuppBound (ν : CharZeroInjectiveCondition A) (h : IsCoprime p.1 p.2) {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.IsStepGenerated S) :
    d.degSupp ν (rationalImage (linearMulMatrix p.2 (-p.1) e) S) ≤ d.degSupp ν S - FiniteMassSubmoduleSystem.rank S * ht p + 2 * lamBinEntropy (2 * e + 1) := by
  obtain ⟨s, hs⟩ := mulEqOne_21 h.symm.neg_right e
  have split := d.integralIdentityEqDeg ν hs hS
  have low := d.addBound_22 hS h
  rw [← Int.cast_neg, ← castRingHomEq_4, d.integralIdentityIdentity_4 hS] at low
  linarith

theorem integralIdentityLeEvalDistinct_2 (h : IsCoprime p.1 p.2) {j : ℕ} {S : A.M.Sub (Fin (j + 1))} (hS : A.IsStepGenerated S) :
    d.integralMapDegreeDefect S (monomialRow p (j + 1)) ≤ j * ht p * FiniteMassSubmoduleSystem.rank (rationalImage (monomialRow p (j + 1)) S) + 2 * lamBinEntropy (j + 2) := by
  have pos : (0 : ℝ) < ((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ j := pow_pos (by exact_mod_cast oneLeMax_2 h) _
  have up := d.logCardLe hS pos (maxNatAbsInProof p j)
  rw [← castRingHomEq, d.integralIdentityIdentity_4 hS, Real.log_pow, Fintype.card_fin, Fintype.card_unit] at up
  rw [ht]
  linarith

def toTowerConstantsImpl (s : ℚ) (R e : ℕ) : Matrix (Fin (2 * R + 1)) (Fin e) ℚ :=
  fun i j => if (i : ℕ) = 2 * R - j then s ^ (j - 2 * R) else 0

theorem absPowTransLe {s : ℚ} (hs : |s| ≤ 1) (R e : ℕ) : StepLogCondition_2 (toTowerConstantsImpl s R e) 1 := by
  have hs' : |(s : ℝ)| ≤ 1 := by rw [← Rat.cast_abs]; exact_mod_cast hs
  intro i j
  simp only [toTowerConstantsImpl]
  split_ifs
  · rw [Rat.cast_pow, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hs'
  · simp

theorem stepBoundInProof_45 {z : A.M.F} {R : ℕ} (hz : IsIntegerStepWithin z R) (s : ℚ) (e : ℕ) :
    (piSubspace fun j : Fin e => z.step (R - j)).map (toTowerConstantsImpl s R e) ≤ subInProof_37 z R := by
  refine SubmoduleSystem.Sub.xMembership_4.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hy
  rw [BinaryForms.iffEquivIdentity] at hx
  refine (BinaryForms.iffEquivIdentity _ _).2 fun i => arithmeticActionMembership fun j => ?_
  simp only [toTowerConstantsImpl]
  split_ifs with hij
  · refine Submodule.smul_mem _ _ ?_
    by_cases hj : (j : ℕ) ≤ 2 * R
    · have : ((i : ℕ) : ℝ) - R = R - (j : ℕ) := by
        rw [hij, Nat.cast_sub hj]
        push_cast
        ring
      rw [this]
      exact hx j
    · have : (i : ℕ) = 0 := by omega
      rw [this, Nat.cast_zero, zero_sub, hz.2.1]
      exact SubmoduleSystem.Sub.xMemSub _
  · rw [zero_smul]
    exact Submodule.zero_mem _

theorem addEqMatrix_4 {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (R j : ℕ) : monomialRow (a, b) (j + 1) =
    (b ^ j * (a / b) ^ R) • (matrixInProof_110 (b / a) R * toTowerConstantsImpl (a / b) R (j + 1)) := by
  have hx : a / b ≠ 0 := div_ne_zero ha hb
  ext _ k
  have hk : (k : ℕ) ≤ j := Nat.lt_succ_iff.1 k.2
  simp only [monomialRow, Matrix.smul_apply, Matrix.mul_apply, matrixInProof_110, toTowerConstantsImpl, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single ⟨2 * R - k, by omega⟩ (fun i _ hi => by simp only [ne_eq, Fin.ext_iff] at hi; simp [hi])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte]
  have lhs : a ^ (k : ℕ) * b ^ (j - k) = b ^ j * (a / b) ^ (k : ℕ) := by
    rw [div_pow, show b ^ j = b ^ (k : ℕ) * b ^ (j - k) by rw [← pow_add, Nat.add_sub_cancel' hk]]
    field_simp
  rw [Nat.add_sub_cancel, lhs, ← inv_div a b, inv_zpow', ← zpow_natCast (a / b) R, ← zpow_natCast (a / b) (k - 2 * R),
    ← zpow_natCast (a / b) k, mul_assoc, ← zpow_add₀ hx, ← zpow_add₀ hx]
  congr 2
  omega

theorem integralIdentityLeLog (h₀ : p.1 ≠ 0) (h : p.1.natAbs < p.2.natAbs) {z : A.M.F} {R : ℕ} (fin : A.IsFiniteStepGenerated z)
    (hz : IsIntegerStepWithin z R) {j : ℕ} {S : A.M.Sub (Fin (j + 1))} (hS : A.IsStepGenerated S)
    (le : S ≤ piSubspace fun i : Fin (j + 1) => z.step (R - i)) :
    d.integralMapDegreeDefect S (monomialRow p (j + 1)) ≤
      (j * ht p - R * Real.log |((p.2 / p.1 : ℚ) : ℝ)|) * FiniteMassSubmoduleSystem.rank (rationalImage (monomialRow p (j + 1)) S) +
      d.supportGtLog (subInProof_37 z R) (matrixInProof_110 (p.2 / p.1) R) (rationalImage (monomialRow p (j + 1)) S) + 3 * lamBinEntropy (2 * R + 1 + (j + 1)) := by
  have h₂ : p.2 ≠ 0 := fun e => by rw [e] at h; simp at h
  have a0 : (p.1 : ℚ) ≠ 0 := Int.cast_ne_zero.2 h₀
  have b0Impl : (p.2 : ℚ) ≠ 0 := Int.cast_ne_zero.2 h₂
  have small : |(p.1 : ℚ) / p.2| ≤ 1 := by
    rw [abs_div, div_le_one (abs_pos.2 b0Impl), ← Int.cast_abs, ← Int.cast_abs, Int.cast_le, Int.abs_eq_natAbs,
      Int.abs_eq_natAbs]
    exact_mod_cast h.le
  have q0 : (p.2 : ℚ) ^ j * ((p.1 : ℚ) / p.2) ^ R ≠ 0 := mul_ne_zero (pow_ne_zero _ b0Impl) (pow_ne_zero _ (div_ne_zero a0 b0Impl))
  have up := d.addBound_92 (t := matrixInProof_110 ((p.2 : ℚ) / p.1) R) (t' := monomialRow (atTopElim p) (j + 1)) (rootSub fin R)
    hS q0 (absPowTransLe small R (j + 1)) ((SubmoduleSystem.Sub.monoIdentity _ le).trans (stepBoundInProof_45 hz _ _))
    (by rw [show atTopElim p = ((p.1 : ℚ), (p.2 : ℚ)) from rfl, addEqMatrix_4 a0 b0Impl, sub_self, SubmoduleSystem.Sub.comapSubmoduleEqTop]; exact le_top)
  rw [← castRingHomEq, d.integralIdentityIdentity_4 hS, Fintype.card_fin, Fintype.card_fin] at up
  have differentiableOnEqExp : Real.log |(((p.2 : ℚ) ^ j * ((p.1 : ℚ) / p.2) ^ R : ℚ) : ℝ)| =
      j * ht p - R * Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
    have a1 : |(p.1 : ℝ)| ≠ 0 := abs_ne_zero.2 (Int.cast_ne_zero.2 h₀)
    have b1Impl : |(p.2 : ℝ)| ≠ 0 := abs_ne_zero.2 (Int.cast_ne_zero.2 h₂)
    rw [logIdentity_15 h]
    push_cast
    rw [abs_mul, abs_pow, abs_pow, abs_div, abs_div, Real.log_mul (pow_ne_zero _ b1Impl) (pow_ne_zero _ (div_ne_zero a1 b1Impl)),
      Real.log_pow, Real.log_pow, Real.log_div a1 b1Impl, Real.log_div b1Impl a1]
    ring
  rw [differentiableOnEqExp] at up
  linarith

theorem stepBoundInProof_13 {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) {v : Fin k} (h : E.existsIsUnitFactorial v = 1) (e : ℕ) :
    E.sections e ≤ piSubspace fun j : Fin e => (E.z v).step (E.R v - j) := by
  have hg : E.g v = 1 := by rw [E.cast v, h, intMatrixCast, Matrix.map_one Int.cast Int.cast_zero Int.cast_one]
  refine (iInf_le _ v).trans ?_
  rw [hg, matrixEqOne_3, SubmoduleSystem.Sub.matrixEqS]

theorem logBound_9 (R : ℕ) : (2 * R : ℕ) * (5 * lamBinEntropy (4 * R + 1)) ≤ 200 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [lamBinEntropy]
  have R1Impl : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have analyticAtInProof : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
  have hLNonneg : 0 ≤ Real.log (2 * ((4 * R + 1 : ℕ) : ℝ)) := Real.log_nonneg (by push_cast; linarith)
  have ModelSequenceOfBlowupsCondition : Real.log (2 * ((4 * R + 1 : ℕ) : ℝ)) ≤ 4 * Real.log (2 * R) := by
    rw [show (4 : ℝ) * Real.log (2 * R) = Real.log ((2 * R) ^ 4) by rw [Real.log_pow]; norm_num]
    refine Real.log_le_log (by positivity) ?_
    push_cast
    nlinarith [mul_le_mul R1Impl R1Impl zero_le_one (by linarith : (0 : ℝ) ≤ R)]
  simp only [lamBinEntropy]
  push_cast at hLNonneg ModelSequenceOfBlowupsCondition ⊢
  nlinarith [mul_le_mul_of_nonneg_left ModelSequenceOfBlowupsCondition (by positivity : (0 : ℝ) ≤ 10 * R * (4 * R + 1)),
    mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ R - 1) (by linarith : (0 : ℝ) ≤ R)) analyticAtInProof]

end IsCoprimePadicValIntTheory
end ArithmeticProofFramework
