module
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.PadicValIntLog
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ToTowerConstantsImpl

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction
namespace IsCoprimePadicValIntTheory
open ArithmeticGaussianGeometry BinaryForms
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) {p : ℤ × ℤ} (ν : CharZeroInjectiveCondition A) {𝔓 : Fin k → Finset Nat.Primes}

theorem coeffLeCard (hc : IsCoprime p.1 p.2) (hp : E.subalgebraMvPolynomial (atTopElim p)) (hd : Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w))
    (hν : ∀ v, Disjoint (𝔓 v) ν.supp) (j : ℕ) :
    d.degSupp ν (E.sections (j + 1)) - d.degSupp ν (E.sections j) + FiniteMassSubmoduleSystem.rank (E.sections j) * ht p - 2 * lamBinEntropy (2 * j + 1) +
      (∑ v, (E.R v - (E.z v).firstMoment) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ) *
        FiniteMassSubmoduleSystem.rank ((E.ringHomBound (atTopElim p)).step (E.sumR - j)) -
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.grpOverPrimes ℓ ((E.ringHomBound (atTopElim p)).step (E.sumR - j))
        ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) -
      d.integralMapDegreeDefect (E.sections (j + 1)) (monomialRow p (j + 1)) ≤ d.degSupp ν ((E.ringHomBound (atTopElim p)).step (E.sumR - j)) := by
  have hw := ArithmeticGaussianGeometry.finInProof E.toData E.fin
  have hvol := d.evalDistinctLeIntegralIdentity ν (monomialRow p (j + 1)) (hw (j + 1)) _
    ((Finset.disjoint_biUnion_left Finset.univ _ _).2 fun v _ => hν v)
  rw [addEqEvalDistinct E hp j, evalDistinctEqStep E hp j, Finset.sum_biUnion fun v _ w _ hvw => hd hvw] at hvol
  have hτ : (∑ v, (E.R v - (E.z v).firstMoment) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ) *
      FiniteMassSubmoduleSystem.rank ((E.ringHomBound (atTopElim p)).step (E.sumR - j)) - ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.grpOverPrimes ℓ ((E.ringHomBound (atTopElim p)).step
        (E.sumR - j)) ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.localImageDefect ℓ (monomialRow p (j + 1)) (E.sections (j + 1)) := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun ℓ _ => ?_
    have h := evalDistinctEqStep E hp j ▸ padicValIntBound_4 ℓ E d hp v (j + 1)
    nlinarith [Real.log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)]
  linarith [degSuppBound d ν hc (hw j)]

theorem infinitePlaceLeLogHeight (hc : IsCoprime p.1 p.2) (hp : E.subalgebraMvPolynomial (atTopElim p)) (hd : Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w))
    (hν : ∀ v, Disjoint (𝔓 v) ν.supp) (V : ℕ → ℝ)
    (hV : ∀ j < 2 * E.sumR, d.integralMapDegreeDefect (E.sections (j + 1)) (monomialRow p (j + 1)) ≤
      j * ht p * FiniteMassSubmoduleSystem.rank ((E.ringHomBound (atTopElim p)).step (E.sumR - j)) + V j + 3 * lamBinEntropy (4 * E.sumR + 1)) :
    d.degSupp ν (E.sections (2 * E.sumR)) + ht p * (radius (E.ringHomBound (atTopElim p)) ^ 2 - E.sumR ^ 2) +
      (E.sumR + (E.ringHomBound (atTopElim p)).firstMoment) * ∑ v, (E.R v - (E.z v).firstMoment) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ -
      200 * E.sumR ^ 2 * Real.log (2 * E.sumR) ≤
    ∑ v, ∑ ℓ ∈ 𝔓 v, A.logPadicValInt ℓ (E.u v p) (E.ringHomBound (atTopElim p)) (E.z v) + ∑ j ∈ Finset.range (2 * E.sumR), V j -
      d.suppLog ν (E.ringHomBound (atTopElim p)) := by
  set G := ∑ v, (E.R v - (E.z v).firstMoment) * ∑ ℓ ∈ 𝔓 v, (padicValInt ℓ (E.u v p) : ℝ) * Real.log ℓ
  set B : ℕ → ℝ := fun j => ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.grpOverPrimes ℓ ((E.ringHomBound (atTopElim p)).step (E.sumR - j))
    ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v))
  have hsum := Finset.sum_le_sum fun j (hj : j ∈ Finset.range (2 * E.sumR)) => show d.degSupp ν (E.sections (j + 1)) -
      d.degSupp ν (E.sections j) + ht p * (FiniteMassSubmoduleSystem.rank (E.sections j) - j * FiniteMassSubmoduleSystem.rank ((E.ringHomBound (atTopElim p)).step (E.sumR - j))) +
      G * FiniteMassSubmoduleSystem.rank ((E.ringHomBound (atTopElim p)).step (E.sumR - j)) - B j - V j - 5 * lamBinEntropy (4 * E.sumR + 1) ≤
        d.degSupp ν ((E.ringHomBound (atTopElim p)).step (E.sumR - j)) by
    have hj := Finset.mem_range.1 hj
    linarith [coeffLeCard d E ν hc hp hd hν j, hV j hj, monotoneInProof_4 (show 2 * j + 1 ≤ 4 * E.sumR + 1 by omega)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← Finset.sum_sub_distrib, Finset.sum_range_sub (fun j => d.degSupp ν (E.sections j)), ← Finset.sum_sub_distrib,
    rangeEqPow E hp, rangeEqAdd (onePointInfty E hp), Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hD := d.iocIdentity_2 ν (ArithmeticGaussianGeometry.imageSubset E.toData E.fin (atTopElim p)) (onePointInfty E hp)
  rw [iocEqRange_2 E.sumR (fun a => d.degSupp ν ((E.ringHomBound (atTopElim p)).step a))] at hD
  have h0 : d.degSupp ν (E.sections 0) = 0 := (congrArg _ (SubmoduleSystem.Sub.sIdentity_2 (E.sections 0) ⊥)).trans (d.subEqZero_9 ν)
  have hB : ∑ j ∈ Finset.range (2 * E.sumR), B j = ∑ v, ∑ ℓ ∈ 𝔓 v, A.logPadicValInt ℓ (E.u v p) (E.ringHomBound (atTopElim p)) (E.z v) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => (Finset.sum_comm).trans (Finset.sum_congr rfl fun ℓ _ => ?_)
    rw [← Finset.mul_sum, ArithmeticGaussianGeometry.logPadicValInt, ArithmeticGaussianGeometry.iocIdentity_3 ℓ (onePointInfty E hp) _ ((A.pl ℓ).integralIdentityIdentity _ (E.z v)).2.1,
      iocEqRange_2 E.sumR (fun a => A.grpOverPrimes ℓ ((E.ringHomBound (atTopElim p)).step a) _)]
  have hm := logBound_9 E.sumR
  push_cast at hm hsum
  linarith

theorem integralIdentityLeStep (hc : IsCoprime p.1 p.2) (hp : E.subalgebraMvPolynomial (atTopElim p)) {j : ℕ} (hj : j < 2 * E.sumR) :
    d.integralMapDegreeDefect (E.sections (j + 1)) (monomialRow p (j + 1)) ≤
      j * ht p * FiniteMassSubmoduleSystem.rank ((E.ringHomBound (atTopElim p)).step (E.sumR - j)) + 0 + 3 * lamBinEntropy (4 * E.sumR + 1) := by
  have h := integralIdentityLeEvalDistinct_2 d hc (ArithmeticGaussianGeometry.finInProof E.toData E.fin (j + 1))
  rw [evalDistinctEqStep E hp j] at h
  linarith [monotoneInProof_4 (show j + 2 ≤ 4 * E.sumR + 1 by omega), valueNonneg_22 (j + 2)]

theorem integralIdentityLeStep_2 (hp : E.subalgebraMvPolynomial (atTopElim p)) {v : Fin k} (hvImpl : E.existsIsUnitFactorial v = 1) (h : p.1.natAbs < p.2.natAbs) {j : ℕ}
    (hj : j < 2 * E.sumR) :
    d.integralMapDegreeDefect (E.sections (j + 1)) (monomialRow p (j + 1)) ≤ j * ht p * FiniteMassSubmoduleSystem.rank ((E.ringHomBound (atTopElim p)).step (E.sumR - j)) +
      (d.supportGtLog (subInProof_37 (E.z v) (E.R v)) (matrixInProof_110 (p.2 / p.1) (E.R v)) ((E.ringHomBound (atTopElim p)).step (E.sumR - j)) -
        FiniteMassSubmoduleSystem.rank ((E.ringHomBound (atTopElim p)).step (E.sumR - j)) * (E.R v * Real.log |((p.2 / p.1 : ℚ) : ℝ)|)) +
      3 * lamBinEntropy (4 * E.sumR + 1) := by
  have h₀ : p.1 ≠ 0 := by simpa [SupportMonomialDataMatrixDegData.u, hvImpl] using valueNeZero_23 E hp v
  have hle := integralIdentityLeLog d h₀ h (E.fin v) (E.int v)
    (ArithmeticGaussianGeometry.finInProof E.toData E.fin (j + 1)) (stepBoundInProof_13 E hvImpl (j + 1))
  rw [evalDistinctEqStep E hp j] at hle
  have hR : E.R v ≤ E.sumR := Finset.single_le_sum (fun w _ => Nat.zero_le (E.R w)) (Finset.mem_univ v)
  linarith [monotoneInProof_4 (show 2 * E.R v + 1 + (j + 1) ≤ 4 * E.sumR + 1 by omega)]

theorem rangeEqLog {y : A.M.F} {R' : ℕ} (hy : IsIntegerStepWithin y R') (z : A.M.F) (R : ℕ) (x : ℚ) :
    ∑ j ∈ Finset.range (2 * R'), (d.supportGtLog (subInProof_37 z R) (matrixInProof_110 x R) (y.step (R' - j)) -
      FiniteMassSubmoduleSystem.rank (y.step (R' - j)) * (R * Real.log |(x : ℝ)|)) =
    d.logBound_16 y z R' R x - (R' + y.firstMoment) * ((R - z.firstMoment) * Real.log |(x : ℝ)|) := by
  rw [ArakelovDegree.logBound_16, iocEqRange_2 R' (fun a => d.supportGtLog (subInProof_37 z R) (matrixInProof_110 x R) (y.step a) -
      FiniteMassSubmoduleSystem.rank (y.step a) * (z.firstMoment * Real.log |(x : ℝ)|)), ← rangeEqAdd hy, Finset.sum_mul,
    eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

end IsCoprimePadicValIntTheory
end ArithmeticProofFramework
