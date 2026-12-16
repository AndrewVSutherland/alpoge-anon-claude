import P.LocalDegreesAtPrimes.LipschitzStepBounds.PadicValIntPrimes
import P.LocalDegreesAtPrimes.LipschitzStepBounds.FactorizationSumSubtypeOfMem
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SIdentity2
import P.LocalDegreesAtPrimes.LipschitzStepBounds.RelGrpOver

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValuationSubringMvPolynomial
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry RadialMetricAction RealValuedLattice
open ArithmeticProofFramework.Ultralimits.IndepCondition (valueEqZero_7)

theorem eNNRealToRealMonoLe_3 {A : ArithmeticGaussianGeometry} (ℓ : Nat.Primes) {φ φ' : ℝ} (hφ : 0 ≤ φ) (h : φ ≤ φ')
    (U U' : A.M.Sub Unit) : AddNeTopToRealLeAddTheory.relGrpOver_5 ℓ φ U U' ≤ AddNeTopToRealLeAddTheory.relGrpOver_5 ℓ φ' U U' :=
  ENNReal.toReal_mono (AddNeTopToRealLeAddTheory.relDistinct_4 (A.isPure_and_localRank_eq_rank ℓ U).1.2.1 (hφ.trans h) _)
    ((A.pl ℓ).T.relBound _ (StrictSupLeSupRightTheory.shiftMonotoneLe h _))

theorem qNotMem {q : Nat.Primes} {m : ℕ} (h : ¬ (q : ℕ) ∣ m) : q ∉ valueEqZero_7 m := fun hq =>
  h (Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 hq))

theorem logBound_430 {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (q : Nat.Primes) {U U' : A.M.Sub Unit}
    (hU : A.IsStepGenerated U)
    (hU' : A.IsStepGenerated U') {s : Finset Nat.Primes} (hs : q ∉ s) :
    ∑ ℓ ∈ s, Real.log ℓ * A.localJoinDefect ℓ U U' ≤ boundConditionPrimesLog A q U U' := by
  have h : Real.log q * A.localJoinDefect q U U' + ∑ ℓ ∈ s, Real.log ℓ * A.localJoinDefect ℓ U U' ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ U U' := by
    have h' := (AddNeTopToRealLeAddTheory.summableGtLog_3 d hU hU').sum_le_tsum (insert q s) fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rw [Finset.sum_insert hs] at h'
    exact h'
  unfold boundConditionPrimesLog BoundCondition.primesLog_3
  linarith

theorem logBound_231 {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ)
    {U U' : A.M.Sub Unit}
    (hU : A.IsStepGenerated U) (hU' : A.IsStepGenerated U') :
    Real.log m * φ * rel U U' - BoundCondition.logRel A m φ U U' ≤ ∑ ℓ ∈ valueEqZero_7 m,
        Real.log ℓ * A.localJoinDefect ℓ U U' := by
  rw [sub_le_iff_le_add', BoundCondition.SumSubtypeOfMemLogNatEqSumTheory.logIdentity_13]
  simp only [BoundCondition.logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact BoundCondition.SumSubtypeOfMemLogNatEqSumTheory.infinitePlaceLeC fun ℓ =>
    AddNeTopToRealLeAddTheory.relLeAdd ℓ d (BoundCondition.SumSubtypeOfMemLogNatEqSumTheory.factorizationNonneg hφ ℓ) hU hU'

theorem hUUnfold : PrimesSubCondition := by
  intro A d q U U' hU hU'
  refine ⟨fun m φ φ' hφ hle => ?_, fun m φ V hφ hq => ?_, fun ι _ m φ hφ hq hcop => ?_⟩
  · unfold BoundCondition.logRel
    exact BoundCondition.SumSubtypeOfMemLogNatEqSumTheory.infinitePlaceLeC fun ℓ => eNNRealToRealMonoLe_3 ℓ (BoundCondition.SumSubtypeOfMemLogNatEqSumTheory.factorizationNonneg hφ ℓ)
      (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) U U'
  · have hs := logBound_430 d q hU hU' (qNotMem hq)
    have hsup : BoundCondition.logRel A m φ (U ⊔ U') V ≤
        BoundCondition.logRel A m φ U V + BoundCondition.logRel A m φ U' V + ∑ ℓ ∈ valueEqZero_7 m,
            Real.log ℓ * A.localJoinDefect ℓ U U' := by
      simp only [BoundCondition.logRel, ← Finset.sum_add_distrib, ← mul_add]
      exact BoundCondition.SumSubtypeOfMemLogNatEqSumTheory.infinitePlaceLeC fun ℓ =>
        AddNeTopToRealLeAddTheory.addBound_76 ℓ d (BoundCondition.SumSubtypeOfMemLogNatEqSumTheory.factorizationNonneg hφ ℓ) hU hU' V
    have hinf : BoundCondition.logRel A m φ V (U ⊓ U') ≤
        BoundCondition.logRel A m φ V U + BoundCondition.logRel A m φ V U' + ∑ ℓ ∈ valueEqZero_7 m,
            Real.log ℓ * A.localJoinDefect ℓ U U' := by
      simp only [BoundCondition.logRel, ← Finset.sum_add_distrib, ← mul_add]
      exact BoundCondition.SumSubtypeOfMemLogNatEqSumTheory.infinitePlaceLeC fun ℓ =>
        AddNeTopToRealLeAddTheory.addBound_75 ℓ d (BoundCondition.SumSubtypeOfMemLogNatEqSumTheory.factorizationNonneg hφ ℓ) hU hU' V
    exact ⟨by linarith, by linarith⟩
  · classical
    have disjointSpan : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) fun f => valueEqZero_7 (m f) :=
        fun f _ f' _ ne =>
      Finset.disjoint_left.2 fun ℓ hℓ hDecIdentity => Finset.disjoint_left.1 (hcop ne).disjoint_primeFactors
        (Finset.mem_subtype.1 hℓ) (Finset.mem_subtype.1 hDecIdentity)
    have hq' : q ∉ Finset.univ.biUnion fun f => valueEqZero_7 (m f) := by
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
      exact fun f => qNotMem (hq f)
    refine (Finset.sum_le_sum fun f _ => logBound_231 d (hφ f) hU hU').trans ?_
    rw [← Finset.sum_biUnion disjointSpan]
    exact logBound_430 d q hU hU' hq'

end Arithmetic.E.ValuationSubringMvPolynomial
