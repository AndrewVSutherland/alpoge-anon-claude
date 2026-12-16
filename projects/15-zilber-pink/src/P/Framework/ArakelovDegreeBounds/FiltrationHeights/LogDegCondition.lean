module

public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.EHp

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} {k : ℕ}
theorem finInProof (E : BinaryForms.Data A.M k) (h : ∀ v, A.IsFiniteStepGenerated (E.z v)) (e : ℕ) : A.IsStepGenerated (E.sections e) := by
  exact (E.submoduleSystem_2 (fun v => (h v).2) 0 e).2
theorem massInProof (E : BinaryForms.Data A.M k) (h : ∀ v, A.IsFiniteStepGenerated (E.z v)) {p : ℚ × ℚ} (hp : p ≠ 0) :
    A.IsFiniteStepGenerated ((E.h A.mass).fiber p) := by
  refine IsFiniteStepGenerated.totalDegreeEqC (E.rangeGtIsSaturated.image fun b => b.fiber p) ?_
    fun a => Or.inr (Or.inr ⟨_, ⟨a, rfl⟩, rfl⟩)
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  simpa only [E.isSaturatedIdentity _ hp] using subInProof_16 _ (E.submoduleSystem_2 (fun v => (h v).2) _ _).1
theorem imageSubset (E : BinaryForms.Data A.M k) (h : ∀ v, A.IsFiniteStepGenerated (E.z v)) (p : ℚ × ℚ) : A.IsFiniteStepGenerated (E.ringHomBound p) := by
  by_cases hp : E.subalgebraMvPolynomial p
  · refine (massInProof E h hp.1).subBound_6 fun a => Or.inr (Or.inr ⟨a, ?_⟩)
    rw [E.stepEqComapDistinct hp]
    exact E.isSaturatedIdentity_2 _ hp
  · simpa [BinaryForms.Data.ringHomBound, hp] using IsFiniteStepGenerated.aevalIff
theorem SupportMonomialDataMatrixDegData.existsResInt (E : SupportMonomialDataMatrixDegData A k) (P : Nat.Primes)
    (h : Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ E.existsIsUnitFactorial v 0 0 * E.existsIsUnitFactorial w 0 1 - E.existsIsUnitFactorial v 0 1 * E.existsIsUnitFactorial w 0 0) :
    ∃ E', E.ResCondition P E' := by
  refine ⟨⟨(Int.castRingHom (AlgebraicClosureZMod P)).mapMatrix ∘ E.existsIsUnitFactorial, fun v => ?_, ?_, A.reduceFiltration P ∘ E.z,
    E.R, fun v => supportMonomialRes P (E.int v)⟩,
    fun _ => rfl, fun _ => rfl, rfl⟩
  · rw [Function.comp_apply, ← RingHom.map_det, E.one, map_one]
    exact one_ne_zero
  · intro v w hvw heq
    refine h hvw ((CharP.intCast_eq_zero_iff (AlgebraicClosureZMod P) P _).1 ?_)
    simpa [sub_eq_zero] using heq
theorem resBound (E : SupportMonomialDataMatrixDegData A k) (P : Nat.Primes) (E' : BinaryForms.Data (A.res P).M k) (h : E.ResCondition P E')
    (e : ℕ) :
    A.red P (E.sections e) ≤ E'.sections e := by
  exact RedDisjointEmptyLeftTheory.resBound E h e
end ArithmeticGaussianGeometry

namespace ArakelovDegree
open ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (C : ℝ)

def LogCondition_6 : Prop := ∀ {k} (E : SupportMonomialDataMatrixDegData A k) (ν : CharZeroInjectiveCondition A) (e : ℕ), 2 * E.sumR ≤ e →
  ∑ v, -d.suppLog ν (E.z v) - C * e ^ 2 * Real.log (2 * E.H * e) ≤ d.degSupp ν (E.sections e)
def LogDegCondition : Prop := ∀ {k} (E : SupportMonomialDataMatrixDegData A k) (e : ℕ), e ≤ 2 * E.sumR + 1 → 1 ≤ E.sumR →
  ∑ v, -d.D (E.z v) - C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) ≤ d.deg (E.sections e) ∧
  ∃ δ : Nat.Primes → ℝ, (∀ P, 0 ≤ δ P) ∧
    (∀ s : Finset Nat.Primes, ∑ P ∈ s, δ P * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) ∧
    ∀ P (E' : BinaryForms.Data (A.res P).M k), E.ResCondition P E' → FiniteMassSubmoduleSystem.rank (E'.sections e) - FiniteMassSubmoduleSystem.rank (E.sections e) ≤ δ P

private theorem logBound_121 {C C' : ℝ} (h : C ≤ C') (H m : ℕ) :
    C * m ^ 2 * Real.log (2 * H * m) ≤ C' * m ^ 2 * Real.log (2 * H * m) := by
  gcongr
  exact_mod_cast Real.log_natCast_nonneg (2 * H * m)
theorem atTopLogCondition : ∀ᶠ C in atTop, d.LogCondition_6 C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E ν e he
  linarith [RedDisjointEmptyLeftTheory.logBound_59 E d ν he, logBound_121 hC E.H e]
private theorem logBound_49 {C : ℝ} (hC : 90 ≤ C) {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) (hR : 1 ≤ E.sumR) {e : ℕ}
    (he : e ≤ 2 * E.sumR + 1) (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.localImageDefect P (RedDisjointEmptyLeftTheory.generalTypeAdjoin E e) (RedDisjointEmptyLeftTheory.numMemSpan E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) := by
  have := RedDisjointEmptyLeftTheory.logLeDeg E d hR he s
  rw [Finset.sum_neg_distrib] at this
  linarith [d.nonpos _ (finInProof E.toData E.fin e), logBound_121 hC E.H E.sumR]
theorem atTopInProof_5 : ∀ᶠ C in atTop, d.LogDegCondition C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E e he hR
  refine ⟨?_, fun P => A.localImageDefect P (RedDisjointEmptyLeftTheory.generalTypeAdjoin E e) (RedDisjointEmptyLeftTheory.numMemSpan E e),
    fun P => ENNReal.toReal_nonneg, logBound_49 d hC E hR he,
    fun P E' h => RedDisjointEmptyLeftTheory.subBound_10 E d h e⟩
  have := RedDisjointEmptyLeftTheory.logLeDeg E d hR he ∅
  simp only [Finset.sum_empty, add_zero] at this
  linarith [logBound_121 hC E.H E.sumR]
theorem atTopInProof_10 : ∀ᶠ C in atTop, d.EvalPrimesCondition C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E
  refine ⟨RedDisjointEmptyLeftTheory.evalInProof_2 E, RedDisjointEmptyLeftTheory.evalNonnegInProof E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => RedDisjointEmptyLeftTheory.powEqEval E h hp hp',
      fun p hp => RedDisjointEmptyLeftTheory.distIdentity_31 E h hp⟩⟩
  refine (Finset.sum_le_sum fun P _ => mul_le_mul_of_nonneg_right (RedDisjointEmptyLeftTheory.evalLeRange E d P)
    (Real.log_natCast_nonneg _)).trans ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun j hj => by
    simp at hj; exact logBound_49 d hC E (by omega) (by omega) s).trans ?_
  simp [mul_add]
end ArakelovDegree
end ArithmeticProofFramework
