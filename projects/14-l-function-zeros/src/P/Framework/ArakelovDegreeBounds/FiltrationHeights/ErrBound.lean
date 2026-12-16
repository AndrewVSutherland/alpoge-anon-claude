module

public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.ExistsLogCard
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.TruncTerm
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MeasureLeScalarColumnImage
import P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace ResTrivTheory
open RadialMetricAction ArithmeticGaussianGeometry BinaryForms
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) {p : ℤ × ℤ}

theorem rangeIdentity_70 (hp : IsCoprime p.1 p.2) : d.D (E.saturatedFiltration.fiber (atTopElim p)) =
    ∑ j ∈ Finset.range (2 * E.sumR), -d.deg ((E.saturatedFiltration.fiber (atTopElim p)).step (E.sumR - j)) := by
  have h0 := zModNeZero_3 ℚ hp
  rw [← d.trivIdentity, d.iocIdentity_2 (y := E.saturatedFiltration.fiber (atTopElim p)) _ (massInProof _ E.fin h0) (E.onePointInfty h0),
    RedDisjointEmptyLeftTheory.iocEqRange E.sumR fun a => d.degSupp (CharZeroInjectiveCondition.triv A) ((E.saturatedFiltration.fiber (atTopElim p)).step a),
    ← Finset.sum_neg_distrib]
  simp only [d.trivEqDeg]

theorem onePointLeCard (hp : IsCoprime p.1 p.2) {P : Nat.Primes} (E' : KillingFormToSubmoduleCondition E P) :
    dist (A.reduceFiltration P (E.saturatedFiltration.fiber (atTopElim p))) (E'.1.saturatedFiltration.fiber (p.1, p.2)) ^ 2 ≤
      4 * E.sumR * ∑ j ∈ Finset.range (2 * E.sumR),
        RealValuedLattice.rankDistance (A.red P ((E.saturatedFiltration.fiber (atTopElim p)).step (E.sumR - j)))
          ((E'.1.saturatedFiltration.fiber (p.1, p.2)).step (E.sumR - j)) := by
  set x := A.reduceFiltration P (E.saturatedFiltration.fiber (atTopElim p))
  set y := E'.1.saturatedFiltration.fiber (p.1, p.2)
  have hx : StepLogCondition x 1 E.sumR := resInProof_11 P (supportMonomialIff.2 (E.onePointInfty (zModNeZero_3 ℚ hp)))
  have hy : StepLogCondition y 1 E.sumR := dataEq E E' ▸ supportMonomialIff.2 (E'.1.onePointInfty (zModNeZero_3 _ hp))
  have mean : x.firstMoment = y.firstMoment := by
    rw [ArithmeticGaussianGeometry.resIdentity_2, E.sumIdentity_3 (p := atTopElim p) (zModNeZero_3 ℚ hp),
      E'.1.sumIdentity_3 (zModNeZero_3 _ hp)]
    simp only [E'.2.2.1, ArithmeticGaussianGeometry.resIdentity_2]
  have int := integralEqIoc one_pos (r := E.sumR) (f := fun a => RealValuedLattice.rel (x.step a) (y.step a))
    (fun a => by rw [hx.1 a, hy.1 a]) (fun a ha => by
      simp [hx.existsComputableEffectiveCase.low a (by linarith), hy.existsComputableEffectiveCase.low a (by linarith), RealValuedLattice.rel])
    (fun a ha => by
      simp [hx.existsComputableEffectiveCase.high a (by linarith), hy.existsComputableEffectiveCase.high a (by linarith), RealValuedLattice.rel])
  have key := (L2Filtration.distLeMeasure hx.existsComputableEffectiveCase hy.existsComputableEffectiveCase).1
  simp only [L2Filtration.measureEqRel mean, int, one_mul, mul_one] at key
  rw [RedDisjointEmptyLeftTheory.iocEqRange E.sumR fun a => RealValuedLattice.rel (x.step a) (y.step a), ← mul_assoc,
    show (2 : ℝ) * E.sumR * 2 = 4 * E.sumR by ring] at key
  exact key.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ => RealValuedLattice.relBound_10 _ _) (by positivity))

theorem factorialBound_2 {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (hC : 16 * C₀ + 416 ≤ C) (p : ℤ × ℤ) :
    2 * (2 * E.sumR * existsLogCard d E C₀ p) ≤ d.logInProof_14 C E p := by
  have hS : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => d.valueNonneg_4 (E.fin v)
  have hh := valueNonneg_2 p
  have hR : 0 ≤ (E.sumR : ℝ) := Nat.cast_nonneg _
  have hL : 0 ≤ Real.log (2 * E.H * (E.sumR + 1)) := by exact_mod_cast Real.log_natCast_nonneg _
  have hnGe : Real.log (2 * E.H * E.sumR) ≤ Real.log (2 * E.H * (E.sumR + 1)) := by
    rcases (Nat.zero_le (2 * E.H * E.sumR)).eq_or_lt with h | h
    · rw [show (2 * E.H * E.sumR : ℝ) = 0 by exact_mod_cast h.symm, Real.log_zero]; exact hL
    · exact Real.log_le_log (by exact_mod_cast h) (by gcongr; linarith)
  simp only [existsLogCard, algebraMapIdentity, ArakelovDegree.logInProof_14]
  nlinarith [mul_le_mul_of_nonneg_left hnGe (by positivity : 0 ≤ C₀ * E.sumR ^ 3 * (2 * E.sumR + 1)),
    mul_nonneg (mul_nonneg h₀ (pow_nonneg hR 2)) hL, mul_nonneg (pow_nonneg hR 3) hL,
    mul_nonneg hR hS, mul_nonneg (pow_nonneg hR 4) hh, mul_nonneg (pow_nonneg hR 3) hh,
    mul_nonneg (pow_nonneg hR 2) hS, mul_nonneg (mul_nonneg h₀ (pow_nonneg hR 4)) hL,
    mul_nonneg (pow_nonneg hR 4) hL, mul_nonneg hR hh, mul_nonneg (pow_nonneg hR 2) hh,
    mul_nonneg (pow_nonneg hR 2) hL, mul_nonneg hR hL, mul_nonneg h₀ hL]

theorem errBound {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (gam : d.LogDegCondition C₀) (hC : 16 * C₀ + 416 ≤ C)
    (hp : IsCoprime p.1 p.2) : d.D (E.saturatedFiltration.fiber (atTopElim p)) ≤ d.logInProof_14 C E p ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ d.logInProof_14 C E p) ∧
      ∀ P (E' : Data (A.res P).M k), E.ResCondition P E' →
        dist (A.reduceFiltration P (E.saturatedFiltration.fiber (atTopElim p))) (E'.saturatedFiltration.fiber (p.1, p.2)) ^ 2 ≤ 4 * E.sumR * err P := by
  let ε (j : ℕ) := if h : j < 2 * E.sumR then (stepGt_13 d E gam hp h).choose else 0
  have tr : ∀ j ∈ Finset.range (2 * E.sumR), SubResPrimesWordData d ((E.saturatedFiltration.fiber (atTopElim p)).step (E.sumR - j))
      (fun P (E' : KillingFormToSubmoduleCondition E P) => (E'.1.saturatedFiltration.fiber (p.1, p.2)).step (E.sumR - j)) (ε j) (existsLogCard d E C₀ p) :=
    fun j hj => by
      rw [Finset.mem_range] at hj; simpa [ε, hj] using (stepGt_13 d E gam hp hj).choose_spec
  have total := factorialBound_2 d E h₀ hC p
  have count : ∑ _j ∈ Finset.range (2 * E.sumR), existsLogCard d E C₀ p = 2 * E.sumR * existsLogCard d E C₀ p := by simp
  have hD : d.D (E.saturatedFiltration.fiber (atTopElim p)) ≤ 2 * E.sumR * existsLogCard d E C₀ p :=
    rangeIdentity_70 d E hp ▸ count ▸ Finset.sum_le_sum fun j hj => (tr j hj).degBoundInProof_11
  have hFactorialIdentity : 0 ≤ d.D (E.saturatedFiltration.fiber (atTopElim p)) := d.valueNonneg_4 (massInProof _ E.fin (zModNeZero_3 ℚ hp))
  refine ⟨by linarith, fun P => 2 * ∑ j ∈ Finset.range (2 * E.sumR), ε j P,
    fun P => mul_nonneg zero_le_two (Finset.sum_nonneg fun j hj => (tr j hj).nonneg P), fun s => ?_,
    fun P E' hEImpl => (onePointLeCard E hp ⟨E', hEImpl⟩).trans ?_⟩
  · calc _ = 2 * ∑ j ∈ Finset.range (2 * E.sumR), ∑ P ∈ s, ε j P * Real.log P := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
      _ ≤ _ := by linarith [(Finset.sum_le_sum fun j hj => (tr j hj).infinitePlaceLeLogHeight s).trans_eq count]
  · simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left ((tr j hj).isOpenMemTarget P ⟨E', hEImpl⟩) (by positivity)

end ResTrivTheory
end ArithmeticProofFramework
