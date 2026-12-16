module

public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.PrimesIsCoprimeCondition
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.ExistsIdealMvPolynomial
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SchemeSetting

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace ArithmeticProofFramework
namespace FromColsSubTheory
open RadialMetricAction ArithmeticGaussianGeometry Matrix
variable {A : ArithmeticGaussianGeometry}

theorem logIdentity_27 {k : ℕ} (E : BinaryForms.Data A.M k) (fin : ∀ v, A.IsFiniteStepGenerated (E.z v)) (l : Fin k → ℤ × ℤ)
    (prim : ∀ v, IsCoprime (l v).1 (l v).2) (mvPolynomialIffEval : ∀ v, E.g v 0 = ![((l v).1 : ℚ), (l v).2]) :
    ∃ E' : SupportMonomialDataMatrixDegData A k, (∀ v, E'.g v 0 = E.g v 0) ∧ E'.z = E.z ∧ E'.R = E.R ∧
      ∀ v p, E'.u v p = (l v).1 * p.1 + (l v).2 * p.2 := by
  choose s t hst using prim
  let existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![(l v).1, (l v).2; -t v, s v]
  have one : ∀ v, (existsIsUnitFactorial v).det = 1 := fun v => by
    rw [Matrix.det_fin_two_of]; linear_combination hst v
  have row : ∀ v j, intMatrixCast ℚ (existsIsUnitFactorial v) 0 j = E.g v 0 j := fun v j => by
    rw [mvPolynomialIffEval v]; fin_cases j <;> rfl
  have hdetImpl : ∀ v, (intMatrixCast ℚ (existsIsUnitFactorial v)).det ≠ 0 := fun v => by
    rw [intMatrixCast, ← Int.cast_det, one]; simp
  refine ⟨⟨⟨fun v => intMatrixCast ℚ (existsIsUnitFactorial v), hdetImpl, fun v w hvw => by simpa only [row] using E.pairwise_point_ne hvw,
    E.z, E.R, E.int⟩, existsIsUnitFactorial, fun _ => rfl, one, fin, _, fun v =>
      Finset.le_sup (f := fun v => maxEntryNatAbs (existsIsUnitFactorial v)) (Finset.mem_univ v)⟩,
    fun v => funext (row v), rfl, rfl, fun v p => by simp [SupportMonomialDataMatrixDegData.u, existsIsUnitFactorial]⟩

structure SubIffFamCondition (a b c : ℕ) (E : BinaryForms.Data A.M 4) (R₀ R₁ : ℕ) (ν : CharZeroInjectiveCondition A) : Prop where
  a_pos : 1 ≤ a
  le : a ≤ b
  add : a + b = c
  isRelPrimeBind : Nat.Coprime a b
  hOneBound_12 : 1 ≤ R₀
  hOneBound_11 : 1 ≤ R₁
  fin : ∀ v, A.IsFiniteStepGenerated (E.z v)
  range : E.R = ![R₀, R₀, R₀, R₁]
  mvPolynomialIffEval : (fun v => E.g v 0) = ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]]
  off : ∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)

namespace SubIffFamCondition
variable {a b c : ℕ} {E : BinaryForms.Data A.M 4} {R₀ R₁ : ℕ} {ν : CharZeroInjectiveCondition A} (h : SubIffFamCondition a b c E R₀ R₁ ν)
include h

theorem dEqAdd : E.sumR = 3 * R₀ + R₁ := by
  simp [BinaryForms.Data.sumR, h.range, Fin.sum_univ_four]; omega

theorem valueNeZero_44 : a ≠ 0 := by have := h.a_pos; omega

theorem aevalNeZero_9 : b ≠ 0 := by have := h.a_pos; have := h.le; omega

theorem algebraMapDistinct_2 : c ≠ 0 := by have := h.a_pos; have := h.add; omega

theorem coprimeInProof_3 : Nat.Coprime a c := by
  rw [← h.add, Nat.coprime_self_add_right]; exact h.isRelPrimeBind

theorem coprimeInProof_2 : Nat.Coprime b c := by
  rw [← h.add, Nat.coprime_add_self_right]; exact h.isRelPrimeBind.symm

theorem rangeInt : BinaryForms.IsIntegerStepWithin (E.z 3) R₁ := by simpa [h.range] using E.int 3

theorem int (v : Fin 3) : BinaryForms.IsIntegerStepWithin (E.z v.castSucc) R₀ := by
  have hvImpl := E.int v.castSucc
  fin_cases v <;> simpa [h.range] using hvImpl

theorem disjointImpl {u : ℕ} (hu : u ∣ a * b * c * (a + c)) (minimalPeriodInProof : u ≠ 0) :
    Disjoint (idealNeZero u) ν.supp :=
  Finset.disjoint_left.2 fun ℓ hℓ hν => h.off ℓ hν (((asIdealIff minimalPeriodInProof).1 hℓ).trans hu)

theorem aPosSupportMonomial : E.subalgebraMvPolynomial (1, -1) := by
  refine ⟨by simp, fun v => ?_⟩
  have hc : (0 : ℚ) < c := by exact_mod_cast Nat.pos_of_ne_zero h.algebraMapDistinct_2
  rw [BinaryForms.Data.natDegreeNeEval, congrFun h.mvPolynomialIffEval v]
  fin_cases v <;> simp; linarith

theorem aevalEqZero_3 (d : ArakelovDegree A) {C : ℝ} (hC : d.PrimesIsCoprimeCondition C) :
    d.degSupp ν (E.sections (2 * E.sumR)) +
        Real.log c * ((E.sumR + ∑ v, (E.z v).firstMoment) * (R₁ - (E.z 3).firstMoment)) ≤
      -d.suppLog ν (E.ringHomBound (1, -1)) + Real.log c * radius (E.z 3).shiftByNegFirstMoment * radius (E.ringHomBound (1, -1)).shiftByNegFirstMoment +
        Real.log 2 * (R₁ * E.sumR) + C * E.sumR ^ 2 * Real.log (2 * E.sumR) := by
  have hc : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero h.algebraMapDistinct_2
  have hu0 : a + c ≠ 0 := by have := h.algebraMapDistinct_2; omega
  obtain ⟨E', hg, hz, hR, hu⟩ :=
    logIdentity_27 E h.fin ![(1, 0), (-1, 1), (0, 1), ((c : ℤ), -(a : ℤ))]
    (fun v => by
      fin_cases v
      exacts [isCoprime_one_left, isCoprime_one_right, isCoprime_one_right,
        (Nat.isCoprime_iff_coprime.2 h.coprimeInProof_3.symm).neg_right])
    (fun v => by rw [congrFun h.mvPolynomialIffEval v]; fin_cases v <;> simp)
  have hoff := h.aPosSupportMonomial
  obtain ⟨hoff', hSLeUniv⟩ := hpDataEq (D' := E'.toData) hg hz hR hoff
  have hCoeffInProof_16 := lamIdentityIInfCongrEq (D' := E'.toData) hg hz hR (2 * E.sumR)
  have hCardLeR : E'.sumR = E.sumR := by simp only [BinaryForms.Data.sumR, hR]
  have hq : atTopElim (1, -1) = (1, -1) := by simp [atTopElim]
  have hFinrankIdentity : ht ((1 : ℤ), (-1 : ℤ)) = 0 := by simp [ht]
  let P : Fin 4 → Finset Nat.Primes := ![∅, ∅, ∅, idealNeZero (a + c)]
  have pairInProof_27 : Pairwise fun v w => Disjoint (P v) (P w) := by
    intro v w hvw
    fin_cases v <;> fin_cases w <;> simp [P] at hvw ⊢
  have hdisj : ∀ v, Disjoint (P v) ν.supp := by
    intro v
    fin_cases v <;> first
      | exact Finset.disjoint_empty_left _
      | exact h.disjointImpl (dvd_mul_left _ _) hu0
  have key := (hC E' (1, -1) ν P isCoprime_one_left (by rw [hq]; exact hoff') pairInProof_27 hdisj).1
  rw [hq, hSLeUniv, hCardLeR, hCoeffInProof_16, hz, hR, hFinrankIdentity, zero_mul, add_zero] at key
  set y := E.ringHomBound ((1 : ℚ), (-1 : ℚ)) with hy
  have hu3 : E'.u 3 (1, -1) = ((a + c : ℕ) : ℤ) := by rw [hu]; simp; omega
  have hR3 : E.R 3 = R₁ := by rw [h.range]; rfl
  have hLogEqLogNonneg_26 : ∀ u, padicValIntLog ∅ u = 0 := fun _ => Finset.sum_empty
  have hAddEqLog_2 : padicValIntLog (idealNeZero (a + c)) ((a + c : ℕ) : ℤ) = Real.log (a + c : ℕ) := by
    simp only [padicValIntLog, ← logIdentity_18 hu0, mul_comm]
  simp only [Fin.sum_univ_four, P, Matrix.cons_val, hu3, hAddEqLog_2, hR3, hLogEqLogNonneg_26, Finset.sum_empty,
    mul_zero, zero_add, ← mvPolynomialEqIco hu0] at key
  have hIsIntegralIdentity_2 : BinaryForms.IsIntegerStepWithin y E.sumR := by rw [hy, ← E.stepIdentityUnusedVariablesEq hoff]; exact E.onePointInfty hoff.1
  have hByIdentity_218 : y.firstMoment = ∑ v, (E.z v).firstMoment := by
    rw [hy, ← E.stepIdentityUnusedVariablesEq hoff]; exact E.sumIdentity_3 hoff.1
  have hP : 0 ≤ ((E.sumR : ℝ) + y.firstMoment) * ((R₁ : ℝ) - (E.z 3).firstMoment) :=
    mul_nonneg (by linarith [(abs_le.1 (rBound_5 hIsIntegralIdentity_2)).1])
      (by linarith [(abs_le.1 (rBound_5 h.rangeInt)).2])
  have hG := (abs_le.1 (mvPolynomialLog (Int.natCast_ne_zero.2 hu0) y (E.z 3))).2
  rw [Int.cast_natCast, Nat.abs_cast] at hG
  have hN : 0 ≤ radius (E.z 3).shiftByNegFirstMoment * radius y.shiftByNegFirstMoment := mul_nonneg (valueNonneg _) (valueNonneg _)
  have hL1Impl : Real.log c ≤ Real.log (a + c : ℕ) :=
    Real.log_le_log hc (by exact_mod_cast (show c ≤ a + c by omega))
  have hL2 : Real.log (a + c : ℕ) ≤ Real.log 2 + Real.log c := by
    rw [← Real.log_mul two_ne_zero hc.ne']
    refine Real.log_le_log (by positivity) ?_
    have := h.le; have := h.add
    exact_mod_cast (show a + c ≤ 2 * c by omega)
  rw [← hByIdentity_218]
  linarith [mul_le_mul_of_nonneg_right hL1Impl hP, mul_le_mul_of_nonneg_right hL2 hN,
    mul_le_mul_of_nonneg_left (mul_le_mul (rBound_2 h.rangeInt) (rBound_2 hIsIntegralIdentity_2) (valueNonneg _)
      (Nat.cast_nonneg _)) (Real.log_nonneg one_le_two)]

end SubIffFamCondition
end FromColsSubTheory
end ArithmeticProofFramework
