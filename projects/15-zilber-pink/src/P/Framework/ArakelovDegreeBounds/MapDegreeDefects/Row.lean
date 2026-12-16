module

public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.FromColsHS
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace FromColsCardSumTheory
open ArithmeticGaussianGeometry SubmoduleSystem.Sub Matrix
open RadialMetricAction (conePairing matrixIdentity)
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]

theorem fromColsLeLog_2 {S : A.M.Sub ι} {V : A.M.Sub ι'} (hS : A.IsStepGenerated S) (hV : A.IsStepGenerated V)
    (t : Matrix κ ι ℚ)
    {g : Matrix ι ι' ℚ} (hg : StepLogCondition_2 g 1) (h : (V.map g : A.M.Sub ι) ≤ S) {x : ℚ} (hx : 1 ≤ |x|) :
    d.rationalMapDegreeDefect (directSumSubspace S V) (fromCols t (x • (t * g))) ≤ d.rationalMapDegreeDefect S t + FiniteMassSubmoduleSystem.rank V * Real.log |(x : ℝ)| +
      4 * lamBinEntropy (2 * Fintype.card ι + Fintype.card ι') := by
  classical
  have hSV := submoduleSystemDirectSumSubmodules hS hV
  have hle : (V.map (t * g) : A.M.Sub κ) ≤ S.map t := by
    rw [← SubmoduleSystem.Sub.hIdentity]; exact SubmoduleSystem.Sub.monoIdentity t h
  have h1 := aevalEqPolynomial_2 d hS hV hle hx
  have h2 := cardBound_68 d hS hSV (t := t) (t' := fromCols t (t * g))
    (g := fromCols (1 : Matrix ι ι ℚ) g)
    (fun k j => by
      rcases j with i | i
      exacts [by simpa using matrixInProof_246 k i, by simpa using hg k i])
    (by rw [SubmoduleSystem.Sub.directSumSubmodulesIdentity, SubmoduleSystem.Sub.matrixEqS]; exact sup_le le_rfl h)
    (by rw [Matrix.mul_fromCols, Matrix.mul_one, sub_self, SubmoduleSystem.Sub.comapSubmoduleEqTop]; exact le_top)
    (by rw [SubmoduleSystem.Sub.directSumSubmodulesIdentity]; exact sup_eq_left.2 hle)
  simp only [Fintype.card_sum, ← add_assoc, ← two_mul] at h2
  linarith [monotoneInProof_4 (Nat.add_le_add_right (Nat.le_mul_of_pos_left (Fintype.card ι) two_pos)
      (Fintype.card ι')),
    valueNonneg_22 (2 * Fintype.card ι + Fintype.card ι')]
theorem submatrixIdentity_18 (e : ι ≃ ι') {S : A.M.Sub ι} (hS : A.IsStepGenerated S) (t : Matrix κ ι' ℚ) :
    d.rationalMapDegreeDefect (reindexSubspace e S) t = d.rationalMapDegreeDefect S (t.submatrix id e) := by
  simpa [Matrix.submatrix_submatrix] using d.submatrixIdentity_6 e (Equiv.refl κ) hS (t.submatrix id e)
def toFunElim_8 (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) where
  toFun := Sum.elim Fin.castSucc fun _ => Fin.last n
  invFun := Fin.lastCases (.inr ()) .inl
  left_inv := by rintro (i | i) <;> simp
  right_inv i := by cases i using Fin.lastCases <;> simp

abbrev towerImpl (U : ℕ → A.M.Sub Unit) (n : ℕ) : A.M.Sub (Fin (n + 1)) := BinaryForms.piSubspace fun i => U i
def row (r : ℕ → ℚ) (n : ℕ) : Matrix Unit (Fin (n + 1)) ℚ := fun _ i => r i

private def matrixInProof_736 (n : ℕ) : Matrix (Fin (n + 1)) Unit ℚ :=
  fun i _ => if i = Fin.last n then 1 else 0

variable {U : ℕ → A.M.Sub Unit} {r : ℕ → ℚ} {x : ℚ}

theorem towerEqLog (hU : A.IsStepGenerated (U 0)) (hr : r 0 ≠ 0) :
    d.rationalMapDegreeDefect (towerImpl U 0) (row r 0) = FiniteMassSubmoduleSystem.rank (U 0) * Real.log |(r 0 : ℝ)| := by
  have e : towerImpl U 0 = reindexSubspace (Equiv.ofUnique Unit (Fin 1)) (U 0) := aEqB fun y => by
    rw [iffEquivIdentity, iffSub]
    simp [Fin.forall_fin_one]
  have mulLeAdd : (row r 0).submatrix id (Equiv.ofUnique Unit (Fin 1)) = r 0 • 1 := by ext; simp [row]
  rw [e, submatrixIdentity_18 d _ hU, mulLeAdd, d.addIdentity_31 hU _ hr, d.matrixEqZero_11 hU, SubmoduleSystem.Sub.matrixEqS, zero_add]
theorem towerBoundInProof_12 (hU : ∀ i, A.IsStepGenerated (U i)) (anti : Antitone U) (hr : ∀ i, r (i + 1) = x * r i)
    (hx : 1 ≤ |x|) (n : ℕ) :
    d.rationalMapDegreeDefect (towerImpl U (n + 1)) (row r (n + 1)) ≤ d.rationalMapDegreeDefect (towerImpl U n) (row r n) +
      FiniteMassSubmoduleSystem.rank (U (n + 1)) * Real.log |(x : ℝ)| + 4 * lamBinEntropy (2 * (n + 1) + 1) := by
  classical
  have hS : A.IsStepGenerated (towerImpl U n) := submoduleSystem fun j => hU j
  have permInProof_11 : towerImpl U (n + 1) = reindexSubspace (toFunElim_8 (n + 1)) (directSumSubspace (towerImpl U n) (U (n + 1))) := by
    refine aEqB fun y => ?_
    rw [iffEquivIdentity, Fin.forall_fin_succ', iffSub]
    simp only [directSumSubspace, directSumSubmodulesIffInl, iffEquivIdentity]
    simp [toFunElim_8]
  have mulLeAdd : (row r (n + 1)).submatrix id (toFunElim_8 (n + 1)) =
      fromCols (row r n) (x • (row r n * matrixInProof_736 n)) := by
    ext _ (i | _) <;> simp [row, toFunElim_8, matrixInProof_736, Matrix.mul_apply, hr]
  have hnorm : StepLogCondition_2 (matrixInProof_736 n) 1 := fun i _ => by unfold matrixInProof_736; split_ifs <;> simp
  have hmapImpl : ((U (n + 1)).map (matrixInProof_736 n) : A.M.Sub (Fin (n + 1))) ≤ towerImpl U n := by
    rintro _ ⟨v, hvImpl, rfl⟩
    refine iffEquivIdentity.2 fun j => ?_
    by_cases hj : j = Fin.last n
    · subst hj
      have e : (fun _ : Unit => arithmeticAction A.M.W (matrixInProof_736 n) v (Fin.last n)) = v :=
        funext fun u => by cases u; simp [arithmeticActionEqSum, matrixInProof_736]
      rw [e]
      simpa using anti (Nat.le_succ n) hvImpl
    · have e : (fun _ : Unit => arithmeticAction A.M.W (matrixInProof_736 n) v j) = 0 :=
        funext fun u => by simp [arithmeticActionEqSum, matrixInProof_736, hj]
      rw [e]
      exact Submodule.zero_mem _
  rw [permInProof_11, submatrixIdentity_18 d _ (submoduleSystemDirectSumSubmodules hS (hU _)), mulLeAdd]
  have := fromColsLeLog_2 d hS (hU (n + 1)) (row r n) hnorm hmapImpl hx
  simp only [Fintype.card_fin, Fintype.card_unit] at this
  exact this
theorem towerLeLog (hU : ∀ i, A.IsStepGenerated (U i)) (anti : Antitone U) (hr₀ : r 0 ≠ 0)
    (hr : ∀ i, r (i + 1) = x * r i)
    (hx : 1 ≤ |x|) (n : ℕ) : d.rationalMapDegreeDefect (towerImpl U n) (row r n) ≤ FiniteMassSubmoduleSystem.rank (U 0) * Real.log |(r 0 : ℝ)| +
      (∑ i ∈ Finset.range n, FiniteMassSubmoduleSystem.rank (U (i + 1))) * Real.log |(x : ℝ)| +
      n * (4 * lamBinEntropy (2 * n + 1)) := by
  induction n with
  | zero => rw [towerEqLog d (hU 0) hr₀]; simp
  | succ n ih =>
    have step := towerBoundInProof_12 d hU anti hr hx n
    have hm : (n : ℝ) * (4 * lamBinEntropy (2 * n + 1)) ≤ n * (4 * lamBinEntropy (2 * (n + 1) + 1)) := by
      have := monotoneInProof_4 (show 2 * n + 1 ≤ 2 * (n + 1) + 1 by omega)
      gcongr
    rw [Finset.sum_range_succ]
    push_cast at step hm ⊢
    nlinarith [step, ih, hm]
theorem rangeEqAdd {z : A.M.F} {R : ℕ} (hz : BinaryForms.IsIntegerStepWithin z R) :
    ∑ i ∈ Finset.range (2 * R), FiniteMassSubmoduleSystem.rank (z.step (((i + 1 : ℕ) : ℝ) - R)) = R + z.firstMoment := by
  have h := hz.addEqRange
  rw [A.mass, mul_one] at h
  rw [← Finset.sum_range_reflect, add_comm (R : ℝ), h]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  congr 2
  rw [show 2 * R - 1 - j + 1 = 2 * R - j by omega, Nat.cast_sub hj.le]
  push_cast
  ring
theorem logBound_9 (R : ℕ) :
    (2 * R : ℕ) * (4 * lamBinEntropy (2 * (2 * R) + 1)) ≤ 160 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  unfold lamBinEntropy
  push_cast
  have hL0Impl : 0 ≤ Real.log (2 * (2 * (2 * (R : ℝ)) + 1)) := Real.log_nonneg (by linarith)
  have hL : Real.log (2 * (2 * (2 * (R : ℝ)) + 1)) ≤ 4 * Real.log (2 * R) := by
    have e : 4 * Real.log (2 * (R : ℝ)) = Real.log ((2 * R) ^ 4) := by rw [Real.log_pow]; norm_num
    rw [e]
    refine Real.log_le_log (by positivity) ?_
    have h3 : (1 : ℝ) ≤ R ^ 3 := one_le_pow₀ hR1
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ R)
    nlinarith
  have key := mul_le_mul (show 2 * (2 * (R : ℝ)) + 1 ≤ 5 * R by linarith) hL hL0Impl (by positivity)
  have := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 8 * R)
  nlinarith
theorem oneLeLog_4 {z : A.M.F} {R : ℕ} (hfin : A.IsFiniteStepGenerated z) (hz : BinaryForms.IsIntegerStepWithin z R) (hx : 1 ≤ |x|) :
    d.rationalMapDegreeDefect (subInProof_37 z R) (matrixInProof_110 x R) ≤
      z.firstMoment * Real.log |(x : ℝ)| + 160 * R ^ 2 * Real.log (2 * R) := by
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
  refine (towerLeLog d (U := fun i => z.step (((i : ℕ) : ℝ) - R))
    (r := fun i => x ^ ((i : ℤ) - R)) (fun i => hfin.2 _)
    (fun i j hij => z.anti (sub_le_sub_right (Nat.cast_le.2 hij) _)) (zpow_ne_zero _ hx0)
    (fun i => by
      rw [show ((i + 1 : ℕ) : ℤ) - R = ((i : ℤ) - R) + 1 by push_cast; ring, zpow_add_one₀ hx0,
        mul_comm])
    hx (2 * R)).trans ?_
  have h0 : FiniteMassSubmoduleSystem.rank (z.step (((0 : ℕ) : ℝ) - R)) = 1 := by
    rw [Nat.cast_zero, zero_sub, hz.2.1, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.mass]; simp
  have hl : Real.log |((x ^ (((0 : ℕ) : ℤ) - R) : ℚ) : ℝ)| = -R * Real.log |(x : ℝ)| := by
    rw [Rat.cast_zpow, abs_zpow, Real.log_zpow]; push_cast; ring
  rw [h0, hl, rangeEqAdd hz]
  linarith [logBound_9 R]
theorem subEqTop_13 {z : A.M.F} {R : ℕ} (hz : BinaryForms.IsIntegerStepWithin z R) (hx : x ≠ 0) :
    ((subInProof_37 z R).map (matrixInProof_110 x R) : A.M.Sub Unit) = ⊤ := by
  classical
  unfold ArithmeticGaussianGeometry.subInProof_37
  refine le_antisymm (fun _ _ => xMemSub _) fun w _ => ?_
  refine SubmoduleSystem.Sub.specIffTop.2 ⟨fun i => if i = 0 then (x ^ (R : ℤ)) • w () else 0,
    iffEquivIdentity.2 fun j => ?_, ?_⟩
  · by_cases hj : j = 0
    · subst hj
      have e : (((0 : Fin (2 * R + 1)) : ℕ) : ℝ) - R = -R := by simp
      rw [e, hz.2.1]
      exact xMemSub _
    · simp only [hj, ↓reduceIte]
      exact Submodule.zero_mem _
  · funext u
    cases u
    simp [arithmeticActionEqSum, matrixInProof_110, smul_smul, inv_mul_cancel₀ (pow_ne_zero R hx)]
end FromColsCardSumTheory
end ArithmeticProofFramework
