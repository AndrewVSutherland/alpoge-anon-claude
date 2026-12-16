import P.TranscendenceValuations.NumberFieldDescent.UncurryAck
import P.TranscendenceValuations.NumberFieldDescent.RelativeInequalityAt
set_option autoImplicit false

attribute [local irreducible] EffectiveElimination.iteratedTower

namespace SmallPointsDescent.IrreducibleLocalTheory
end SmallPointsDescent.IrreducibleLocalTheory
namespace SmallPointsDescentNumberField.IrreducibleLocalTheory
open SmallPointsDescent SmallPointsDescent.IrreducibleLocalTheory
variable [matrixInProof_40]
open MvPolynomial Height Matrix
open FunctionFieldHeights (AlgebraicClosureCarrier)
noncomputable section

theorem mapDivAlgebraMapEq (a b : NumberFieldFinrankCarrier) : ((a / b : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier) = (a : AlgebraicClosureCarrier) / (b : AlgebraicClosureCarrier) := map_div₀ (algebraMap NumberFieldFinrankCarrier AlgebraicClosureCarrier) a b
theorem valueNeZero_48 {a : NumberFieldFinrankCarrier} (h : a ≠ 0) : (a : AlgebraicClosureCarrier) ≠ 0 := (map_ne_zero (algebraMap NumberFieldFinrankCarrier AlgebraicClosureCarrier)).2 h
theorem mulIdentity_190 (a : NumberFieldFinrankCarrier) (x : AlgebraicClosureCarrier) : a • x = (a : AlgebraicClosureCarrier) * x := Algebra.smul_def a x
theorem finrankStrictBound : (0 : ℝ) < Module.finrank ℚ NumberFieldFinrankCarrier := Nat.cast_pos.2 Module.finrank_pos

theorem logHeightIdentity_6 (x : NumberFieldFinrankCarrier) : ProjectiveDynamics.varLocalHeight ![1, x] = logHeight₁ x / Module.finrank ℚ NumberFieldFinrankCarrier := by
  rw [ProjectiveDynamics.varLocalHeight, logHeight_swap, ← logHeight₁_eq_logHeight]

theorem hnatImpl (n : ℕ) : logHeight₁ (n : NumberFieldFinrankCarrier) ≤ Module.finrank ℚ NumberFieldFinrankCarrier * n := by
  have := logHeight₁_sum_le (Finset.range n) fun _ => (1 : NumberFieldFinrankCarrier)
  rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_one, logHeight₁_one, smul_zero, add_zero,
    NumberField.totalWeight_eq_finrank] at this
  exact this.trans (mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg n)) finrankStrictBound.le)

theorem hint (k : ℤ) : logHeight₁ (k : NumberFieldFinrankCarrier) ≤ Module.finrank ℚ NumberFieldFinrankCarrier * k.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [Int.cast_natCast, Int.natAbs_natCast]; exact hnatImpl n
  · rw [Int.cast_neg, logHeight₁_neg, Int.cast_natCast, Int.natAbs_neg, Int.natAbs_natCast]; exact hnatImpl n

theorem hdivImpl {κ : Type} [Fintype κ] (r : κ → NumberFieldFinrankCarrier) (i j : κ) : ProjectiveDynamics.varLocalHeight ![1, r i / r j] ≤ ProjectiveDynamics.varLocalHeight r := by
  rw [logHeightIdentity_6, logHeight₁_div_eq_logHeight, ProjectiveDynamics.varLocalHeight]
  refine div_le_div_of_nonneg_right ?_ finrankStrictBound.le
  calc logHeight ![r i, r j] = logHeight (r ∘ ![i, j]) := by
        congr 1; funext l; fin_cases l <;> rfl
    _ ≤ logHeight r := logHeight_comp_le _ _

theorem powBoundInProof_541 (g : ℕ) : (2 + g * g) * 2 ^ g ≤ EffectiveElimination.T 6 g := by
  have a0 : EffectiveElimination.Le 0 (EffectiveElimination.T 0 g) g := EffectiveElimination.Le.subInProof_2 (EffectiveElimination.xBound_2 0 g)
  have h2 : EffectiveElimination.Le 2 (EffectiveElimination.T 0 g) (2 + g * g) := (EffectiveElimination.Le.ackBound (j := 1) (a := 2)).add (a0.mul a0)
  have h3 : EffectiveElimination.Le 2 (EffectiveElimination.T 0 g) (2 ^ g) := (EffectiveElimination.Le.ackBound (j := 0) (a := 2)).pow a0
  exact EffectiveElimination.cMFieldProperties 3 0 (h2.mul h3)

theorem mulBoundInProof_75 (n : ℕ) : 2 * n * n ≤ EffectiveElimination.T 10 n := by
  have a0 : EffectiveElimination.Le 0 (EffectiveElimination.T 0 n) n := EffectiveElimination.Le.subInProof_2 (EffectiveElimination.xBound_2 0 n)
  have h1 : EffectiveElimination.Le 1 (EffectiveElimination.T 0 n) (2 * n) := (EffectiveElimination.Le.ackBound (j := 0) (a := 2)).mul a0
  exact EffectiveElimination.cMFieldProperties 2 0 (h1.mul (a0.mono (k := 1)))

theorem logHeightBound_13 {κ : Type} [Fintype κ] (x : κ → NumberFieldFinrankCarrier) : logHeight x ≤ ∑ l, logHeight₁ (x l) := by
  classical
  let t : κ → Fin 2 → NumberFieldFinrankCarrier := fun l => ![1, x l]
  have t0 : ∀ l, t l ≠ 0 := fun l h => one_ne_zero (congrFun h 0)
  have e := logHeight_fun_prod_eq (K := NumberFieldFinrankCarrier) (x := t) t0
  let f : κ → κ → Fin 2 := fun l l' => if l' = l then 1 else 0
  have hx : x = (fun I : κ → Fin 2 => ∏ a, t a (I a)) ∘ f := by
    funext l
    simp only [Function.comp, f, t]
    rw [Finset.prod_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
    simp
  calc logHeight x = logHeight ((fun I : κ → Fin 2 => ∏ a, t a (I a)) ∘ f) := congrArg logHeight hx
    _ ≤ _ := logHeight_comp_le _ _
    _ = ∑ l, logHeight (t l) := e
    _ = ∑ l, logHeight₁ (x l) := Finset.sum_congr rfl fun l _ => by
        rw [logHeight₁_eq_logHeight, logHeight_swap]

theorem aevalEqOptionEquivLeft (γ : Type) [Fintype γ] (g : ℕ) (R : MvPolynomial γ ℤ) (c : γ → NumberFieldFinrankCarrier) (U : ℝ)
    (hγ : Fintype.card γ ≤ g) (hR : Arithmetic.V.EffectiveForm.Bounded g R) (hU : 1 ≤ U) (hc : SmallPointsDescentNumberField.M.idealMvPolynomial_2 U c) :
    ProjectiveDynamics.varLocalHeight ![1, aeval c R] ≤ (EffectiveElimination.T 6 g : ℕ) * U := by
  classical
  obtain ⟨hdegImpl, hsum⟩ := hR
  rw [logHeightIdentity_6, div_le_iff₀ finrankStrictBound, mul_assoc]
  have hc' : ∀ i, logHeight₁ (c i) ≤ U * Module.finrank ℚ NumberFieldFinrankCarrier := fun i => (div_le_iff₀ finrankStrictBound).1 (logHeightIdentity_6 (c i) ▸ hc i)
  have hd : (Module.finrank ℚ NumberFieldFinrankCarrier : ℝ) ≤ U * Module.finrank ℚ NumberFieldFinrankCarrier := le_mul_of_one_le_left finrankStrictBound.le hU
  clear hc hU
  generalize U * Module.finrank ℚ NumberFieldFinrankCarrier = U at hc' hd ⊢
  have hU0Impl : (0 : ℝ) ≤ U := finrankStrictBound.le.trans hd
  have hcard : R.support.card ≤ 2 ^ g := by
    refine le_trans ?_ hsum
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun a ha =>
      Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 (MvPolynomial.mem_support_iff.1 ha))
  have htermImpl : ∀ a ∈ R.support, logHeight₁ ((R.coeff a : NumberFieldFinrankCarrier) * ∏ i, c i ^ a i) ≤
      U * (R.coeff a).natAbs + (g * g * U : ℝ) := by
    intro a ha
    refine (logHeight₁_mul_le _ _).trans (add_le_add ((hint _).trans (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _))) ?_)
    calc logHeight₁ (∏ i, c i ^ a i) ≤ ∑ i, logHeight₁ (c i ^ a i) := logHeight₁_prod_le _ _
      _ = ∑ i, (a i : ℝ) * logHeight₁ (c i) := Finset.sum_congr rfl fun i _ => logHeight₁_pow _ _
      _ ≤ ∑ _i : γ, (g : ℝ) * U := Finset.sum_le_sum fun i _ => mul_le_mul
          (by exact_mod_cast ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree R i)).trans hdegImpl)
          (hc' i) (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
      _ = Fintype.card γ * ((g : ℝ) * U) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * ((g : ℝ) * U) := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ)
          (mul_nonneg (Nat.cast_nonneg _) hU0Impl)
      _ = g * g * U := by ring
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp only [eq_intCast]
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [NumberField.totalWeight_eq_finrank]
  have hs := Finset.sum_le_sum htermImpl
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hs
  have hS1 : (∑ a ∈ R.support, ((R.coeff a).natAbs : ℝ)) ≤ 2 ^ g := by exact_mod_cast hsum
  have hA : (R.support.card : ℝ) ≤ 2 ^ g := by exact_mod_cast hcard
  have differentiableOnEqExp : Real.log (R.support.card : ℝ) ≤ R.support.card := Real.log_le_self (Nat.cast_nonneg _)
  have hB : (0 : ℝ) ≤ g * g * U := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hU0Impl
  have hT : (((2 + g * g) * 2 ^ g : ℕ) : ℝ) ≤ (EffectiveElimination.T 6 g : ℕ) := by exact_mod_cast powBoundInProof_541 g
  push_cast at hT
  have hAB : (R.support.card : ℝ) * (g * g * U) ≤ 2 ^ g * (g * g * U) := mul_le_mul_of_nonneg_right hA hB
  have h1 := mul_le_mul hd (differentiableOnEqExp.trans hA) (Real.log_natCast_nonneg _) hU0Impl
  have h2 := mul_le_mul_of_nonneg_left hS1 hU0Impl
  have hTU := mul_le_mul_of_nonneg_right hT hU0Impl
  linarith

theorem ev : SmallPointsDescentNumberField.M.MvPolynomialCardCondition_5 := by
  refine ⟨fun γ _ g R c U hγ hR hU hc => aevalEqOptionEquivLeft γ g R c U hγ hR hU hc, fun a b => ?_, fun n => ?_⟩
  · rw [logHeightIdentity_6, logHeightIdentity_6, logHeightIdentity_6, ← add_div, div_eq_mul_inv a]
    exact div_le_div_of_nonneg_right ((logHeight₁_mul_le _ _).trans_eq (by rw [logHeight₁_inv])) finrankStrictBound.le
  · rw [logHeightIdentity_6, div_le_iff₀' finrankStrictBound]; exact hnatImpl n

end
end SmallPointsDescentNumberField.IrreducibleLocalTheory

