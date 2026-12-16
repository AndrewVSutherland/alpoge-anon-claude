module

public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegerStep
public import P.Framework.PointHyperplaneModels.SL2Representations.AntiChooseZeroSucc
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubInfBotEq

@[expose] public section

open Polynomial
open scoped BigOperators NNReal
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.CeilSubOneCeilIntCastTheory
open BinaryForms FiniteMassSubmoduleSystem RadialMetricAction ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (G : SubalgebraEndIdemSupportIdentityData_2 M)

theorem sumIdentity_255 {J : Type} (s : Finset J) (a : J → K) (c : J → ℤ → K) :
    G.instMulIdentityCard (fun H => ∑ j ∈ s, a j * c j H) = ∑ j ∈ s, a j • G.instMulIdentityCard (c j) :=
  G.fEqG fun i => by
    simp only [G.mulIdentity_39, Finset.sum_mul, smul_mul_assoc, Finset.sum_smul, smul_smul]
theorem valueEqZero_438 : G.instMulIdentityCard (fun _ => 0) = 0 := G.fEqG fun i => by simp [G.mulIdentity_39]
theorem mulIffMulIdentityLe {c : ℤ → K} {s : Set ℤ} (h : ∀ H ∉ s, c H = 0) : integrableGtNorm (G.instMulIdentityCard c) ≤ integrableGtNorm (G.degreeOfEqMinpoly s) := by
  rw [mulIff (G.mulIdentity_67 s), SubalgebraEndIdemSupportIdentityData_2.degreeOfEqMinpoly, ← G.mulIdentity_91]
  congr 1 with H
  by_cases hH : H ∈ s <;> simp [hH, h]

private theorem iffElim (f : M.toSubmoduleSystem.subalgebraEnd) (v : M.W) : f.1 v ∈ analyticAtIdentity (integrableGtNorm f) :=
  ⟨fun _ => v, trivial, rfl⟩

theorem iciIdentityMem {c : ℤ → K} {i : ℤ} (h : ∀ H < i, c H = 0) (v : M.W) :
    (G.instMulIdentityCard c).1 v ∈ analyticAtIdentity (G.oneLeFinrank i) :=
  hALe (G.iciIdentity i ▸ mulIffMulIdentityLe G fun H hH => h H (not_le.1 hH)) (iffElim _ v)
theorem iioIdentityMem {c : ℤ → K} {i : ℤ} (h : ∀ H ≥ i, c H = 0) (v : M.W) :
    (G.instMulIdentityCard c).1 v ∈ analyticAtIdentity (G.valuationStrictBound_2 i) :=
  hALe (G.iioIdentity i ▸ mulIffMulIdentityLe G fun H hH => h H (not_lt.1 hH)) (iffElim _ v)
theorem linearMapCongrFunEq_6 {s : Set ℤ} {v : M.W} (hvImpl : (G.degreeOfEqMinpoly s).1 v = v) {c c' : ℤ → K}
    (h : ∀ H ∈ s, c H = c' H) : (G.instMulIdentityCard c).1 v = (G.instMulIdentityCard c').1 v := by
  have e : c * s.indicator 1 = c' * s.indicator 1 :=
    funext fun H => by by_cases hH : H ∈ s <;> simp [hH, h]
  rw [← hvImpl]
  change (G.instMulIdentityCard c * G.degreeOfEqMinpoly s).1 v = (G.instMulIdentityCard c' * G.degreeOfEqMinpoly s).1 v
  rw [SubalgebraEndIdemSupportIdentityData_2.degreeOfEqMinpoly, ← G.mulIdentity_91, ← G.mulIdentity_91, e]
theorem addIdentity_211 (b : ℤ) (n : ℕ) :
    stabInProof_2 K (-1) (b + 1) (n + 1) = stabInProof_2 K (-1) b n + stabInProof_2 K (-1) b (n + 1) := by
  funext i
  simp only [stabInProof_2, Pi.add_apply]
  rw [← Int.cast_add, ← Ring.choose_succ_succ, add_assoc]
theorem antiSucc {P : ℤ → M.Sub Unit} (anti : Antitone P)
    (h : ∀ n, AntiCondition P n (G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n))) (R n : ℕ) :
    AntiCondition P n (G.instMulIdentityCard (stabInProof_2 K (-1) R n)) := by
  induction R generalizing n with
  | zero => exact oneIdentityAckMembership G anti h n
  | succ R ih =>
    rcases n with _ | n
    · rw [SubAddChooseEqTheory.stabEqOne, G.oneIdentity_22]
      exact AntiCondition.ackMembership
    · rw [Nat.cast_succ, CeilSubOneCeilIntCastTheory.addIdentity_211, G.addIdentity_109]
      exact ((ih n).mono anti n.le_succ).add (ih (n + 1))
def mvPolynomialInProof_3 : M.F := G.valuationInProof_2.shift (-(1 / 2))
def natAbsInProof_2 : M.F := G.w'.shift (1 / 2)

theorem mvPolynomialIdentity_53 (a : ℝ) : (mvPolynomialInProof_3 G).step a = G.oneLeFinrank ⌈a⌉ := by
  rw [mvPolynomialInProof_3, L2Filtration.natAbsEqStep, G.valuationEqSub, sub_neg_eq_add, add_sub_cancel_right]
theorem natAbsEqSub (a : ℝ) : (natAbsInProof_2 G).step a = G.valuationStrictBound_2 (1 - ⌈a⌉) := by
  rw [natAbsInProof_2, L2Filtration.natAbsEqStep, G.stepEqSub, sub_sub, add_halves, Int.ceil_sub_one, neg_sub]
theorem mvPolynomialEqZero_20 : (mvPolynomialInProof_3 G).firstMoment + (natAbsInProof_2 G).firstMoment = 0 := by
  rw [mvPolynomialInProof_3, natAbsInProof_2, L2Filtration.natAbsEqAdd, L2Filtration.natAbsEqAdd, G.valuationInProof_9.eNNRealLeBall]
  ring
theorem isComplMvPolynomial (R : ℕ) (m : ℤ) :
    IsCompl ((roundedTruncation R (mvPolynomialInProof_3 G)).step m) ((roundedTruncation R (natAbsInProof_2 G)).step (1 - m)) := by
  rw [← Int.cast_one, ← Int.cast_sub, stepIdentity_15, stepIdentity_15, mvPolynomialIdentity_53,
    natAbsEqSub, Int.ceil_intCast, Int.ceil_intCast, sub_sub_cancel]
  split_ifs <;> first | omega | exact isCompl_top_bot | exact isCompl_bot_top | exact G.isComplLinearMap m
def lab (b : M.F) (R : ℕ) : ComplIsComplStepRevData M :=
  ⟨roundedTruncation R (mvPolynomialInProof_3 G), roundedTruncation R (natAbsInProof_2 G), roundedTruncation R b, R, rangeStepIdentity _ _, rangeStepIdentity _ _,
    rangeStepIdentity _ _, isComplMvPolynomial G R⟩

theorem finCasesArithmeticActionLe (T : ComplIsComplStepRevData M) (e : ℕ) : mvPowerSeries_2 T.A T.A' T.P e T.R ≤ T.valuationLePow_3.sections e := by
  refine le_iInf (α := M.Sub (Fin e)) fun v => ?_
  intro f hf
  obtain ⟨h₁, h₂⟩ := subIff_18.1 hf
  fin_cases v
  · refine ⟨f, (iffEquivIdentity _ _).2 fun j => (h₁ j).1, ?_⟩
    show arithmeticAction M.W (symPowMatrix 1 e) f = f
    rw [matrixEqOne_3, arithmeticActionEqEval]
  · refine ⟨fun j => f j.rev, (iffEquivIdentity _ _).2 fun j => ?_,
      funext fun i => (ComplIsComplStepRevData.arithmeticActionEqRev e _ i).trans (congrArg f (Fin.rev_rev i))⟩
    have h := (h₁ j.rev).2
    rw [show e - 1 - (j.rev : ℕ) = j by rw [Fin.val_rev]; omega] at h
    exact h
  · refine ⟨arithmeticAction M.W (aevalIdentity_6 K e) f, (iffEquivIdentity _ _).2 fun j => ?_, ?_⟩
    · have h := h₂ j
      rw [ComplIsComplStepRevData.P, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h
      exact h
    · show arithmeticAction M.W (symPowMatrix (ComplIsComplStepRevData.rangeBound K 2) e) _ = f
      rw [arithmeticActionIdentity_4, mul_eq_one_comm.1 (ComplIsComplStepRevData.aevalIdentityEqOne_2 e), arithmeticActionEqEval]
def mNePolynomial (K : Type) [Field K] (R m : ℕ) (H : ℤ) : K[X] :=
  if H ∈ Set.Icc (-R : ℤ) R then (X - C 1) ^ m * X ^ (R - H).toNat else 0

variable {R m : ℕ} {H : ℤ}

private theorem coeffLeCard (z : M.F) (n : ℕ) :
    z.step (R - n : ℤ) ≤ (roundedTruncation R z).step ((R : ℝ) - n) := by
  exact_mod_cast stepLeZIdentity z (R := R) (m := R - n) (by omega)

theorem toNatIdentity_4 (h : H ∈ Set.Icc (-R : ℤ) R) : mNePolynomial K R m H = (X - C 1) ^ m * X ^ (R - H).toNat :=
  if_pos h
theorem coeffEqZero_49 {i : ℕ} (h : H < R - i) : (mNePolynomial K R m H).coeff i = 0 := by
  unfold mNePolynomial
  split_ifs
  · rw [coeff_mul_X_pow', if_neg (by omega)]
  · exact coeff_zero i
theorem coeffEqZero_52 {i : ℕ} (h : (R + m : ℤ) - i < H) : (mNePolynomial K R m H).coeff i = 0 := by
  unfold mNePolynomial
  split_ifs with hH
  · refine coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt ?_)
    have := natDegree_pow_le_of_le m (natDegree_X_sub_C_le (1 : K))
    have := hH.2
    rw [natDegree_X_pow]
    omega
  · exact coeff_zero i
theorem degreeLtAdd_3 : (mNePolynomial K R m H).degree < (2 * R + m + 1 : ℕ) := by
  refine degree_lt_iff_coeff_zero _ _ |>.2 fun i hi => ?_
  by_cases hH : H ∈ Set.Icc (-R : ℤ) R
  · exact coeffEqZero_52 (by have := hH.1; omega)
  · rw [mNePolynomial, if_neg hH, coeff_zero]

private theorem natDegreeLtAdd_2 : (mNePolynomial K R m H).natDegree < 2 * R + m + 1 := by
  by_cases h : mNePolynomial K R m H = 0
  · simp [h]
  · exact (natDegree_lt_iff_degree_lt h).2 degreeLtAdd_3

theorem taylorEqSub_2 (h : H ∈ Set.Icc (-R : ℤ) R) (j : ℕ) : (taylor 1 (mNePolynomial K R m H)).coeff j =
    if m ≤ j then stabInProof_2 K (-1) R (j - m) H else 0 := by
  have hn : (((R - H).toNat : ℕ) : ℤ) = -1 * H + R := by have := h.2; omega
  rw [toNatIdentity_4 h, taylor_mul, taylor_pow, taylor_pow, map_sub, taylor_X, taylor_C,
    add_sub_cancel_right, coeff_X_pow_mul']
  split_ifs
  · simp only [stabInProof_2, C_1, coeff_X_add_one_pow]
    rw [← hn, Ring.choose_natCast, Int.cast_natCast]
  · rfl
theorem evalEqRange (h : H ∈ Set.Icc (-R : ℤ) R) {t : K} (ht : t ≠ 0) :
    (mNePolynomial K R m H).eval t = (t - 1) ^ m * t ^ R * t⁻¹ ^ H := by
  rw [toNatIdentity_4 h, eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_pow, eval_X, mul_assoc]
  congr 1
  rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 h.2), zpow_sub₀ ht, zpow_natCast, inv_zpow,
    div_eq_mul_inv]
variable (R m) in
def freeAlgebraLePow (v : M.W) (i : Fin (2 * R + m + 1)) : M.W := (G.instMulIdentityCard fun H => (mNePolynomial K R m H).coeff i).1 v

theorem coeffIdentity_193 (v : M.W) (T : K[X] →ₗ[K] K[X]) (r : ℕ) :
    ∑ i : Fin (2 * R + m + 1), (T (X ^ (i : ℕ))).coeff r • freeAlgebraLePow G R m v i =
      (G.instMulIdentityCard fun H => (T (mNePolynomial K R m H)).coeff r).1 v := by
  have e : (fun H => (T (mNePolynomial K R m H)).coeff r) = fun H =>
      ∑ i : Fin (2 * R + m + 1), (T (X ^ (i : ℕ))).coeff r * (mNePolynomial K R m H).coeff i := by
    funext H
    conv_lhs => rw [as_sum_range' _ _ natDegreeLtAdd_2]
    rw [map_sum, finset_sum_coeff, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, coeff_smul, smul_eq_mul, mul_comm]
  rw [e, sumIdentity_255 G]
  simp [freeAlgebraLePow]
variable {b : M.F} {v : M.W}

theorem equivFinRangeSubsetIffMem (low : ∀ n, AntiCondition (fun l : ℤ => b.step l) n (G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n)))
    (hvImpl : (G.degreeOfEqMinpoly (Set.Icc (-R : ℤ) R)).1 v = v) (hb : v ∈ analyticAtIdentity (b.step (R - m : ℤ))) :
    freeAlgebraLePow G R m v ∈ (mvPowerSeries_2 (lab G b R).A (lab G b R).A' (lab G b R).P (2 * R + m + 1) R).1 := by
  refine subIff_18.2 ⟨fun i => ⟨hALe (coeffLeCard _ _) ?_, hALe (coeffLeCard _ _) ?_⟩, fun j => ?_⟩
  · rw [mvPolynomialIdentity_53, Int.ceil_intCast]
    exact iciIdentityMem G (fun H hH => coeffEqZero_49 hH) v
  · rw [natAbsEqSub, Int.ceil_intCast]
    exact iioIdentityMem G (fun H hH => coeffEqZero_52 (by have := i.2; omega)) v
  have h := coeffIdentity_193 G v (taylor 1) j (R := R) (m := m)
  simp only [taylor_X_pow, C_1, coeff_X_add_one_pow,
    linearMapCongrFunEq_6 G hvImpl fun H hH => taylorEqSub_2 hH j] at h
  refine hALe (stepLeZIdentity b (m := R - j) (by omega)) ?_
  rw [co, h]
  by_cases hj : m ≤ j
  · have := antiSucc G (fun x y hxy => b.anti (Int.cast_le.2 hxy)) low R (j - m) (R - m)
      ⟨fun _ => v, hb, rfl⟩
    rw [show (R - m : ℤ) - ((j - m : ℕ) : ℤ) = R - j by omega] at this
    simp only [hj]
    exact this
  · simp only [hj, if_false, valueEqZero_438 G]
    exact zero_mem _
theorem surjInvIdentity (hvImpl : (G.degreeOfEqMinpoly (Set.Icc (-R : ℤ) R)).1 v = v) {t : K} (ht : t ≠ 0) :
    arithmeticAction M.W (monomialRow (t, 1) _) (freeAlgebraLePow G R m v) () =
      ((t - 1) ^ m * t ^ R) • (G.instMulIdentityCard fun H => t⁻¹ ^ H).1 v := by
  have h := coeffIdentity_193 G v (taylor t) 0 (R := R) (m := m)
  simp only [taylor_coeff_zero, eval_pow, eval_X] at h
  simp only [arithmeticActionEqSum, monomialRow, one_pow, mul_one]
  rw [h, linearMapCongrFunEq_6 G hvImpl (c' := ((t - 1) ^ m * t ^ R) • fun H : ℤ => t⁻¹ ^ H)
    fun H hH => evalEqRange hH ht, G.smulMulAssocMulIdentityEq]
  rfl
theorem powMemLab [Infinite K]
    (low : ∀ n, AntiCondition (fun l : ℤ => b.step l) n (G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n)))
    (hvImpl : (G.degreeOfEqMinpoly (Set.Icc (-R : ℤ) R)).1 v = v) {l : ℤ} (hl : l ≤ R) (hb : v ∈ analyticAtIdentity (b.step l))
    {t : K} (h₀ : t ≠ 0) (h₁ : t ≠ 1) :
    (G.instMulIdentityCard fun H => t⁻¹ ^ H).1 v ∈ analyticAtIdentity (((lab G b R).valuationLePow_3.saturatedFiltration.fiber (t, 1)).step l) := by
  have hp : (lab G b R).valuationLePow_3.subalgebraMvPolynomial (t, 1) := ⟨by simp, fun v => by
    fin_cases v <;> simp [Data.natDegreeNeEval, ComplIsComplStepRevData.valuationLePow_3, ComplIsComplStepRevData.rangeBound, h₀, add_neg_eq_zero, h₁]⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, l = R - m := ⟨(R - l).toNat, by omega⟩
  have hidx : (lab G b R).valuationLePow_3.sectionCoeffCountAt ↑(R - m : ℤ) = 2 * R + m + 1 := by
    simp [Data.sectionCoeffCountAt, ComplIsComplStepRevData.mulIdentity_350, lab]
    omega
  rw [Data.stepIdentityUnusedVariablesEq _ hp, Data.stepEqComapDistinct _ hp, hidx, ← Submodule.smul_mem_iff _
    (mul_ne_zero (pow_ne_zero m (sub_ne_zero.2 h₁)) (pow_ne_zero R h₀)), ← surjInvIdentity G hvImpl h₀]
  exact ⟨_, finCasesArithmeticActionLe _ _ (equivFinRangeSubsetIffMem G low hvImpl hb), rfl⟩
end ArithmeticProofFramework.PrimePowerModules.CeilSubOneCeilIntCastTheory
