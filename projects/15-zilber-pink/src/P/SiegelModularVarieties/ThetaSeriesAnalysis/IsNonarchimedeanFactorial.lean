import Mathlib
import P.SiegelModularVarieties.ThetaSeriesAnalysis.MvPolynomialPolynomial

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelOptimalBounds.DeprecatedContDiffTheory
open Finset MaxSynthPendingDepthDifferentiableTheory MaxSynthPendingDepthDifferentiableTheory.A Real Matrix
variable {g : ℕ}

def intermediateFieldBound (a : ℝ) : ℝ := a * (√(1 + a * a))⁻¹
def valuationBound_18 (a : ℝ) : ℝ := 1 / 3 + a + (1 + a * a) * (√(1 + a * a))⁻¹

theorem addPos_11 (a : ℝ) : 0 < 1 + a * a := by nlinarith [mul_self_nonneg a]
theorem genIdentity_28 (a : ℝ) : intermediateFieldBound a = sin (arctan a) := by rw [sin_arctan, intermediateFieldBound, sq, div_eq_mul_inv]
theorem valuationBoundEqExp (a : ℝ) : valuationBound_18 a = 1 / 3 + exp (arsinh a) := by
  rw [exp_arsinh, valuationBound_18, sq, ← div_eq_mul_inv, div_sqrt, add_assoc]

theorem oneStrictBound_23 (a : ℝ) : |intermediateFieldBound a| < 1 := by
  have h := sqrt_pos.2 (addPos_11 a)
  rw [intermediateFieldBound, ← div_eq_mul_inv, abs_div, abs_of_pos h, div_lt_one h]
  exact lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)

theorem aEqB_41 {a b : ℝ} (h : intermediateFieldBound a = intermediateFieldBound b) : a = b := by
  rw [genIdentity_28, genIdentity_28, sin_arctan, sin_arctan] at h
  exact arctan_injective (by rw [arctan_eq_arcsin, arctan_eq_arcsin, h])

theorem mulEqU {c u : ℝ} (h : |u| < c) : ∃ a, c * intermediateFieldBound a = u := by
  have c0 := (abs_nonneg u).trans_lt h
  have k : |u / c| < 1 := by rwa [abs_div, abs_of_pos c0, div_lt_one c0]
  rw [abs_lt] at k
  refine ⟨tan (arcsin (u / c)), ?_⟩
  rw [genIdentity_28, arctan_tan (neg_pi_div_two_lt_arcsin.2 k.1) (arcsin_lt_pi_div_two.2 k.2), sin_arcsin k.1.le k.2.le,
    mul_div_cancel₀ _ c0.ne']

theorem mulLeC {c : ℝ} (h : 0 ≤ c) (a : ℝ) : |c * intermediateFieldBound a| ≤ c := by
  rw [abs_mul, abs_of_nonneg h]; exact mul_le_of_le_one_right h (oneStrictBound_23 a).le

theorem valuationBoundStrictBound (a : ℝ) : 1 / 3 < valuationBound_18 a := by rw [valuationBoundEqExp]; linarith [exp_pos (arsinh a)]
theorem valuationBoundPos (a : ℝ) : 0 < (valuationBound_18 a)⁻¹ ∧ (valuationBound_18 a)⁻¹ < 3 :=
  ⟨inv_pos.2 (by linarith [valuationBoundStrictBound a]), inv_lt_of_inv_lt₀ three_pos (by linarith [valuationBoundStrictBound a])⟩

def mvPolynomialEqDet (l : EncArrTopEncData g) (a : ℝ) : ℝ :=
  l.elim (fun _ => 3 / 4 * intermediateFieldBound a) fun p => if p.1.1 = p.1.2 then (valuationBound_18 a)⁻¹ / 2 - 1 else 3 / 4 * intermediateFieldBound a
def isNonarchimedeanFactorial (x : EncArrTopEncData g → ℝ) : EncArrTopEncData g → ℝ := fun l => tan (π / 2 * mvPolynomialEqDet l (x l))

theorem transLtElimInrEq (x : EncArrTopEncData g → ℝ) (l : EncArrTopEncData g) : polynomialMvPolynomial (isNonarchimedeanFactorial x l) = mvPolynomialEqDet l (x l) := by
  have h := fun a => (mulLeC (c := 3 / 4) (by norm_num) a).trans_lt (show (3 / 4 : ℝ) < 1 by norm_num)
  refine tanEqU ?_
  rcases l with p | p
  · exact h _
  · simp only [mvPolynomialEqDet, Sum.elim_inr]
    split_ifs
    exacts [abs_lt.2 ⟨by linarith [(valuationBoundPos (x (.inr p))).1], by linarith [(valuationBoundPos (x (.inr p))).2]⟩, h _]

theorem xEqY_55 {x y : EncArrTopEncData g → ℝ} (h : isNonarchimedeanFactorial x = isNonarchimedeanFactorial y) : x = y := funext fun l => by
  have k := (transLtElimInrEq x l).symm.trans (h ▸ transLtElimInrEq y l)
  rcases l with p | p
  · exact aEqB_41 (mul_left_cancel₀ (by norm_num) k)
  · simp only [mvPolynomialEqDet, Sum.elim_inr] at k
    split_ifs at k
    · have : valuationBound_18 (x (.inr p)) = valuationBound_18 (y (.inr p)) := inv_injective (by linarith)
      rw [valuationBoundEqExp, valuationBoundEqExp] at this
      exact arsinh_injective (exp_injective (add_left_cancel this))
    · exact aEqB_41 (mul_left_cancel₀ (by norm_num) k)

theorem matrixLogEqInl (p : ConstVarSaturationData g) (x : EncArrTopEncData g → ℝ) : matrixLog p (isNonarchimedeanFactorial x) = 3 / 4 * intermediateFieldBound (x (.inl p)) := transLtElimInrEq x _
theorem inrIdentity_31 {i j : Fin g} (h : i < j) (x : EncArrTopEncData g → ℝ) : isUnitIffEval i j (isNonarchimedeanFactorial x) = 3 / 4 * intermediateFieldBound (x (.inr ⟨(i, j), h.le⟩)) := by
  rw [isUnitIffEval, dif_pos h]; exact (transLtElimInrEq x _).trans (if_neg h.ne)
theorem rangeInclusionEqValuationBound (i : Fin g) (x : EncArrTopEncData g → ℝ) : rangeInclusion i (isNonarchimedeanFactorial x) = (valuationBound_18 (x (.inr ⟨(i, i), le_rfl⟩)))⁻¹ := by
  rw [rangeInclusion, dif_pos i.2]
  simp only [transLtElimInrEq, mvPolynomialEqDet, Sum.elim_inr, if_true, Fin.eta]
  ring

theorem rangeInclusionIdentity_5 (t : EncArrTopEncData g → ℝ) (i : Fin g) : rangeInclusion i t * ddImpl i t = (eeImpl i t)⁻¹ := by
  rw [ddImpl, addEqRangeInclusion, mul_inv, mul_left_comm, mul_inv_cancel₀ (rangeInclusionPos _ t).1.ne', mul_one]

theorem mulLeMulOfNonnegRightPosLe (x : EncArrTopEncData g → ℝ) : (∀ i j : Fin g, (i : ℕ) + 1 = j → ddImpl i (isNonarchimedeanFactorial x) ≤ 3 * ddImpl j (isNonarchimedeanFactorial x)) ∧
    ∀ i : Fin g, (i : ℕ) = 0 → 1 / 3 ≤ ddImpl i (isNonarchimedeanFactorial x) := by
  have k : ∀ j : Fin g, (eeImpl j (isNonarchimedeanFactorial x))⁻¹ ≤ 3 * ddImpl j (isNonarchimedeanFactorial x) := fun j => by
    rw [← rangeInclusionIdentity_5, rangeInclusionEqValuationBound]; exact mul_le_mul_of_nonneg_right (valuationBoundPos _).2.le ((ptsLeDetIdentity _).pos j).le
  refine ⟨fun i j h => by have := k j; rwa [← h] at this, fun i h => ?_⟩
  have := k i
  rw [h, show eeImpl 0 (isNonarchimedeanFactorial x) = 1 from rfl, inv_one] at this
  linarith

theorem pointSubmoduleIdentity_7 {ν Y : Fin g → Fin g → ℝ} {d : Fin g → ℝ} {η : ℝ} (X : ConstVarSaturationData g → ℝ) (hX : ∀ p, |X p| < 3 / 4)
    (n1 : ∀ i, ν i i = 1) (n2Impl : ∀ i j, i < j → |ν i j| ≤ 1 / 2) (d0 : ∀ i, 0 < d i)
    (d1 : ∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) (d2 : ∀ i : Fin g, (i : ℕ) = 0 → 1 / 2 ≤ d i)
    (hη : ∀ i, 8 * η ≤ d i) (h : ∀ i j, i ≤ j → |valuationLtOne_5 Y i j - d i * ν i j| ≤ η) :
    ∃ x, (∀ p, matrixLog p (isNonarchimedeanFactorial x) = X p) ∧ ∀ i j, i ≤ j → pointSubmodule_2 i j (isNonarchimedeanFactorial x) = Y i j := by
  obtain ⟨t, a1, a2, a3⟩ := pointSubmoduleIdentity_2 X (fun p => (hX p).trans (by norm_num)) n1 n2Impl d0 d1 d2 hη h
  have w : ∀ i, d i - η ≤ ddImpl i t ∧ ddImpl i t ≤ d i + η := fun i => by
    have := abs_le.1 (h i i le_rfl)
    rw [n1, ← a2] at this
    constructor <;> linarith [this.1, this.2]
  have k : ∀ l, ∃ a, mvPolynomialEqDet l a = polynomialMvPolynomial (t l) := by
    rintro (p | ⟨⟨i, j⟩, hij⟩)
    · exact mulEqU (show |matrixLog p t| < _ from a1 p ▸ hX p)
    rcases hij.eq_or_lt with e | l
    · obtain rfl : i = j := e
      have addBound : rangeInclusion i t < 3 := lt_of_mul_lt_mul_right (a := ddImpl i t) (by
        rw [rangeInclusionIdentity_5]
        obtain ⟨_ | k, hk⟩ := i
        · rw [show eeImpl _ t = 1 from rfl, inv_one]; linarith [(w ⟨0, hk⟩).1, hη ⟨0, hk⟩, d2 ⟨0, hk⟩ rfl]
        · have hk' := Nat.lt_of_succ_lt hk
          change ddImpl ⟨k, hk'⟩ t < _
          linarith [(w ⟨k, hk'⟩).2, (w ⟨k + 1, hk⟩).1, hη ⟨k + 1, hk⟩, d1 ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl, d0 ⟨k + 1, hk⟩])
        ((ptsLeDetIdentity t).pos i).le
      have zMod_4 : 0 < (rangeInclusion i t)⁻¹ - 1 / 3 := by rw [sub_pos, one_div]; exact inv_strictAnti₀ (rangeInclusionPos _ t).1 addBound
      refine ⟨sinh (log ((rangeInclusion i t)⁻¹ - 1 / 3)), ?_⟩
      simp only [mvPolynomialEqDet, Sum.elim_inr, if_true]
      rw [valuationBoundEqExp, arsinh_sinh, exp_log zMod_4, add_sub_cancel, inv_inv, rangeInclusion, dif_pos i.2]
      ring
    · have l : i < j := l
      have e := mulIdentity_201 (aevalIdentity t) (ptsLeDetIdentity t).pos (fun i j l => (a3 i j l).symm) i j hij
      have b := abs_sub_abs_le_abs_sub (valuationLtOne_5 Y i j) (d i * ν i j)
      have c := h i j hij
      rw [e] at b c
      rw [abs_mul, abs_mul, abs_of_pos (d0 i), abs_of_pos ((ptsLeDetIdentity t).pos i)] at b
      have : |isUnitIffEval i j t| < 3 / 4 := lt_of_mul_lt_mul_left (a := ddImpl i t) (by
        linarith [(w i).1, hη i, d0 i, mul_le_mul_of_nonneg_left (n2Impl i j l) (d0 i).le]) ((ptsLeDetIdentity t).pos i).le
      rw [isUnitIffEval, dif_pos l] at this
      simp only [mvPolynomialEqDet, Sum.elim_inr, if_neg l.ne]
      exact mulEqU this
  choose x hx using k
  obtain rfl : isNonarchimedeanFactorial x = t := funext fun l => sEqT_2 ((transLtElimInrEq x l).trans (hx l))
  exact ⟨x, a1, a3⟩

theorem powBoundInProof_606 {Y : Matrix (Fin g) (Fin g) ℝ} {N ε : ℝ} (inlInr_2 : 0 < N) (h1 : ∀ i, 1 < N * Y i i)
    (h2 : ∀ m : Fin g → ℝ, m ≠ 0 → ∑ i, Y i i * m i ^ 2 < N * (m ⬝ᵥ Y *ᵥ m)) {m : Fin g → ℝ} (h : ∀ i, |(Y *ᵥ m) i| ≤ ε)
    (i : Fin g) : |m i| ≤ N ^ 2 * (g * ε) := by
  obtain ⟨a, -, ha⟩ := exists_max_image univ (fun j => |m j|) ⟨i, mem_univ i⟩
  have e0 := (abs_nonneg _).trans (h i)
  refine (ha i (mem_univ i)).trans ?_
  rcases eq_or_ne (m a) 0 with z | z
  · rw [z, abs_zero]; positivity
  have k1Impl := h2 m fun e => z (congrFun e a)
  have k2Impl := single_le_sum (f := fun i => Y i i * m i ^ 2) (fun i _ => mul_nonneg
    ((mul_pos_iff_of_pos_left inlInr_2).1 (one_pos.trans (h1 i))).le (sq_nonneg _)) (mem_univ a)
  have k3 : m ⬝ᵥ Y *ᵥ m ≤ g * (|m a| * ε) := (le_abs_self _).trans (absSumLeSumAbsSumLeCardNsmul univ (by positivity) fun j _ =>
    (abs_mul _ _).trans_le (mul_le_mul (ha j (mem_univ j)) (h j) (abs_nonneg _) (abs_nonneg _)))
  have k4 := mul_le_mul_of_nonneg_left ((k2Impl.trans k1Impl.le).trans (mul_le_mul_of_nonneg_left k3 inlInr_2.le)) inlInr_2.le
  have k5 := mul_le_mul_of_nonneg_right (h1 a).le (sq_nonneg (m a))
  rw [← sq_abs] at k4 k5
  exact le_of_mul_le_mul_left (by linarith) (abs_pos.2 z)

section
variable {ι : Type} {L : List (submoduleInProof_4 ι)} (hL : ∀ l, (fun x : ι → ℝ => (√(1 + x l * x l))⁻¹) ∈ L)
include hL

theorem mulMemPow (c : ℝ) (l : ι) : (fun x => c * intermediateFieldBound (x l)) ∈ W L ^ 2 :=
  Submodule.smul_mem _ c (A.mulMemIteratedPreimage ((pow_one (W L)).ge (coneLam l)) (w1Impl (hL l)))

theorem valuationBoundMemPow (l : ι) : (fun x => valuationBound_18 (x l)) ∈ W L ^ 3 :=
  have c := (pow_one (W L)).ge (coneLam l)
  add_mem (add_mem (supportedMembership _) (up (by norm_num) c)) (A.mulMemIteratedPreimage (add_mem (supportedMembership 1) (A.mulMemIteratedPreimage c c)) (w1Impl (hL l)))

theorem pointSubmoduleMemPow_2 (e : EncArrTopEncData g → ι) (i j : Fin g) : (fun x => pointSubmodule_2 i j (isNonarchimedeanFactorial (x ∘ e))) ∈ W L ^ (3 * g + 2 + 2) := by
  have a : ∀ i j, (fun x => isUnitIffEval i j (isNonarchimedeanFactorial (x ∘ e))) ∈ W L ^ 2 := fun i j => by
    by_cases h : i < j
    · simp only [inrIdentity_31 h]; exact mulMemPow hL _ _
    · rw [isUnitIffEval, dif_neg h]; exact supportedMembership _
  have b : ∀ k ≤ g, (fun x => (eeImpl k (isNonarchimedeanFactorial (x ∘ e)))⁻¹) ∈ W L ^ (3 * k) := fun k hk => by
    induction k with
    | zero => exact supportedMembership (1 : ℝ)⁻¹
    | succ k ih =>
      simp only [addEqRangeInclusion, mul_inv, rangeInclusionEqValuationBound ⟨k, hk⟩, inv_inv]
      exact A.mulMemIteratedPreimage (ih (Nat.le_of_succ_le hk)) (valuationBoundMemPow hL _)
  have c : (fun x => pointSubmodule_2 i j (isNonarchimedeanFactorial (x ∘ e))) =
      ∑ k : Fin g, (fun x => (eeImpl (k + 1) (isNonarchimedeanFactorial (x ∘ e)))⁻¹) * (fun x => isUnitIffEval k i (isNonarchimedeanFactorial (x ∘ e))) * fun x => isUnitIffEval k j (isNonarchimedeanFactorial (x ∘ e)) :=
    funext fun x => by simp [pointSubmodule_2, iioInProof, ddImpl]
  rw [c]
  exact sum_mem fun k _ => A.mulMemIteratedPreimage (A.mulMemIteratedPreimage (up (Nat.mul_le_mul_left 3 k.2) (b _ k.2)) (a k i)) (a k j)

theorem sqrtPosAddPos [Fintype ι] [DecidableEq ι] (h : ∀ f ∈ L, ∃ l, (fun x : ι → ℝ => (√(1 + x l * x l))⁻¹) = f) : SubringPullCondition_3 4 L := by
  intro f hf
  obtain ⟨l, rfl⟩ := h f hf
  have p := fun a => (sqrt_pos.2 (addPos_11 a)).ne'
  refine ⟨fun k => (ContDiff.sqrt (by fun_prop) fun x => (addPos_11 _).ne').inv fun x => p _, fun j => ?_⟩
  have d : ∀ a : ℝ, HasDerivAt (fun a : ℝ => (√(1 + a * a))⁻¹)
      (-(a * ((√(1 + a * a))⁻¹ * ((√(1 + a * a))⁻¹ * (√(1 + a * a))⁻¹)))) a := fun a =>
    (((((hasDerivAt_id' a).fun_mul (hasDerivAt_id' a)).const_add 1).sqrt (addPos_11 a).ne').fun_inv (p a)).congr_deriv (by
      have := p a
      field_simp
      ring)
  have w := w1Impl (hL l)
  refine Set.mem_of_eq_of_mem (funext fun x => (fderivIdentity_31 (u := fun x => x l) (differentiableAt_apply l x) (d (x l)) _).trans
    (congrArg _ (DFunLike.congr_fun (hasFDerivAt_apply l x).fderiv _))) ?_
  exact A.mulMemIteratedPreimage (D' := 0) (neg_mem (A.mulMemIteratedPreimage ((pow_one (W L)).ge (coneLam l)) (A.mulMemIteratedPreimage w (A.mulMemIteratedPreimage w w)))) (supportedMembership _)
end

end SiegelOptimalBounds.DeprecatedContDiffTheory
