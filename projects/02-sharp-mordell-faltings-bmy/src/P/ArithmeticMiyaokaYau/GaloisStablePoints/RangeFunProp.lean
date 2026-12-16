import P.ArithmeticMiyaokaYau.GaloisStablePoints.ArithmeticEffectiveFormCondition
import P.ArithmeticMiyaokaYau.GaloisStablePoints.IsNonarchimedeanIff

noncomputable section

namespace Arithmetic.EffectiveFormImpl

open Parshin Parshin.PluricanonicalDegree
open Module FunctionFieldCurves NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

theorem rangeFunProp : LamConditionProCondition := by
  intro pl finsuppAntidiagIffDegree ⟨c₁, t₁, hc₁⟩ ⟨c₂, t₂, hc₂⟩
  refine ⟨fun p => c₂ (p.1, p.2.2) * (∑ s ∈ Finset.range (p.2.1 + 1), c₁ (p.1, s) + 1), .lamGtMul (by fun_prop)
    ((AbsSumLeSumAbsAddLeAddLeftTheory.isNonarchimedeanIff (f := fun q : (ℕ × ℕ × ℕ) × ℕ => c₁ (q.1.1, q.2)) (by fun_prop) (by fun_prop)).lamGtAdd
      (.const _)), fun d N₀ J => ?_⟩
  obtain ⟨A, eA, hA, hce⟩ := hc₂ d J
  choose Cb eCImpl sizesInProof_6 hUnivGtGood using fun s => hc₁ d s
  have hS : 0 ≤ ∑ s ∈ Finset.range (N₀ + 1), Cb s := Finset.sum_nonneg fun s _ => sizesInProof_6 s
  refine ⟨A * (∑ s ∈ Finset.range (N₀ + 1), Cb s + 1), by simp only [eA, eCImpl], by positivity, ?_⟩
  clear eA eCImpl hc₁ hc₂
  intro F K _ _ _ _ _ _ n C hd P X s r g n₀ n₁ b u η B e R rankOneInProof hmo hgen hg h₀ h₁ hodd logHeightLeNum depCondition_7 hR
  obtain ⟨S₀, hCardIdentity_4, hunImpl⟩ := hUnivGtGood s F hd b rankOneInProof.points
  have hν : ∀ l, ∃ κ : IntMetricSpaceMulActionDepClass g J, R l < 2 * g - 2 → OddAbsoluteValueCondition C X g l κ.ν κ.m ∧ κ.addBound_20 ≤ R l := fun l =>
    (hR l).elim (fun h => ⟨0, fun h' => (h'.not_ge h).elim⟩) fun ⟨κ, h⟩ => ⟨κ, fun _ => h⟩
  choose ν hν using hν
  obtain ⟨c, q, ⟨hq, hq', hc⟩, hcert⟩ := hce F K n C hd P X s r N₀ g n₀ n₁ b u η B e
    (S₀.filter fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1) ν rankOneInProof hmo hgen hg h₀ h₁ hodd logHeightLeNum depCondition_7
    fun l hl => ⟨(Finset.mem_filter.1 hl).2.2, (hν l (Finset.mem_filter.1 hl).2.1).1⟩
  have hh : A * (B + ∑ l ∈ S₀.filter fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1, dNotMemAdjoin l + valuationLtOne_5 F + 1) ≤
      A * (∑ s ∈ Finset.range (N₀ + 1), Cb s + 1) * (B + ht b + valuationLtOne_5 F + 1) := by
    have hb0Impl : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
    have hL := (pl.plain F).2.2.2.1
    have hB : 0 ≤ B := by obtain ⟨κ, _, h, _⟩ := depCondition_7; simpa using h ∅
    have y1Impl : Cb s ≤ ∑ s ∈ Finset.range (N₀ + 1), Cb s :=
      Finset.single_le_sum (fun s _ => sizesInProof_6 s) (Finset.mem_range.2 (by have := rankOneInProof.le; omega))
    have y2 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset
      (fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1) S₀) fun l _ _ => (P.valuePos_17 l).le).trans hCardIdentity_4
    have hRLeY : Cb s * (ht b + 1) ≤ (∑ s ∈ Finset.range (N₀ + 1), Cb s) * (B + ht b + valuationLtOne_5 F + 1) :=
      mul_le_mul y1Impl (by linarith) (by positivity) hS
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hA
  refine ⟨c, q, ⟨hq, hq'.trans hh, fun k w hw => ⟨(hc k w hw).1, fun i => ((hc k w hw).2 i).trans hh⟩⟩, ?_⟩
  clear hh hc hq' hce hUnivGtGood
  intro v l t hvImpl ht e
  have ha : HermiteCondition v l := ⟨hvImpl, t, ht, e⟩
  have hχ : (0 : ℝ) ≤ 2 * g - 2 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  obtain ⟨-, p1, p2⟩ := finsuppAntidiagIffDegree.pole v s r b u
  obtain ⟨p2, p3Impl⟩ := p2 hvImpl _ (P.prime l).ne_zero (hmo.fin v hvImpl _ (P.prime l) (ha.oneStrictBound_8 (P.lt l)))
  have hn := P.valuePos_17 l
  have hr := P.valueNonneg_121 l
  have inlInr : 0 < l (N₀.factorial : F) := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 N₀.factorial_ne_zero)
  have hN1 : l (N₀.factorial : F) ≤ 1 := (ha.finitePlaceLeOne _).1 (by simpa using oneBound_29 hvImpl N₀.factorial)
  have hN := Real.log_nonpos inlInr.le hN1
  have hR0Impl : 0 ≤ R l * dNotMemAdjoin l := mul_nonneg ((hR l).elim hχ.trans fun ⟨κ, _, h⟩ => le_trans (add_nonneg
    (mul_nonneg hχ (sub_nonneg.2 κ.oneBound_32)) (mul_nonneg zero_le_three κ.valueNonneg_102)) h) hn.le
  have e1 : v (up (P.π l / P.p l)) = Real.exp (t * P.hasDerivAtEqEta l) := by
    rw [e, FinitePlacePrimePrimeData.hasDerivAtEqEta, Real.rpow_def_of_pos (by rw [map_div₀]; exact div_pos (P.aIdentity l) (P.castPosOutLt l)), mul_comm]
  have all : valuationEqOne_2 v b u 1 ≤ t * (P.hasDerivAtEqEta l + dNotMemAdjoin l) := by
    refine p1 _ (by positivity) fun a π => ?_
    have e2 : v (P.p l) = Real.exp (-(t * (P.hasDerivAtEqEta l + dNotMemAdjoin l))) := by
      have := e (P.p l)
      rw [Real.rpow_def_of_pos (P.castPosOutLt l), up, map_natCast (algebraMap F AlgebraicClosureCarrier)] at this
      rw [this, P.logIdentity_24]; congr 1; ring
    have := p3Impl a π
    rw [map_mul, e2, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one] at this
    exact this
  have all' := mul_le_mul_of_nonneg_left (p2.trans all) hχ
  have z1Impl := mul_nonneg ht.le (mul_nonneg hχ (neg_nonneg.2 hN))
  have z2Impl := mul_nonneg ht.le hR0Impl
  by_cases c1 : R l < 2 * g - 2
  swap
  · have := not_lt.1 c1
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hn.le) ht.le
    exact .inl (by nlinarith)
  by_cases c2 : l (N₀.factorial : F) = 1
  swap
  · have h1 := Real.log_le_log inlInr (P.top l _ (hN1.lt_of_ne c2))
    rw [P.size, Real.log_exp] at h1
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hχ) ht.le
    exact .inl (by nlinarith)
  by_cases c3Impl : l ∈ S₀
  swap
  · have h1 := hunImpl l c3Impl v ha
    have h2 := finsuppAntidiagIffDegree.unit F P s r b u η v l rankOneInProof.points hmo ha h1
    have h3 : valuationEqOne_2 v b u r ≤ t * P.hasDerivAtEqEta l := p2.trans (p1 _ (by positivity) fun a π => by
      by_cases hπ : π.1 = π.2
      · simp [mvPolynomialInProof_3, hπ, (Real.exp_pos _).le]
      · rw [mvPolynomialInProof_3, map_div₀, h1.2 _ _ hπ, div_one, ← e1, sub_eq_add_neg]
        exact (hvImpl _ _).trans (max_le (h2 a _) (by rw [v.map_neg]; exact h2 a _)))
    have := mul_le_mul_of_nonneg_left h3 hχ
    exact .inl (by nlinarith)
  obtain ⟨h1, h2⟩ := hcert l (Finset.mem_filter.2 ⟨c3Impl, c1, c2⟩)
  obtain ⟨h3, h3Impl⟩ := h2 v ha ⟨0, by omega⟩
  rw [e1, Real.log_exp] at h3
  refine .inr ⟨ha.factorizationIdentity c2, _, ν l, _, by positivity, h3, h3Impl, ?_⟩
  have h4 : rankLeMinpoly v (up q) = t * dNotMemAdjoin l := by
    rw [rankLeMinpoly, e, h1, P.size, Real.log_rpow (Real.exp_pos _), Real.log_exp, mul_neg, neg_neg]
    exact max_eq_right (by positivity)
  have h5 := mul_le_mul_of_nonneg_right (hν l c1).2 (mul_pos ht hn).le
  have h6Impl := mul_nonneg (sub_nonneg.2 (ν l).oneBound_32) (mul_pos ht hn).le
  have h7 := mul_le_mul_of_nonneg_left p2 hχ
  have h8Impl : max (t * P.hasDerivAtEqEta l) (valuationEqOne_2 v b u 1 - (ν l).α * (t * dNotMemAdjoin l)) ≤ t * P.hasDerivAtEqEta l + (1 - (ν l).α) * (t * dNotMemAdjoin l) :=
    max_le (by linarith) (by linarith)
  have h9Impl := mul_le_mul_of_nonneg_left h8Impl hχ
  rw [IntMetricSpaceMulActionDepClass.addBound_20] at h5
  rw [h4]
  linarith

end Arithmetic.EffectiveFormImpl
