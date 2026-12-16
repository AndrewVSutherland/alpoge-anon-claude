import P.CurvesOverFunctionFields.GaussValuations.FoundationsLemmas
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Valuation.ExtendToLocalization

noncomputable section

namespace Arithmetic.Parshin.Val

open FunctionFieldCurves IntermediateField Polynomial
open scoped NNReal

namespace MemSuppIffExtendToLocalizationTheory

variable {k : Type} [Field k]

theorem valueNonneg_104 (hP : ValuationCondition_7) (β : Valuation k ℝ≥0) (c : k) {ρ : ℝ} (hρ : 0 < ρ)
    (p : k[X]) : 0 ≤ algebraicIndependentIdentity (logHeightLeFinrank_2 β) p c ρ := by
  obtain ⟨j, hj⟩ := (hP k β c ρ hρ).hitImpl p
  rw [hj]
  exact mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hρ.le _)

def valuationInProof_84 (hP : ValuationCondition_7) (β : Valuation k ℝ≥0) (c : k) (ρ : ℝ) (hρ : 0 < ρ) :
    Valuation k[X] ℝ≥0 where
  toFun p := (algebraicIndependentIdentity (logHeightLeFinrank_2 β) p c ρ).toNNReal
  map_zero' := by
    show (algebraicIndependentIdentity (logHeightLeFinrank_2 β) 0 c ρ).toNNReal = 0
    rw [((hP k β c ρ hρ).zero 0).2 rfl, Real.toNNReal_zero]
  map_one' := by
    show (algebraicIndependentIdentity (logHeightLeFinrank_2 β) 1 c ρ).toNNReal = 1
    have h := (hP k β c ρ hρ).const 1
    rw [map_one, map_one, NNReal.coe_one] at h
    rw [h, Real.toNNReal_one]
  map_mul' p q := by
    show (algebraicIndependentIdentity (logHeightLeFinrank_2 β) (p * q) c ρ).toNNReal =
      (algebraicIndependentIdentity (logHeightLeFinrank_2 β) p c ρ).toNNReal * (algebraicIndependentIdentity (logHeightLeFinrank_2 β) q c ρ).toNNReal
    rw [(hP k β c ρ hρ).mul p q, Real.toNNReal_mul (valueNonneg_104 hP β c hρ p)]
  map_add_le_max' p q := by
    show (algebraicIndependentIdentity (logHeightLeFinrank_2 β) (p + q) c ρ).toNNReal ≤
      max (algebraicIndependentIdentity (logHeightLeFinrank_2 β) p c ρ).toNNReal (algebraicIndependentIdentity (logHeightLeFinrank_2 β) q c ρ).toNNReal
    exact (Real.toNNReal_le_toNNReal ((hP k β c ρ hρ).add p q)).trans
      (Monotone.map_max (fun _ _ h => Real.toNNReal_le_toNNReal h)).le

theorem valuationIdentity_215 (hP : ValuationCondition_7) (β : Valuation k ℝ≥0) (c : k) (ρ : ℝ) (hρ : 0 < ρ)
    (p : k[X]) : (valuationInProof_84 hP β c ρ hρ p : ℝ) = algebraicIndependentIdentity (logHeightLeFinrank_2 β) p c ρ :=
  Real.coe_toNNReal _ (valueNonneg_104 hP β c hρ p)

theorem nonZeroDivisorsLeValuation_2 (hP : ValuationCondition_7) (β : Valuation k ℝ≥0) (c : k) (ρ : ℝ) (hρ : 0 < ρ) :
    nonZeroDivisors k[X] ≤ (valuationInProof_84 hP β c ρ hρ).supp.primeCompl := by
  intro p hp
  rw [mem_nonZeroDivisors_iff_ne_zero] at hp
  change p ∉ (valuationInProof_84 hP β c ρ hρ).supp
  rw [Valuation.mem_supp_iff]
  intro h0
  apply hp
  apply ((hP k β c ρ hρ).zero p).1
  rw [← valuationIdentity_215 hP β c ρ hρ, h0, NNReal.coe_zero]

def valuationRatFunc_2 (hP : ValuationCondition_7) (β : Valuation k ℝ≥0) (c : k) (ρ : ℝ) (hρ : 0 < ρ) :
    Valuation (RatFunc k) ℝ≥0 :=
  (valuationInProof_84 hP β c ρ hρ).extendToLocalization (nonZeroDivisorsLeValuation_2 hP β c ρ hρ) (RatFunc k)

theorem existsIsAlgClosedSubring (hE : NodalReduction.IsAlgebraicValuationCondition_2) (hP : ValuationCondition_7) {K : Type} [Field K] [Algebra k K]
    (β : Valuation k ℝ≥0) (x : K) (c : k) (ρ : ℝ) (hρ : 0 < ρ) (hx : Transcendental k x)
    (halg : Algebra.IsAlgebraic k⟮x⟯ K) : ∃ w, ValuationAlgebraMapNatTraceDualData β x c ρ w := by
  let e := RatFunc.algEquivOfTranscendental x hx
  let v : Valuation k⟮x⟯ ℝ≥0 := (valuationRatFunc_2 hP β c ρ hρ).comap e.symm.toRingEquiv.toRingHom
  obtain ⟨w, hw⟩ := hE k⟮x⟯ K v
  refine ⟨w, fun p => ?_⟩
  have h1 : aeval x p = algebraMap k⟮x⟯ K (aeval (AdjoinSimple.gen k x) p) := by
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  rw [h1, hw, ← valuationIdentity_215 hP β c ρ hρ]
  congr 1
  simp [v, e, valuationRatFunc_2, Valuation.comap_apply]

theorem factorizationStrictBound (β : Valuation k ℝ≥0) {e : k} (he : e ≠ 0) : (0 : ℝ) < β e := by
  have h : β e ≠ 0 := (Valuation.ne_zero_iff β).2 he
  exact_mod_cast pos_iff_ne_zero.2 h

theorem algebraMapInProof_79 (hP : ValuationCondition_7) {K : Type} [Field K] [Algebra k K]
    (β : Valuation k ℝ≥0) (x : K) (c e : k) (he : e ≠ 0) (w : Valuation K ℝ≥0)
    (hD : ValuationAlgebraMapNatTraceDualData β x c (β e) w) :
    ContinuousOnPtsCondition β w ((x - algebraMap k K c) / algebraMap k K e) := by
  have L := hP k β c (β e) (factorizationStrictBound β he)
  have effectiveForm_25 : β e ≠ 0 := (Valuation.ne_zero_iff β).2 he
  have hc : ∀ a, w (algebraMap k K a) = β a := by
    intro a
    have h := hD (C a)
    rw [aeval_C, L.const] at h
    exact_mod_cast h
  intro c'
  refine ⟨hc c', ?_⟩
  have hK : algebraMap k K e ≠ 0 := (_root_.map_ne_zero _).2 he
  have h2 : (x - algebraMap k K c) / algebraMap k K e - algebraMap k K c' =
      aeval x (X - C (c + e * c')) / algebraMap k K e := by
    rw [map_sub, aeval_X, aeval_C, map_add, map_mul]
    field_simp
    ring
  rw [h2, map_div₀, hc e]
  have h3 := hD (X - C (c + e * c'))
  rw [L.lin, show c - (c + e * c') = -(e * c') by ring, Valuation.map_neg, map_mul] at h3
  have h5 : w (aeval x (X - C (c + e * c'))) = β e * max 1 (β c') := by
    apply NNReal.coe_injective
    rw [h3]
    push_cast
    rw [mul_max_of_nonneg _ _ (NNReal.coe_nonneg _), mul_one]
  rw [h5, mul_div_cancel_left₀ _ effectiveForm_25]

theorem valuationNeZeroIff_2 (hP : ValuationCondition_7) {K : Type} [Field K] [Algebra k K] [IsAlgClosed k]
    (β : Valuation k ℝ≥0) (x : K) (c e : k) (he : e ≠ 0) (w : Valuation K ℝ≥0)
    (hG : ContinuousOnPtsCondition β w ((x - algebraMap k K c) / algebraMap k K e)) : ValuationAlgebraMapNatTraceDualData β x c (β e) w := by
  have L := hP k β c (β e) (factorizationStrictBound β he)
  have effectiveForm_25 : β e ≠ 0 := (Valuation.ne_zero_iff β).2 he
  have hK : algebraMap k K e ≠ 0 := (_root_.map_ne_zero _).2 he
  have hc : ∀ a, w (algebraMap k K a) = β a := fun a => (hG a).1
  have hC : ∀ a, (w (aeval x (C a)) : ℝ) = algebraicIndependentIdentity (logHeightLeFinrank_2 β) (C a) c (β e) := by
    intro a
    rw [aeval_C, hc, L.const]
  have hM : ∀ p q, (w (aeval x p) : ℝ) = algebraicIndependentIdentity (logHeightLeFinrank_2 β) p c (β e) →
      (w (aeval x q) : ℝ) = algebraicIndependentIdentity (logHeightLeFinrank_2 β) q c (β e) →
      (w (aeval x (p * q)) : ℝ) = algebraicIndependentIdentity (logHeightLeFinrank_2 β) (p * q) c (β e) := by
    intro p q hp hq
    rw [map_mul, map_mul, NNReal.coe_mul, hp, hq, L.mul]
  have hL : ∀ r, (w (aeval x (X - C r)) : ℝ) = algebraicIndependentIdentity (logHeightLeFinrank_2 β) (X - C r) c (β e) := by
    intro r
    have h2 : aeval x (X - C r) = algebraMap k K e *
        ((x - algebraMap k K c) / algebraMap k K e - algebraMap k K ((r - c) / e)) := by
      rw [map_sub, aeval_X, aeval_C, map_div₀, map_sub]
      field_simp
      ring
    rw [h2, map_mul, (hG _).2, hc, L.lin, map_div₀, Valuation.map_sub_swap β c r,
      NNReal.coe_mul, NNReal.coe_max, NNReal.coe_one, NNReal.coe_div,
      mul_max_of_nonneg _ _ (NNReal.coe_nonneg _), mul_one,
      mul_div_cancel₀ _ (NNReal.coe_ne_zero.2 effectiveForm_25)]
  intro p
  have hprodImpl : ∀ s : Multiset k, (w (aeval x (s.map fun a => X - C a).prod) : ℝ) =
      algebraicIndependentIdentity (logHeightLeFinrank_2 β) (s.map fun a => X - C a).prod c (β e) := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      rw [Multiset.map_zero, Multiset.prod_zero, ← C_1]
      exact hC 1
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact hM _ _ (hL a) ih
  rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := p))]
  exact hM _ _ (hC _) (hprodImpl _)

end MemSuppIffExtendToLocalizationTheory

open MemSuppIffExtendToLocalizationTheory in
theorem algebraMapInProof_42 : ValuationConditionProCondition_2 := by
  intro hE hP k K _ _ _ β x c
  refine ⟨fun ρ hρ hx halg => existsIsAlgClosedSubring hE hP β x c ρ hρ hx halg, fun _ e he w => ?_⟩
  exact ⟨algebraMapInProof_79 hP β x c e he w, valuationNeZeroIff_2 hP β x c e he w⟩

end Arithmetic.Parshin.Val
