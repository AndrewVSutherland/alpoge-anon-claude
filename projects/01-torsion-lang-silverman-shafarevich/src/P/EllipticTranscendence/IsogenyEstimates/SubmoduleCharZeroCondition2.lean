import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.RatFuncToAffine
import P.EllipticTranscendence.DifferentialElimination.IsAlgebraicAlgebraMap
import P.EllipticTranscendence.IsogenyEstimates.HeightDistinct

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace IsogenyEstimates.V.CardNsmulEqZeroLogHeightMulLeTheory

open Polynomial WeierstrassCurve.Affine NumberField Height

noncomputable section

section Basic

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

lemma evalEqArrIdentity (l x : F) : (f l).eval x = x * (x - 1) * (x - l) := by
  simp [f]

lemma derivativeEqArrIdentity (l x : F) : (derivative (f l)).eval x = 3 * x ^ 2 + 2 * arrIdentity l * x + l := by
  simp [f, arrIdentity, derivative_mul]
  ring

lemma ncardLeValuationIdentity (l : F) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] :
    (toAffinePoint_12 l C).ncard ≤ valuationIdentity l C := by
  unfold valuationIdentity
  calc (toAffinePoint_12 l C).ncard ≤ (C : Set (weierstrassCurveSubmodule l).toAffine.Point).ncard :=
        Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _)
    _ = Nat.card C := (Nat.card_coe_set_eq _).symm

lemma subsetToFinite (l : F) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] :
    (toAffinePoint_12 l C).Finite :=
  (Set.toFinite (C : Set (weierstrassCurveSubmodule l).toAffine.Point)).sdiff

lemma valuationIdentityPos (l : F) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] : 0 < valuationIdentity l C :=
  Nat.card_pos

lemma valuationIdentityEqZero_16 (l : F) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C]
    {T : (weierstrassCurveSubmodule l).toAffine.Point} (hT : T ∈ C) : valuationIdentity l C • T = 0 := by
  have h := congrArg Subtype.val (card_nsmul_eq_zero' (G := C) (x := ⟨T, hT⟩))
  rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero] at h
  exact h

end Basic

section Sums

variable {F : Type} [Field F]

lemma sumLeNcard (w : AbsoluteValue F ℝ) {α : Type*} {s : Set α} (hs : s.Finite) (g : α → F)
    (B : ℝ) (hB : ∀ i ∈ s, w (g i) ≤ B) : w (∑ᶠ i ∈ s, g i) ≤ s.ncard * B := by
  rw [finsum_mem_eq_finite_toFinset_sum g hs, Set.ncard_eq_toFinset_card s hs]
  calc w (∑ i ∈ hs.toFinset, g i) ≤ ∑ i ∈ hs.toFinset, w (g i) := w.sum_le _ _
    _ ≤ ∑ i ∈ hs.toFinset, B := Finset.sum_le_sum (fun i hi => hB i (hs.mem_toFinset.mp hi))
    _ = hs.toFinset.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

lemma sumLeB_6 (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y))
    {α : Type*} {s : Set α} (hs : s.Finite) (g : α → F) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ i ∈ s, w (g i) ≤ B) : w (∑ᶠ i ∈ s, g i) ≤ B := by
  rw [finsum_mem_eq_finite_toFinset_sum g hs]
  exact Finset.sum_induction _ (fun z => w z ≤ B)
    (fun a b ha hb => (hna a b).trans (max_le ha hb)) (by simpa using hB0)
    (fun i hi => hB i (hs.mem_toFinset.mp hi))

lemma addLeB (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y)) {a b : F}
    {B : ℝ} (ha : w a ≤ B) (hb : w b ≤ B) : w (a + b) ≤ B :=
  (hna a b).trans (max_le ha hb)

lemma subLeB (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y)) {a b : F}
    {B : ℝ} (ha : w a ≤ B) (hb : w b ≤ B) : w (a - b) ≤ B := by
  rw [sub_eq_add_neg]
  exact addLeB w hna ha (by rwa [AbsoluteValue.map_neg])

lemma mulBoundInProof_220 (w : AbsoluteValue F ℝ) {a b : F} {A B : ℝ} (ha : w a ≤ A) (hb : w b ≤ B)
    (hA : 0 ≤ A) : w (a * b) ≤ A * B := by
  rw [map_mul]
  exact mul_le_mul ha hb (w.nonneg _) hA

lemma powLeMax_6 (w : AbsoluteValue F ℝ) {a : F} {A : ℝ} (ha : w a ≤ A) (k : ℕ) :
    w (a ^ k) ≤ A ^ k := by
  rw [map_pow]
  exact pow_le_pow_left₀ (w.nonneg _) ha k

lemma ofNatLeB (w : AbsoluteValue F ℝ) (hint : ∀ k : ℕ, w (k : F) ≤ 1) (k : ℕ) [k.AtLeastTwo]
    {a : F} {B : ℝ} (ha : w a ≤ B) : w ((OfNat.ofNat k : F) * a) ≤ B := by
  have h : w ((k : F) * a) ≤ B := by
    rw [map_mul]
    calc w (k : F) * w a ≤ 1 * B := mul_le_mul (hint k) ha (w.nonneg _) zero_le_one
      _ = B := one_mul B
  exact h

lemma mulLeB_4 (w : AbsoluteValue F ℝ) (hint : ∀ k : ℕ, w (k : F) ≤ 1) (k : ℕ) {a : F} {B : ℝ}
    (ha : w a ≤ B) : w ((k : F) * a) ≤ B := by
  rw [map_mul]
  calc w (k : F) * w a ≤ 1 * B := mul_le_mul (hint k) ha (w.nonneg _) zero_le_one
    _ = B := one_mul B

end Sums

def SubmoduleCharZeroCondition_27 : Prop :=
  ∀ (submoduleInProof : Type) [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof] (Γ₀ : Type)
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation submoduleInProof Γ₀) (l : submoduleInProof), l ≠ 0 → l ≠ 1 →
    ∀ (T : (weierstrassCurveSubmodule l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      v (pointSubmodule T) * v (n : submoduleInProof) ^ 2 ≤ max 1 (v l)

def ToAffinePointCondition_4 : Prop :=
  ∀ l : ℂ, l ≠ 0 → l ≠ 1 →
    ∀ (T : (weierstrassCurveSubmodule l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      ‖pointSubmodule T‖ ≤ 15 * (n : ℝ) ^ 2 * max 1 ‖l‖

section primeAlgebraicNumbers

variable {F : Type} [Field F] [NumberField F] [DecidableEq F]

def valuationNNReal (w : FinitePlace F) : Valuation F NNReal where
  toFun x := ⟨w x, w.val.nonneg x⟩
  map_zero' := NNReal.eq (map_zero w)
  map_one' := NNReal.eq (map_one w)
  map_mul' x y := NNReal.eq (map_mul w x y)
  map_add_le_max' x y := by
    have h : w (x + y) ≤ max (w x) (w y) := w.add_le x y
    rcases le_total (w x) (w y) with hxy | hxy
    · have h2 : w (x + y) ≤ w y := h.trans (max_eq_right hxy).le
      exact le_max_of_le_right (NNReal.coe_le_coe.mp h2)
    · have h2 : w (x + y) ≤ w x := h.trans (max_eq_left hxy).le
      exact le_max_of_le_left (NNReal.coe_le_coe.mp h2)

lemma valuationNNRealIdentity (w : FinitePlace F) (x : F) : ((valuationNNReal w x : NNReal) : ℝ) = w x := rfl

lemma pointSubmoduleLeMax_2 (hC : SubmoduleCharZeroCondition_27) (w : FinitePlace F) {l : F} (hAlgebraMapNeZero : l ≠ 0) (hl1Impl : l ≠ 1)
    {T : (weierstrassCurveSubmodule l).toAffine.Point} {n : ℕ} (hn : 0 < n) (hLogBound_39 : n • T = 0) (hT : T ≠ 0) :
    w (pointSubmodule T) * w (n : F) ^ 2 ≤ max 1 (w l) := by
  have h := NNReal.coe_le_coe.mpr (hC F NNReal (valuationNNReal w) l hAlgebraMapNeZero hl1Impl T n hn hLogBound_39 hT)
  simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_max, NNReal.coe_one, valuationNNRealIdentity] at h
  exact h

lemma injectiveIdentity_2 {K : Type} [Field K] [DecidableEq K] {W₁ W₂ : WeierstrassCurve K} (h : W₁ = W₂)
    (T : W₁.toAffine.Point) (n : ℕ) :
    ∃ T' : W₂.toAffine.Point, pointSubmodule T' = pointSubmodule T ∧ (n • T = 0 → n • T' = 0) ∧ (T ≠ 0 → T' ≠ 0) := by
  subst h
  exact ⟨T, rfl, id, id⟩

lemma pointSubmoduleEqAlgebraMap (l : F) (L : Type) [Field L] [Algebra F L] [DecidableEq L]
    (T : (weierstrassCurveSubmodule l).toAffine.Point) : pointSubmodule (toAffinePoint l L T) = algebraMap F L (pointSubmodule T) := by
  cases T with
  | zero => simp [pointSubmodule, toAffinePoint]; rfl
  | some x y h => rfl

lemma valueNeZero_604 (l : F) (L : Type) [Field L] [Algebra F L] [DecidableEq L]
    {T : (weierstrassCurveSubmodule l).toAffine.Point} (hT : T ≠ 0) : toAffinePoint l L T ≠ 0 := by
  cases T with
  | zero => exact absurd rfl hT
  | some x y h => exact Point.some_ne_zero _

lemma pointSubmoduleLeMax (hC : ToAffinePointCondition_4) (w : InfinitePlace F) {l : F} (hAlgebraMapNeZero : l ≠ 0) (hl1Impl : l ≠ 1)
    {T : (weierstrassCurveSubmodule l).toAffine.Point} {n : ℕ} (hn : 0 < n) (hLogBound_39 : n • T = 0) (hT : T ≠ 0) :
    w (pointSubmodule T) ≤ 15 * (n : ℝ) ^ 2 * max 1 (w l) := by
  let _ : Algebra F ℂ := w.embedding.toAlgebra
  have hE : (weierstrassCurveSubmodule l).baseChange ℂ = weierstrassCurveSubmodule (w.embedding l) := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, weierstrassCurveSubmodule, arrIdentity,
      RingHom.algebraMap_toAlgebra, map_zero, map_neg, map_add, map_one]
  obtain ⟨T', hx', hn', hT'⟩ := injectiveIdentity_2 hE (toAffinePoint l ℂ T) n
  have h0 : w.embedding l ≠ 0 := (_root_.map_ne_zero _).mpr hAlgebraMapNeZero
  have h1 : w.embedding l ≠ 1 := by
    intro h
    apply hl1Impl
    apply w.embedding.injective
    rw [h, map_one]
  have hnb : n • toAffinePoint l ℂ T = 0 := by rw [← map_nsmul, hLogBound_39, map_zero]
  have hc := hC (w.embedding l) h0 h1 T' n hn (hn' hnb) (hT' (valueNeZero_604 l ℂ hT))
  rw [hx', pointSubmoduleEqAlgebraMap, RingHom.algebraMap_toAlgebra, w.norm_embedding_eq, w.norm_embedding_eq] at hc
  exact hc

end primeAlgebraicNumbers

section ArithmeticRelativeFormCarrier

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]
  (l : F) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point)

lemma intermediateFieldIdentity_5 (hn : (valuationIdentity l C : F) ≠ 0) :
    P l C = (arrIdentity l - 3 * mvPolynomialBound_2 l C) * (3 * (valuationIdentity l C : F))⁻¹ + l := by
  unfold P p
  field_simp

lemma arrIdentityIdentity_3 (hn : (valuationIdentity l C : F) ≠ 0) :
    Q l C = (arrIdentity l ^ 2 - 3 * (l - 5 * linearIndependentIff l C)) * ((3 * (valuationIdentity l C : F))⁻¹) ^ 2 := by
  unfold Q
  field_simp
  ring

lemma arrIdentityIdentity (hn : (valuationIdentity l C : F) ≠ 0) :
    R l C = (2 * arrIdentity l ^ 3 - 9 * (arrIdentity l * (l - 5 * linearIndependentIff l C)) -
        27 * (4 * (arrIdentity l * linearIndependentIff l C) + 7 * spanIff l C)) * (6 * (valuationIdentity l C : F))⁻¹ *
        ((3 * (valuationIdentity l C : F))⁻¹) ^ 2 := by
  unfold R
  field_simp
  ring

end ArithmeticRelativeFormCarrier

section toAffineInProof_14

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

lemma powBoundInProof_1038 (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y))
    (hint : ∀ k : ℕ, w (k : F) ≤ 1) (l : F) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C]
    (X ι : ℝ) (hX : 1 ≤ X) (hι : 1 ≤ ι) (hl : w l ≤ X) (hx : ∀ T ∈ toAffinePoint_12 l C, w (pointSubmodule T) ≤ X)
    (valuationIdentity_252 : w ((3 * (valuationIdentity l C : F))⁻¹) ≤ ι) (valuationIdentity_253 : w ((6 * (valuationIdentity l C : F))⁻¹) ≤ ι)
    (hn0Impl : (valuationIdentity l C : F) ≠ 0) :
    w (P l C) ≤ X * ι ∧ w (Q l C) ≤ X ^ 2 * ι ^ 2 ∧ w (R l C) ≤ X ^ 3 * ι ^ 3 := by
  have hClosedBallMembership : 0 ≤ X := by linarith
  have w1Impl : w (1 : F) ≤ X := by rw [map_one]; exact hX
  have ha2Impl : w (arrIdentity l) ≤ X := by
    unfold arrIdentity
    rw [AbsoluteValue.map_neg]
    exact addLeB w hna w1Impl hl
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hf' : ∀ T ∈ toAffinePoint_12 l C, w ((derivative (f l)).eval (pointSubmodule T)) ≤ X ^ 2 := by
    intro T hT
    have hxTImpl := hx T hT
    rw [derivativeEqArrIdentity]
    refine addLeB w hna (addLeB w hna ?_ ?_) (hl.trans hX2)
    · exact ofNatLeB w hint 3 (powLeMax_6 w hxTImpl 2)
    · exact (mulBoundInProof_220 w (ofNatLeB w hint 2 ha2Impl) hxTImpl hClosedBallMembership).trans_eq (by ring)
  have hf : ∀ T ∈ toAffinePoint_12 l C, w ((f l).eval (pointSubmodule T)) ≤ X ^ 3 := by
    intro T hT
    have hxTImpl := hx T hT
    rw [evalEqArrIdentity]
    exact (mulBoundInProof_220 w (mulBoundInProof_220 w hxTImpl (subLeB w hna hxTImpl w1Impl) hClosedBallMembership) (subLeB w hna hxTImpl hl)
      (by positivity)).trans_eq (by ring)
  have ht : ∀ T ∈ toAffinePoint_12 l C,
      w (2 * (f l).eval (pointSubmodule T) + pointSubmodule T * (derivative (f l)).eval (pointSubmodule T)) ≤ X ^ 3 := by
    intro T hT
    refine addLeB w hna (ofNatLeB w hint 2 (hf T hT)) ?_
    exact (mulBoundInProof_220 w (hx T hT) (hf' T hT) hClosedBallMembership).trans_eq (by ring)
  have hsx : w (mvPolynomialBound_2 l C) ≤ X := sumLeB_6 w hna (subsetToFinite l C) _ X hClosedBallMembership hx
  have ht1Impl : w (linearIndependentIff l C) ≤ X ^ 2 :=
    sumLeB_6 w hna (subsetToFinite l C) _ _ (by positivity) hf'
  have ht2Impl : w (spanIff l C) ≤ X ^ 3 :=
    sumLeB_6 w hna (subsetToFinite l C) _ _ (by positivity) ht
  have hLBound : w (l - 5 * linearIndependentIff l C) ≤ X ^ 2 := subLeB w hna (hl.trans hX2) (ofNatLeB w hint 5 ht1Impl)
  refine ⟨?_, ?_, ?_⟩
  · rw [intermediateFieldIdentity_5 l C hn0Impl]
    refine addLeB w hna (mulBoundInProof_220 w (subLeB w hna ha2Impl (ofNatLeB w hint 3 hsx)) valuationIdentity_252 hClosedBallMembership) ?_
    exact hl.trans (le_mul_of_one_le_right hClosedBallMembership hι)
  · rw [arrIdentityIdentity_3 l C hn0Impl]
    exact mulBoundInProof_220 w (subLeB w hna (powLeMax_6 w ha2Impl 2) (ofNatLeB w hint 3 hLBound))
      (powLeMax_6 w valuationIdentity_252 2) (by positivity)
  · rw [arrIdentityIdentity l C hn0Impl]
    have e1 : w (2 * arrIdentity l ^ 3) ≤ X ^ 3 := ofNatLeB w hint 2 (powLeMax_6 w ha2Impl 3)
    have e2 : w (9 * (arrIdentity l * (l - 5 * linearIndependentIff l C))) ≤ X ^ 3 :=
      ofNatLeB w hint 9 ((mulBoundInProof_220 w ha2Impl hLBound hClosedBallMembership).trans_eq (by ring))
    have e3Impl : w (27 * (4 * (arrIdentity l * linearIndependentIff l C) + 7 * spanIff l C)) ≤ X ^ 3 :=
      ofNatLeB w hint 27 (addLeB w hna (ofNatLeB w hint 4
        ((mulBoundInProof_220 w ha2Impl ht1Impl hClosedBallMembership).trans_eq (by ring))) (ofNatLeB w hint 7 ht2Impl))
    have hA := subLeB w hna (subLeB w hna e1 e2) e3Impl
    exact (mulBoundInProof_220 w (mulBoundInProof_220 w hA valuationIdentity_253 (by positivity)) (powLeMax_6 w valuationIdentity_252 2)
      (by positivity)).trans_eq (by ring)

end toAffineInProof_14

section toAffineInProof_12

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

lemma ofNatIdentity (w : AbsoluteValue F ℝ) (hnatImpl : ∀ k : ℕ, w (k : F) = k) (k : ℕ) [k.AtLeastTwo]
    (a : F) : w ((OfNat.ofNat k : F) * a) = (OfNat.ofNat k : ℝ) * w a := by
  show w ((k : F) * a) = (k : ℝ) * w a
  rw [map_mul, hnatImpl]

lemma subLeAdd_13 (w : AbsoluteValue F ℝ) (a b : F) : w (a - b) ≤ w a + w b := by
  rw [sub_eq_add_neg]
  exact (w.add_le _ _).trans_eq (by rw [AbsoluteValue.map_neg])

lemma powBoundInProof_1010 (w : AbsoluteValue F ℝ) (hnatImpl : ∀ k : ℕ, w (k : F) = k) (l : F)
    (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] (X : ℝ) (hX : 1 ≤ X) (hl : w l ≤ X)
    (hx : ∀ T ∈ toAffinePoint_12 l C, w (pointSubmodule T) ≤ X) (hn0Impl : (valuationIdentity l C : F) ≠ 0) :
    w (P l C) ≤ 3 * X ∧ w (Q l C) ≤ 15 * X ^ 2 ∧ w (R l C) ≤ 110 * X ^ 3 := by
  set N : ℝ := (valuationIdentity l C : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact Nat.one_le_cast.mpr (valuationIdentityPos l C)
  have hClosedBallMembership : 0 ≤ X := by linarith
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have varsX : X ^ 2 ≤ X ^ 3 := by nlinarith
  have hPowEqLeMulOfOneLeLeft_12 : X ^ 2 ≤ N * X ^ 2 := le_mul_of_one_le_left (by positivity) hN1
  have hPowEqLeMulOfOneLeLeft_10 : X ^ 3 ≤ N * X ^ 3 := le_mul_of_one_le_left (by positivity) hN1
  have hNBound_6 : w (valuationIdentity l C : F) = N := hnatImpl _
  have hcard : ((toAffinePoint_12 l C).ncard : ℝ) ≤ N := by rw [hN]; exact_mod_cast ncardLeValuationIdentity l C
  have hsum : ∀ (g : (weierstrassCurveSubmodule l).toAffine.Point → F) (B : ℝ), 0 ≤ B → (∀ T ∈ toAffinePoint_12 l C, w (g T) ≤ B) →
      w (∑ᶠ T ∈ toAffinePoint_12 l C, g T) ≤ N * B := fun g B hB h =>
    (sumLeNcard w (subsetToFinite l C) g B h).trans (mul_le_mul_of_nonneg_right hcard hB)
  have ha2Impl : w (arrIdentity l) ≤ 2 * X := by
    unfold arrIdentity
    rw [AbsoluteValue.map_neg]
    have := w.add_le 1 l
    rw [map_one] at this
    linarith
  have hf' : ∀ T ∈ toAffinePoint_12 l C, w ((derivative (f l)).eval (pointSubmodule T)) ≤ 8 * X ^ 2 := by
    intro T hT
    have hxTImpl := hx T hT
    rw [derivativeEqArrIdentity]
    have e1 := w.add_le (3 * pointSubmodule T ^ 2 + 2 * arrIdentity l * pointSubmodule T) l
    have e2 := w.add_le (3 * pointSubmodule T ^ 2) (2 * arrIdentity l * pointSubmodule T)
    rw [ofNatIdentity w hnatImpl 3, map_mul, ofNatIdentity w hnatImpl 2, map_pow] at e2
    have p1 : w (pointSubmodule T) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (w.nonneg _) hxTImpl 2
    have p2 : w (arrIdentity l) * w (pointSubmodule T) ≤ (2 * X) * X := mul_le_mul ha2Impl hxTImpl (w.nonneg _) (by linarith)
    nlinarith
  have hf : ∀ T ∈ toAffinePoint_12 l C, w ((f l).eval (pointSubmodule T)) ≤ 4 * X ^ 3 := by
    intro T hT
    have hxTImpl := hx T hT
    rw [evalEqArrIdentity]
    have q1Impl : w (pointSubmodule T - 1) ≤ 2 * X := by
      have := subLeAdd_13 w (pointSubmodule T) 1
      rw [map_one] at this
      linarith
    have q2Impl : w (pointSubmodule T - l) ≤ 2 * X := by
      have := subLeAdd_13 w (pointSubmodule T) l
      linarith
    exact (mulBoundInProof_220 w (mulBoundInProof_220 w hxTImpl q1Impl hClosedBallMembership) q2Impl (by positivity)).trans_eq (by ring)
  have ht : ∀ T ∈ toAffinePoint_12 l C,
      w (2 * (f l).eval (pointSubmodule T) + pointSubmodule T * (derivative (f l)).eval (pointSubmodule T)) ≤ 16 * X ^ 3 := by
    intro T hT
    have e := w.add_le (2 * (f l).eval (pointSubmodule T)) (pointSubmodule T * (derivative (f l)).eval (pointSubmodule T))
    rw [ofNatIdentity w hnatImpl 2, map_mul] at e
    have p := mul_le_mul (hx T hT) (hf' T hT) (w.nonneg _) hClosedBallMembership
    have := hf T hT
    nlinarith
  have hsx : w (mvPolynomialBound_2 l C) ≤ N * X := hsum _ X hClosedBallMembership hx
  have ht1Impl : w (linearIndependentIff l C) ≤ N * (8 * X ^ 2) := hsum _ _ (by positivity) hf'
  have ht2Impl : w (spanIff l C) ≤ N * (16 * X ^ 3) := hsum _ _ (by positivity) ht
  have h3 : w ((3 * (valuationIdentity l C : F))⁻¹) = (3 * N)⁻¹ := by
    rw [map_inv₀, ofNatIdentity w hnatImpl 3, hNBound_6]
  have h6Impl : w ((6 * (valuationIdentity l C : F))⁻¹) = (6 * N)⁻¹ := by
    rw [map_inv₀, ofNatIdentity w hnatImpl 6, hNBound_6]
  have hLBound : w (l - 5 * linearIndependentIff l C) ≤ X + 40 * N * X ^ 2 := by
    have := subLeAdd_13 w l (5 * linearIndependentIff l C)
    rw [ofNatIdentity w hnatImpl 5] at this
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [intermediateFieldIdentity_5 l C hn0Impl]
    have e1 := w.add_le ((arrIdentity l - 3 * mvPolynomialBound_2 l C) * (3 * (valuationIdentity l C : F))⁻¹) l
    rw [map_mul, h3] at e1
    have e2 := subLeAdd_13 w (arrIdentity l) (3 * mvPolynomialBound_2 l C)
    rw [ofNatIdentity w hnatImpl 3] at e2
    have e3Impl : w (arrIdentity l - 3 * mvPolynomialBound_2 l C) * (3 * N)⁻¹ ≤ 2 * X := by
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · rw [arrIdentityIdentity_3 l C hn0Impl, map_mul, map_pow, h3]
    have e1 := subLeAdd_13 w (arrIdentity l ^ 2) (3 * (l - 5 * linearIndependentIff l C))
    rw [ofNatIdentity w hnatImpl 3, map_pow] at e1
    have p1 : w (arrIdentity l) ^ 2 ≤ (2 * X) ^ 2 := pow_le_pow_left₀ (w.nonneg _) ha2Impl 2
    have e2 : w (arrIdentity l ^ 2 - 3 * (l - 5 * linearIndependentIff l C)) ≤ 127 * N * X ^ 2 := by nlinarith
    have e3Impl : 127 * N * X ^ 2 * ((3 * N)⁻¹) ^ 2 ≤ 15 * X ^ 2 := by
      rw [show 127 * N * X ^ 2 * ((3 * N)⁻¹) ^ 2 = 127 / 9 * X ^ 2 * N⁻¹ by field_simp; norm_num]
      have : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
      have : 0 ≤ N⁻¹ := by positivity
      nlinarith
    calc _ ≤ 127 * N * X ^ 2 * ((3 * N)⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_right e2 (by positivity)
      _ ≤ _ := e3Impl
  · rw [arrIdentityIdentity l C hn0Impl, map_mul, map_mul, map_pow, h3, h6Impl]
    have e1 := subLeAdd_13 w (2 * arrIdentity l ^ 3 - 9 * (arrIdentity l * (l - 5 * linearIndependentIff l C)))
      (27 * (4 * (arrIdentity l * linearIndependentIff l C) + 7 * spanIff l C))
    have e2 := subLeAdd_13 w (2 * arrIdentity l ^ 3) (9 * (arrIdentity l * (l - 5 * linearIndependentIff l C)))
    have e3Impl := w.add_le (4 * (arrIdentity l * linearIndependentIff l C)) (7 * spanIff l C)
    rw [ofNatIdentity w hnatImpl 27] at e1
    rw [ofNatIdentity w hnatImpl 2, ofNatIdentity w hnatImpl 9, map_pow, map_mul] at e2
    rw [ofNatIdentity w hnatImpl 4, ofNatIdentity w hnatImpl 7, map_mul] at e3Impl
    have p1 : w (arrIdentity l) ^ 3 ≤ (2 * X) ^ 3 := pow_le_pow_left₀ (w.nonneg _) ha2Impl 3
    have p2 : w (arrIdentity l) * w (l - 5 * linearIndependentIff l C) ≤ (2 * X) * (X + 40 * N * X ^ 2) :=
      mul_le_mul ha2Impl hLBound (w.nonneg _) (by positivity)
    have p3Impl : w (arrIdentity l) * w (linearIndependentIff l C) ≤ (2 * X) * (N * (8 * X ^ 2)) :=
      mul_le_mul ha2Impl ht1Impl (w.nonneg _) (by positivity)
    have e4 : w (2 * arrIdentity l ^ 3 - 9 * (arrIdentity l * (l - 5 * linearIndependentIff l C)) -
        27 * (4 * (arrIdentity l * linearIndependentIff l C) + 7 * spanIff l C)) ≤ 5506 * N * X ^ 3 := by nlinarith
    have e5 : 5506 * N * X ^ 3 * (6 * N)⁻¹ * ((3 * N)⁻¹) ^ 2 ≤ 110 * X ^ 3 := by
      rw [show 5506 * N * X ^ 3 * (6 * N)⁻¹ * ((3 * N)⁻¹) ^ 2 = 5506 / 54 * X ^ 3 * (N ^ 2)⁻¹ by
        field_simp; norm_num]
      have : (N ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hN1)
      have : 0 ≤ (N ^ 2)⁻¹ := by positivity
      have : 0 ≤ X ^ 3 := by positivity
      nlinarith
    calc _ ≤ 5506 * N * X ^ 3 * (6 * N)⁻¹ * ((3 * N)⁻¹) ^ 2 := by
          gcongr
      _ ≤ _ := e5

end toAffineInProof_12

section toAffineInProof_9

lemma logIdentity_6 (n : ℕ) (hn : 0 < n) (K : ℝ) (hK : 0 < K) (aevalPderiv_5 : K ≤ 6 ^ 16) (e : ℕ) (he : e ≤ 16) :
    Real.log (K * (n : ℝ) ^ e) ≤ 16 * Real.log (6 * (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have expInProof_148 : (16 : ℝ) * Real.log (6 * (n : ℝ)) = Real.log ((6 * (n : ℝ)) ^ 16) := by
    rw [Real.log_pow]; norm_num
  rw [expInProof_148]
  apply Real.log_le_log (by positivity)
  rw [mul_pow]
  exact mul_le_mul aevalPderiv_5 (pow_le_pow_right₀ hn1 he) (by positivity) (by positivity)

lemma logBound_606 (n : ℕ) (hn : 0 < n) (K : ℝ) (hK : 0 < K) (aevalPderiv_5 : K ≤ 2 ^ 16) (e : ℕ) (he : e ≤ 16) :
    Real.log (K * (n : ℝ) ^ e) ≤ 16 * Real.log (2 * (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have expInProof_148 : (16 : ℝ) * Real.log (2 * (n : ℝ)) = Real.log ((2 * (n : ℝ)) ^ 16) := by
    rw [Real.log_pow]; norm_num
  rw [expInProof_148]
  apply Real.log_le_log (by positivity)
  rw [mul_pow]
  exact mul_le_mul aevalPderiv_5 (pow_le_pow_right₀ hn1 he) (by positivity) (by positivity)

variable {F : Type} [Field F] [NumberField F] [DecidableEq F]

lemma oneBound_203 (v : FinitePlace F) (k : ℕ) : v (k : F) ≤ 1 := by
  simpa using IsogenyEstimates.G.FinprodInvDistribCiSupMonoTheory.oneBound_95 v (k : ℤ)

lemma logHeightBound_77 (l : F) :
    logHeight₁ (a l) ≤ 2 * logHeight₁ l + (Module.finrank ℚ F : ℝ) * Real.log 4 := by
  have e0 : a l = (2 * l * (l - 1))⁻¹ := by unfold a; rw [one_div]
  rw [e0, logHeight₁_inv]
  have h1 := logHeight₁_mul_le (2 * l) (l - 1)
  have h2 := logHeight₁_mul_le (2 : F) l
  have h3 := logHeight₁_sub_le l (1 : F)
  have h4 := logHeight₁_add_le (1 : F) 1
  rw [logHeight₁_one] at h3 h4
  rw [one_add_one_eq_two] at h4
  rw [totalWeight_eq_finrank] at h3 h4
  have hLogIdentity_13 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [hLogIdentity_13]
  linarith

theorem valuationIdentityCastNeZero (hcoverAdm : SubmoduleCharZeroCondition_27) (hCc : ToAffinePointCondition_4) : NumberFieldAddSubgroupCondition_3 := by
  intro F _ _ _ l hAlgebraMapNeZero hl1Impl C _
  have hn : 0 < valuationIdentity l C := valuationIdentityPos l C
  have hn0Impl : (valuationIdentity l C : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hN1 : (1 : ℝ) ≤ (valuationIdentity l C : ℝ) := Nat.one_le_cast.mpr hn
  set y : Fin 5 → F := ![l, 1, P l C, Q l C, R l C] with hy
  set c : ℝ := 400000 * (valuationIdentity l C : ℝ) ^ 6 with hc
  have hc1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ (valuationIdentity l C : ℝ) ^ 6 := one_le_pow₀ hN1
    rw [hc]; nlinarith
  have hfin : ∀ (v : FinitePlace F) (i : Fin 5),
      v (y i) ≤ max 1 (v l) ^ 3 * ((v ((6 * valuationIdentity l C : ℕ) : F))⁻¹) ^ 9 := by
    intro v i
    set m := max 1 (v l) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v l ≤ m := le_max_right _ _
    have hcast : ((6 * valuationIdentity l C : ℕ) : F) = 6 * (valuationIdentity l C : F) := by push_cast; ring
    rw [hcast]
    set ι := (v (6 * (valuationIdentity l C : F)))⁻¹ with hι
    have hpos : 0 < v (6 * (valuationIdentity l C : F)) :=
      FinitePlace.pos_iff.mpr (mul_ne_zero (by norm_num) hn0Impl)
    have hnpos : 0 < v (valuationIdentity l C : F) := FinitePlace.pos_iff.mpr hn0Impl
    have hZeroLtIffIdentity_3 : 0 < v (3 * (valuationIdentity l C : F)) :=
      FinitePlace.pos_iff.mpr (mul_ne_zero (by norm_num) hn0Impl)
    have hOneLeInvIdentity : 1 ≤ ι := by
      rw [hι, one_le_inv₀ hpos]
      have := oneBound_203 v (6 * valuationIdentity l C)
      push_cast at this
      exact this
    have hValuationIdentityEqBy_4 : v (6 * (valuationIdentity l C : F)) ≤ v (3 * (valuationIdentity l C : F)) := by
      rw [show (6 : F) * (valuationIdentity l C : F) = 2 * (3 * (valuationIdentity l C : F)) by ring, map_mul]
      have := oneBound_203 v 2
      push_cast at this
      nlinarith [v.val.nonneg (3 * (valuationIdentity l C : F))]
    have hValuationIdentityEqBy_2 : v (6 * (valuationIdentity l C : F)) ≤ v (valuationIdentity l C : F) := by
      rw [map_mul]
      have := oneBound_203 v 6
      push_cast at this
      nlinarith [v.val.nonneg (valuationIdentity l C : F)]
    have valuationIdentity_252 : v ((3 * (valuationIdentity l C : F))⁻¹) ≤ ι := by
      rw [map_inv₀, hι]; exact inv_anti₀ hpos hValuationIdentityEqBy_4
    have valuationIdentity_253 : v ((6 * (valuationIdentity l C : F))⁻¹) ≤ ι := by rw [map_inv₀]
    have hValuationIdentityEqInvAnti : (v (valuationIdentity l C : F))⁻¹ ≤ ι := by rw [hι]; exact inv_anti₀ hpos hValuationIdentityEqBy_2
    have hx : ∀ T ∈ toAffinePoint_12 l C, v (pointSubmodule T) ≤ m * ι ^ 2 := by
      intro T hT
      have h := pointSubmoduleLeMax_2 hcoverAdm v hAlgebraMapNeZero hl1Impl hn (valuationIdentityEqZero_16 l C hT.1) hT.2
      have h2 : v (pointSubmodule T) ≤ m * ((v (valuationIdentity l C : F))⁻¹) ^ 2 := by
        rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        exact h
      exact h2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hValuationIdentityEqInvAnti 2) (by positivity))
    have hX : 1 ≤ m * ι ^ 2 := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ hOneLeInvIdentity)
    obtain ⟨hP, hQ, hR⟩ := powBoundInProof_1038 v.val (fun x y => v.add_le x y) (oneBound_203 v) l C (m * ι ^ 2) ι
      hX hOneLeInvIdentity (hlm.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hOneLeInvIdentity))) hx valuationIdentity_252 valuationIdentity_253 hn0Impl
    have mon : ∀ a b : ℕ, a ≤ 3 → b ≤ 9 → m ^ a * ι ^ b ≤ m ^ 3 * ι ^ 9 := fun a b ha hb =>
      mul_le_mul (pow_le_pow_right₀ hm1 ha) (pow_le_pow_right₀ hOneLeInvIdentity hb) (by positivity)
        (by positivity)
    fin_cases i
    · show v l ≤ _
      exact (show v l ≤ m ^ 1 * ι ^ 0 by simpa using hlm).trans (mon 1 0 (by norm_num) (by norm_num))
    · show v (1 : F) ≤ _
      simpa using mon 0 0 (by norm_num) (by norm_num)
    · show v (P l C) ≤ _
      exact (show v (P l C) ≤ m ^ 1 * ι ^ 3 by
        refine hP.trans_eq ?_; ring).trans (mon 1 3 (by norm_num) (by norm_num))
    · show v (Q l C) ≤ _
      exact (show v (Q l C) ≤ m ^ 2 * ι ^ 6 by
        refine hQ.trans_eq ?_; ring).trans (mon 2 6 (by norm_num) (by norm_num))
    · show v (R l C) ≤ _
      exact (show v (R l C) ≤ m ^ 3 * ι ^ 9 by
        refine hR.trans_eq ?_; ring)
  have hinf : ∀ (v : InfinitePlace F) (i : Fin 5), v (y i) ≤ c * max 1 (v l) ^ 3 := by
    intro v i
    set m := max 1 (v l) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v l ≤ m := le_max_right _ _
    set N : ℝ := (valuationIdentity l C : ℝ) with hN
    set X : ℝ := 15 * N ^ 2 * m with hDerivativeIdentity_3
    have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN1
    have hX : 1 ≤ X := by rw [hDerivativeIdentity_3]; nlinarith
    have hx : ∀ T ∈ toAffinePoint_12 l C, v (pointSubmodule T) ≤ X := fun T hT =>
      pointSubmoduleLeMax hCc v hAlgebraMapNeZero hl1Impl hn (valuationIdentityEqZero_16 l C hT.1) hT.2
    obtain ⟨hP, hQ, hR⟩ := powBoundInProof_1010 v.val (fun k => InfinitePlace.map_natCast v k) l C X hX
      (hlm.trans (by rw [hDerivativeIdentity_3]; nlinarith)) hx hn0Impl
    have hPowEqLeTrans_9 : ∀ e : ℕ, e ≤ 6 → N ^ e ≤ N ^ 6 := fun e he => pow_le_pow_right₀ hN1 he
    have hMBound : ∀ e : ℕ, e ≤ 3 → m ^ e ≤ m ^ 3 := fun e he => pow_le_pow_right₀ hm1 he
    have hcmImpl : ∀ (K : ℝ) (a b : ℕ), 0 ≤ K → K ≤ 400000 → a ≤ 6 → b ≤ 3 →
        K * N ^ a * m ^ b ≤ c * m ^ 3 := by
      intro K a b hK0 hK hab hbbImpl
      rw [hc]
      have h1 := hPowEqLeTrans_9 a hab
      have h2 := hMBound b hbbImpl
      have : 0 ≤ N ^ a := by positivity
      have : 0 ≤ m ^ b := by positivity
      calc K * N ^ a * m ^ b ≤ 400000 * N ^ 6 * m ^ 3 := by gcongr
        _ = _ := rfl
    fin_cases i
    · show v l ≤ _
      exact (show v l ≤ 1 * N ^ 0 * m ^ 1 by simpa using hlm).trans
        (hcmImpl 1 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · show v (1 : F) ≤ _
      exact (show v (1 : F) ≤ 1 * N ^ 0 * m ^ 0 by simp).trans
        (hcmImpl 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · show v (P l C) ≤ _
      exact (show v (P l C) ≤ 45 * N ^ 2 * m ^ 1 by
        refine hP.trans_eq ?_; rw [hDerivativeIdentity_3]; ring).trans
        (hcmImpl 45 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · show v (Q l C) ≤ _
      exact (show v (Q l C) ≤ 3375 * N ^ 4 * m ^ 2 by
        refine hQ.trans_eq ?_; rw [hDerivativeIdentity_3]; ring).trans
        (hcmImpl 3375 4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · show v (R l C) ≤ _
      exact (show v (R l C) ≤ 371250 * N ^ 6 * m ^ 3 by
        refine hR.trans_eq ?_; rw [hDerivativeIdentity_3]; ring).trans
        (hcmImpl 371250 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hG := IsogenyEstimates.G.mulHeightPos F (Fin 5) y l 3 9 (6 * valuationIdentity l C) c (by omega) hc1 hfin hinf
  set u : Fin 6 → F := ![1, 1, a l, 1, 1, 1] with hu
  set mvPolynomialEval : Fin 6 → F := ![1, l, 1, P l C, Q l C, R l C] with vAdd_7
  have e1 : submoduleInProof_283 l C = u * mvPolynomialEval := by
    funext i; fin_cases i <;> simp [submoduleInProof_283, hu, vAdd_7]
  have e2 : mvPolynomialEval = IsogenyEstimates.G.elimInProof_31 y ∘ finSuccEquiv 5 := by
    funext i; fin_cases i <;> simp [vAdd_7, hy, IsogenyEstimates.G.elimInProof_31, finSuccEquiv] <;> rfl
  have e3Impl : u = ![a l, 1] ∘ (![1, 1, 0, 1, 1, 1] : Fin 6 → Fin 2) := by
    funext i; fin_cases i <;> rfl
  have hsplit : logHeight (submoduleInProof_283 l C) ≤ logHeight₁ (a l) + logHeight (IsogenyEstimates.G.elimInProof_31 y) := by
    rw [e1]
    refine (logHeight_mul_le u mvPolynomialEval).trans (add_le_add ?_ (le_of_eq ?_))
    · rw [e3Impl, logHeight₁_eq_logHeight]
      exact logHeight_comp_le _ _
    · rw [e2, logHeight_comp_equiv]
  have hA := logHeightBound_77 l
  have hb1 := IsogenyEstimates.G.heightEqFinrank_2 F l
  set d : ℝ := (Module.finrank ℚ F : ℝ) with hd
  have hd0Impl : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
  have hL : Real.log 4 + Real.log c ≤ 16 * Real.log (6 * (valuationIdentity l C : ℝ)) := by
    rw [← Real.log_mul (by norm_num) (by positivity), hc, ← mul_assoc]
    exact logIdentity_6 (valuationIdentity l C) hn _ (by norm_num) (by norm_num) 6 (by norm_num)
  have hcast : (((6 * valuationIdentity l C : ℕ) : ℝ)) = 6 * (valuationIdentity l C : ℝ) := by push_cast; ring
  rw [hcast] at hG
  rw [div_le_iff₀ hd0Impl]
  have hm := mul_le_mul_of_nonneg_left hL hd0Impl.le
  rw [hb1] at hA hG
  push_cast at hG
  nlinarith [hsplit, hA, hG, hm]

end toAffineInProof_9

def SubmoduleCharZeroCondition_28 : Prop :=
  ∀ (submoduleInProof : Type) [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof] (l : submoduleInProof) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C], toAffinePoint_6 l hl ∉ C →
      gam l C = (valuationIdentity l C : submoduleInProof) * l +
        ∑ᶠ T ∈ toAffinePoint_12 l C, (2 * arrIdentity l * pointSubmodule (T + toAffinePoint_6 l hl) + 3 * pointSubmodule (T + toAffinePoint_6 l hl) ^ 2)

section toAffineInProof_13

variable {F : Type} [Field F] [NumberField F] [DecidableEq F]

lemma addEqZero_27 (l : F) (hl : l ≠ 0) : toAffinePoint_6 l hl + toAffinePoint_6 l hl = 0 := by
  unfold toAffinePoint_6
  exact Point.add_of_Y_eq rfl (by simp [WeierstrassCurve.Affine.negY, weierstrassCurveSubmodule])

theorem valuationIdentityCastNeZero_2 (hcoverAdm : SubmoduleCharZeroCondition_27) (hCc : ToAffinePointCondition_4) (toAffineInProof_5 : SubmoduleCharZeroCondition_28) : NumberFieldAddSubgroupCondition_2 := by
  intro F _ _ _ l hl hl1Impl C _ he0
  have hn : 0 < valuationIdentity l C := valuationIdentityPos l C
  have hn0Impl : (valuationIdentity l C : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hN1 : (1 : ℝ) ≤ (valuationIdentity l C : ℝ) := Nat.one_le_cast.mpr hn
  have hEE := addEqZero_27 l hl
  have hNegEqOfAddEqZeroRightIdentity : -toAffinePoint_6 l hl = toAffinePoint_6 l hl := neg_eq_of_add_eq_zero_right hEE
  have hS : ∀ T ∈ toAffinePoint_12 l C, (2 * valuationIdentity l C) • (T + toAffinePoint_6 l hl) = 0 ∧ T + toAffinePoint_6 l hl ≠ 0 := by
    intro T hT
    refine ⟨?_, ?_⟩
    · rw [nsmul_add, mul_nsmul' T, valuationIdentityEqZero_16 l C hT.1, nsmul_zero, zero_add, mul_nsmul,
        two_nsmul, hEE, nsmul_zero]
    · intro h
      apply he0
      have h2 := eq_neg_of_add_eq_zero_left h
      rw [hNegEqOfAddEqZeroRightIdentity] at h2
      rw [← h2]
      exact hT.1
  have h2n : 0 < 2 * valuationIdentity l C := by omega
  have hgam := toAffineInProof_5 F l hl hl1Impl C he0
  set y : Fin 1 → F := ![gam l C] with hy
  set c : ℝ := 28800 * (valuationIdentity l C : ℝ) ^ 5 with hc
  have hc1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ (valuationIdentity l C : ℝ) ^ 5 := one_le_pow₀ hN1
    rw [hc]; nlinarith
  have hfin : ∀ (v : FinitePlace F) (i : Fin 1),
      v (y i) ≤ max 1 (v l) ^ 2 * ((v ((2 * valuationIdentity l C : ℕ) : F))⁻¹) ^ 4 := by
    intro v i
    set m := max 1 (v l) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v l ≤ m := le_max_right _ _
    set ι := (v ((2 * valuationIdentity l C : ℕ) : F))⁻¹ with hι
    have hpos : 0 < v ((2 * valuationIdentity l C : ℕ) : F) :=
      FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr h2n.ne')
    have hOneLeInvIdentity : 1 ≤ ι := by
      rw [hι, one_le_inv₀ hpos]
      exact oneBound_203 v _
    have hClosedBallMembership : 0 ≤ m * ι ^ 2 := by positivity
    have hX : 1 ≤ m * ι ^ 2 := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ hOneLeInvIdentity)
    have hX2 : m * ι ^ 2 ≤ (m * ι ^ 2) ^ 2 := by nlinarith
    have hSumNeZero : v l ≤ m * ι ^ 2 := hlm.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hOneLeInvIdentity))
    have hx : ∀ T ∈ toAffinePoint_12 l C, v (pointSubmodule (T + toAffinePoint_6 l hl)) ≤ m * ι ^ 2 := by
      intro T hT
      have h := pointSubmoduleLeMax_2 hcoverAdm v hl hl1Impl h2n (hS T hT).1 (hS T hT).2
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact h
    have hna : ∀ x y : F, v.val (x + y) ≤ max (v.val x) (v.val y) := fun x y => v.add_le x y
    have w1Impl : v.val 1 ≤ m * ι ^ 2 := by rw [map_one]; exact hX
    have ha2Impl : v.val (arrIdentity l) ≤ m * ι ^ 2 := by
      unfold arrIdentity
      rw [AbsoluteValue.map_neg]
      exact addLeB v.val hna w1Impl hSumNeZero
    fin_cases i
    show v (gam l C) ≤ _
    rw [hgam]
    refine (addLeB v.val hna (mulLeB_4 v.val (oneBound_203 v) _ (hSumNeZero.trans hX2))
      (sumLeB_6 v.val hna (subsetToFinite l C) _ _ (by positivity) ?_)).trans_eq (by ring)
    intro T hT
    exact addLeB v.val hna ((mulBoundInProof_220 v.val (ofNatLeB v.val (oneBound_203 v) 2 ha2Impl) (hx T hT)
      hClosedBallMembership).trans_eq (by ring)) (ofNatLeB v.val (oneBound_203 v) 3 (powLeMax_6 v.val (hx T hT) 2))
  have hinf : ∀ (v : InfinitePlace F) (i : Fin 1), v (y i) ≤ c * max 1 (v l) ^ 2 := by
    intro v i
    set m := max 1 (v l) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v l ≤ m := le_max_right _ _
    set N : ℝ := (valuationIdentity l C : ℝ) with hN
    set X : ℝ := 60 * N ^ 2 * m with hDerivativeIdentity_3
    have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN1
    have hX : 1 ≤ X := by rw [hDerivativeIdentity_3]; nlinarith
    have hClosedBallMembership : 0 ≤ X := by linarith
    have hSumNeZero : v l ≤ X := hlm.trans (by rw [hDerivativeIdentity_3]; nlinarith)
    have hx : ∀ T ∈ toAffinePoint_12 l C, v (pointSubmodule (T + toAffinePoint_6 l hl)) ≤ X := by
      intro T hT
      have h := pointSubmoduleLeMax hCc v hl hl1Impl h2n (hS T hT).1 (hS T hT).2
      rw [hDerivativeIdentity_3, hN]
      push_cast at h
      linarith
    have hnatImpl : ∀ k : ℕ, v.val (k : F) = k := fun k => InfinitePlace.map_natCast v k
    have ha2Impl : v.val (arrIdentity l) ≤ 2 * X := by
      unfold arrIdentity
      rw [AbsoluteValue.map_neg]
      have := v.val.add_le 1 l
      rw [map_one] at this
      have : v.val l ≤ X := hSumNeZero
      linarith
    have htermImpl : ∀ T ∈ toAffinePoint_12 l C,
        v.val (2 * arrIdentity l * pointSubmodule (T + toAffinePoint_6 l hl) + 3 * pointSubmodule (T + toAffinePoint_6 l hl) ^ 2) ≤ 7 * X ^ 2 := by
      intro T hT
      have e := v.val.add_le (2 * arrIdentity l * pointSubmodule (T + toAffinePoint_6 l hl)) (3 * pointSubmodule (T + toAffinePoint_6 l hl) ^ 2)
      rw [map_mul, ofNatIdentity v.val hnatImpl 2, ofNatIdentity v.val hnatImpl 3, map_pow] at e
      have hxTImpl : v.val (pointSubmodule (T + toAffinePoint_6 l hl)) ≤ X := hx T hT
      have p1 : v.val (pointSubmodule (T + toAffinePoint_6 l hl)) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (v.val.nonneg _) hxTImpl 2
      have p2 : v.val (arrIdentity l) * v.val (pointSubmodule (T + toAffinePoint_6 l hl)) ≤ 2 * X * X :=
        mul_le_mul ha2Impl hxTImpl (v.val.nonneg _) (by positivity)
      nlinarith
    have hcard : ((toAffinePoint_12 l C).ncard : ℝ) ≤ N := by rw [hN]; exact_mod_cast ncardLeValuationIdentity l C
    have hsum := (sumLeNcard v.val (subsetToFinite l C) _ _ htermImpl).trans
      (mul_le_mul_of_nonneg_right hcard (by positivity))
    fin_cases i
    show v (gam l C) ≤ _
    rw [hgam]
    have e := v.val.add_le ((valuationIdentity l C : F) * l)
      (∑ᶠ T ∈ toAffinePoint_12 l C, (2 * arrIdentity l * pointSubmodule (T + toAffinePoint_6 l hl) + 3 * pointSubmodule (T + toAffinePoint_6 l hl) ^ 2))
    rw [map_mul, hnatImpl] at e
    have p1 : N * v.val l ≤ N * X := mul_le_mul_of_nonneg_left hSumNeZero (by positivity)
    have p2 : N * X ≤ N * X ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have p3Impl : 8 * N * X ^ 2 = c * m ^ 2 := by rw [hDerivativeIdentity_3, hc]; ring
    show v.val _ ≤ _
    nlinarith
  have hG := IsogenyEstimates.G.mulHeightPos F (Fin 1) y l 2 4 (2 * valuationIdentity l C) c (by omega) hc1 hfin hinf
  have h1 : logHeight₁ (gam l C) ≤ logHeight (IsogenyEstimates.G.elimInProof_31 y) := by
    rw [logHeight₁_eq_logHeight]
    have : ![gam l C, 1] = IsogenyEstimates.G.elimInProof_31 y ∘ (![some 0, none] : Fin 2 → Option (Fin 1)) := by
      funext i; fin_cases i <;> rfl
    rw [this]
    exact logHeight_comp_le _ _
  have hbg := IsogenyEstimates.G.heightEqFinrank_2 F (gam l C)
  have hbl := IsogenyEstimates.G.heightEqFinrank_2 F l
  set d : ℝ := (Module.finrank ℚ F : ℝ) with hd
  have hd0Impl : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
  have hL : Real.log c ≤ 16 * Real.log (2 * (valuationIdentity l C : ℝ)) := by
    rw [hc]
    exact logBound_606 (valuationIdentity l C) hn _ (by norm_num) (by norm_num) 5 (by norm_num)
  have hcast : (((2 * valuationIdentity l C : ℕ) : ℝ)) = 2 * (valuationIdentity l C : ℝ) := by push_cast; ring
  rw [hcast, hbl] at hG
  rw [hbg] at h1
  push_cast at hG
  have hm := mul_le_mul_of_nonneg_left hL hd0Impl.le
  apply le_of_mul_le_mul_left _ hd0Impl
  nlinarith [h1, hG, hm]

end toAffineInProof_13

end

end IsogenyEstimates.V.CardNsmulEqZeroLogHeightMulLeTheory
