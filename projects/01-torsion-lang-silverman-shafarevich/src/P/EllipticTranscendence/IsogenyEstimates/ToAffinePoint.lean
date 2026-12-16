import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.LogConditionCondition
import P.EllipticTranscendence.PeriodLattices.BasisLattice
import P.EllipticTranscendence.PeriodLattices.PeriodPairDerivWeierstrassP
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleCharZeroCondition2
import P.EllipticTranscendence.IsogenyEstimates.SubmodulePointSubmodule2
import P.EllipticTranscendence.IsogenyEstimates.PointSubmoduleNormZero
import P.EllipticTranscendence.DifferentialElimination.IsAlgebraicAlgebraMap
import P.EllipticTranscendence.IsogenyEstimates.HeightDistinct

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.DiteEntriesTheory

open Polynomial WeierstrassCurve.Affine

noncomputable section

lemma latticeBound {l : ℂ} (Λ : PeriodPairMatrixPrimData l) : Λ.L1.lattice ≤ Λ.L2.lattice := by
  unfold PeriodPair.lattice
  rw [Submodule.span_le]
  intro z hz
  rcases hz with rfl | hz
  · rw [Λ.hM0Impl]
    exact Submodule.add_mem _
      (by rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (PeriodPair.ω₁_mem_lattice _))
      (by rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (PeriodPair.ω₂_mem_lattice _))
  · rw [Set.mem_singleton_iff.mp hz, Λ.hM1]
    exact Submodule.add_mem _
      (by rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (PeriodPair.ω₁_mem_lattice _))
      (by rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (PeriodPair.ω₂_mem_lattice _))

lemma inrNeZero_2 {l : ℂ} (Λ : PeriodPairMatrixPrimData l) : l ≠ 0 ∧ l ≠ 1 := by
  have key : ¬ (l = 0 ∨ l = 1) := by
    intro hl
    obtain ⟨z, hz, hwp⟩ := IsogenyEstimates.TranscendenceMethod.weierstrassPInProof_2 Λ.L1 (l + arrIdentity l / 3)
    have hns := IsogenyEstimates.TranscendenceMethod.TidLePureIffTheory.toAffineNonsingular Λ.L1 (arrIdentity l) hz
    rw [IsogenyEstimates.TranscendenceMethod.U.weierstrassCurveIdentity Λ.L1 l Λ.sInfExp] at hns
    have hx : IsogenyEstimates.TranscendenceMethod.U.periodPairWeierstrassP_2 Λ.L1 (arrIdentity l) z = l := by
      simp only [IsogenyEstimates.TranscendenceMethod.U.periodPairWeierstrassP_2, hwp]; ring
    rw [hx] at hns
    rw [nonsingular_iff', equation_iff'] at hns
    obtain ⟨he, hd⟩ := hns
    simp only [weierstrassCurveSubmodule, arrIdentity] at he hd
    have hy : IsogenyEstimates.TranscendenceMethod.U.periodPairDerivWeierstrassP Λ.L1 z = 0 := by
      rcases hl with rfl | rfl
      · have : IsogenyEstimates.TranscendenceMethod.U.periodPairDerivWeierstrassP Λ.L1 z ^ 2 = 0 := by linear_combination he
        exact pow_eq_zero_iff (n := 2) (by norm_num)           |>.mp this
      · have : IsogenyEstimates.TranscendenceMethod.U.periodPairDerivWeierstrassP Λ.L1 z ^ 2 = 0 := by linear_combination he
        exact pow_eq_zero_iff (n := 2) (by norm_num)           |>.mp this
    rw [hy] at hd
    rcases hl with rfl | rfl <;> norm_num at hd
  exact ⟨fun h => key (Or.inl h), fun h => key (Or.inr h)⟩

end

end IsogenyEstimates.TranscendenceMethod.DiteEntriesTheory

namespace IsogenyEstimates.TranscendenceMethod.DiteEntriesTheory

open Polynomial WeierstrassCurve.Affine

noncomputable section

lemma pointEqZero_3 (W₁ W₂ : WeierstrassCurve ℂ) (hW : W₁ = W₂) (x y : ℂ)
    (h1 : W₁.toAffine.Nonsingular x y) (h2 : W₂.toAffine.Nonsingular x y) (n : ℕ)
    (hn : n • (Point.some x y h2 : W₂.toAffine.Point) = 0) :
    n • (Point.some x y h1 : W₁.toAffine.Point) = 0 := by
  subst hW
  exact hn

lemma analyticAtEqAlgebraMap (F : IntermediateField ℚ ℂ) (lF : F) {l : ℂ} (hl : (lF : ℂ) = l) :
    (weierstrassCurveSubmodule lF).map (algebraMap F ℂ) = weierstrassCurveSubmodule l := by
  simp only [WeierstrassCurve.map, weierstrassCurveSubmodule, arrIdentity, map_zero, map_neg, map_add, map_one,
    IntermediateField.algebraMap_apply, hl]

lemma pointSubmoduleIdentity_11 (F : IntermediateField ℚ ℂ) (lF : F) {l : ℂ} (hl : (lF : ℂ) = l)
    (T : (weierstrassCurveSubmodule l).toAffine.Point) (hT : T ≠ 0) (hx : pointSubmodule T ∈ F) (hy : IsogenyEstimates.V.pointSubmodule_2 T ∈ F) (n : ℕ)
    (hn : n • T = 0) :
    ∃ AddSubmonoidTotalDegreeCondition_2 : (weierstrassCurveSubmodule lF).toAffine.Point, ((pointSubmodule AddSubmonoidTotalDegreeCondition_2 : F) : ℂ) = pointSubmodule T ∧ n • AddSubmonoidTotalDegreeCondition_2 = 0 ∧ AddSubmonoidTotalDegreeCondition_2 ≠ 0 := by
  cases T with
  | zero => exact absurd rfl hT
  | some x y h =>
    have hx' : x ∈ F := hx
    have hy' : y ∈ F := hy
    have hW := analyticAtEqAlgebraMap F lF hl
    have hF : (weierstrassCurveSubmodule lF).toAffine.Nonsingular (⟨x, hx'⟩ : F) ⟨y, hy'⟩ := by
      rw [← WeierstrassCurve.Affine.map_nonsingular (W := (weierstrassCurveSubmodule lF).toAffine)
        (f := algebraMap F ℂ) (algebraMap F ℂ).injective]
      show ((weierstrassCurveSubmodule lF).map (algebraMap F ℂ)).toAffine.Nonsingular x y
      rw [hW]
      exact h
    refine ⟨.some _ _ hF, rfl, ?_, Point.some_ne_zero _⟩
    have hinj : Function.Injective (IsogenyEstimates.V.toAffinePoint lF ℂ) := Point.map_injective _
    apply hinj
    rw [map_nsmul, map_zero]
    exact pointEqZero_3 ((weierstrassCurveSubmodule lF).baseChange ℂ) (weierstrassCurveSubmodule l) hW x y _ h n hn

lemma finiteDimensionalMembership_2 (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (S : Set ℂ)
    (hS : S.Finite) (isIntegralInProof_185 : ∀ x ∈ S, IsIntegral ℚ x) :
    ∃ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F ∧ (∀ a, ι a ∈ F) ∧ S ⊆ F := by
  have : Finite S := hS.to_subtype
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin isIntegralInProof_185
  have : FiniteDimensional ℚ ι.toRatAlgHom.fieldRange :=
    (AlgEquiv.ofInjectiveField ι.toRatAlgHom).toLinearEquiv.finiteDimensional
  refine ⟨ι.toRatAlgHom.fieldRange ⊔ IntermediateField.adjoin ℚ S, inferInstance, ?_, ?_⟩
  · intro a
    exact (le_sup_left : ι.toRatAlgHom.fieldRange ≤ _) ⟨a, rfl⟩
  · intro x hx
    exact (le_sup_right : IntermediateField.adjoin ℚ S ≤ _) (IntermediateField.subset_adjoin ℚ S hx)

section Bounds

variable {F : Type} [Field F]

lemma bBound_49 (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y)) {r a b c : F}
    {B : ℝ} (hB : 1 ≤ B) (ha : w a ≤ B) (hb : w b ≤ B) (hc : w c ≤ B)
    (h : r ^ 3 + a * r ^ 2 + b * r + c = 0) : w r ≤ B := by
  by_contra hr
  rw [not_le] at hr
  have h1 : 1 < w r := lt_of_le_of_lt hB hr
  have hr3Impl : r ^ 3 = -(a * r ^ 2 + b * r + c) := by linear_combination h
  have e : w (r ^ 3) ≤ B * w r ^ 2 := by
    rw [hr3Impl, AbsoluteValue.map_neg]
    have p1 : w (a * r ^ 2) ≤ B * w r ^ 2 := by
      rw [map_mul, map_pow]; exact mul_le_mul_of_nonneg_right ha (by positivity)
    have p2 : w (b * r) ≤ B * w r ^ 2 := by
      rw [map_mul]
      have : w r ≤ w r ^ 2 := by nlinarith
      calc w b * w r ≤ B * w r := mul_le_mul_of_nonneg_right hb (w.nonneg _)
        _ ≤ B * w r ^ 2 := mul_le_mul_of_nonneg_left this (by linarith)
    have p3Impl : w c ≤ B * w r ^ 2 := by
      have : 1 ≤ w r ^ 2 := by nlinarith
      nlinarith
    exact (hna _ _).trans (max_le ((hna _ _).trans (max_le p1 p2)) p3Impl)
  rw [map_pow] at e
  have hpos : 0 < w r ^ 2 := by positivity
  have : w r * w r ^ 2 ≤ B * w r ^ 2 := by nlinarith
  have := le_of_mul_le_mul_right this hpos
  linarith

lemma addBound_716 (w : AbsoluteValue F ℝ) {r a b c : F}
    (h : r ^ 3 + a * r ^ 2 + b * r + c = 0) : w r ≤ 1 + w a + w b + w c := by
  by_cases hr : w r ≤ 1
  · have := w.nonneg a; have := w.nonneg b; have := w.nonneg c; linarith
  rw [not_le] at hr
  have hr3Impl : r ^ 3 = -(a * r ^ 2 + b * r + c) := by linear_combination h
  have e : w (r ^ 3) ≤ w a * w r ^ 2 + w b * w r + w c := by
    rw [hr3Impl, AbsoluteValue.map_neg]
    calc w (a * r ^ 2 + b * r + c) ≤ w (a * r ^ 2 + b * r) + w c := w.add_le _ _
      _ ≤ w (a * r ^ 2) + w (b * r) + w c := by linarith [w.add_le (a * r ^ 2) (b * r)]
      _ = _ := by rw [map_mul, map_mul, map_pow]
  rw [map_pow] at e
  have ha := w.nonneg a; have hb := w.nonneg b; have hc := w.nonneg c
  have h2 : w r ≤ w r ^ 2 := by nlinarith
  have h3 : 1 ≤ w r ^ 2 := by nlinarith
  have e2 : w r * w r ^ 2 ≤ (w a + w b + w c) * w r ^ 2 := by nlinarith
  have := le_of_mul_le_mul_right e2 (by positivity)
  linarith

end Bounds

end

end IsogenyEstimates.TranscendenceMethod.DiteEntriesTheory

namespace IsogenyEstimates.TranscendenceMethod.DiteEntriesTheory

open Polynomial WeierstrassCurve.Affine IsogenyEstimates.V.CardNsmulEqZeroLogHeightMulLeTheory

noncomputable section

section Entries

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

def matrixInProof_59 {α : Type*} (s : Set α) (x : α → F) (l : F) : F :=
  ∑ᶠ i ∈ s, (3 * x i ^ 2 + 2 * arrIdentity l * x i + l)

def S2Impl {α : Type*} (s : Set α) (x : α → F) (l : F) : F :=
  ∑ᶠ i ∈ s, (2 * (x i * (x i - 1) * (x i - l)) + x i * (3 * x i ^ 2 + 2 * arrIdentity l * x i + l))

lemma matrixLePow_38 (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y))
    (hint : ∀ k : ℕ, w (k : F) ≤ 1) {α : Type*} (s : Set α) (hs : s.Finite) (x : α → F) (l : F)
    (X : ℝ) (hX : 1 ≤ X) (hl : w l ≤ X) (hx : ∀ i ∈ s, w (x i) ≤ X) :
    w (matrixInProof_59 s x l) ≤ X ^ 2 ∧ w (S2Impl s x l) ≤ X ^ 3 := by
  have hClosedBallMembership : 0 ≤ X := by linarith
  have w1Impl : w (1 : F) ≤ X := by rw [map_one]; exact hX
  have ha2Impl : w (arrIdentity l) ≤ X := by
    unfold arrIdentity
    rw [AbsoluteValue.map_neg]
    exact addLeB w hna w1Impl hl
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hf' : ∀ i ∈ s, w (3 * x i ^ 2 + 2 * arrIdentity l * x i + l) ≤ X ^ 2 := by
    intro i hi
    have hxi := hx i hi
    refine addLeB w hna (addLeB w hna ?_ ?_) (hl.trans hX2)
    · exact ofNatLeB w hint 3 (powLeMax_6 w hxi 2)
    · exact (mulBoundInProof_220 w (ofNatLeB w hint 2 ha2Impl) hxi hClosedBallMembership).trans_eq (by ring)
  have hf : ∀ i ∈ s, w (x i * (x i - 1) * (x i - l)) ≤ X ^ 3 := by
    intro i hi
    have hxi := hx i hi
    exact (mulBoundInProof_220 w (mulBoundInProof_220 w hxi (subLeB w hna hxi w1Impl) hClosedBallMembership) (subLeB w hna hxi hl)
      (by positivity)).trans_eq (by ring)
  refine ⟨sumLeB_6 w hna hs _ _ (by positivity) hf', ?_⟩
  refine sumLeB_6 w hna hs _ _ (by positivity) fun i hi => ?_
  refine addLeB w hna (ofNatLeB w hint 2 (hf i hi)) ?_
  exact (mulBoundInProof_220 w (hx i hi) (hf' i hi) hClosedBallMembership).trans_eq (by ring)

lemma matrixLePow_35 (w : AbsoluteValue F ℝ) (hnatImpl : ∀ k : ℕ, w (k : F) = k) {α : Type*} (s : Set α)
    (hs : s.Finite) (x : α → F) (l : F) (N X : ℝ) (hN : (s.ncard : ℝ) ≤ N) (hX : 1 ≤ X)
    (hl : w l ≤ X) (hx : ∀ i ∈ s, w (x i) ≤ X) :
    w (matrixInProof_59 s x l) ≤ N * (8 * X ^ 2) ∧ w (S2Impl s x l) ≤ N * (16 * X ^ 3) := by
  have hClosedBallMembership : 0 ≤ X := by linarith
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hsum : ∀ (g : α → F) (B : ℝ), 0 ≤ B → (∀ i ∈ s, w (g i) ≤ B) →
      w (∑ᶠ i ∈ s, g i) ≤ N * B := fun g B hB h =>
    (sumLeNcard w hs g B h).trans (mul_le_mul_of_nonneg_right hN hB)
  have ha2Impl : w (arrIdentity l) ≤ 2 * X := by
    unfold arrIdentity
    rw [AbsoluteValue.map_neg]
    have := w.add_le 1 l
    rw [map_one] at this
    linarith
  have hf' : ∀ i ∈ s, w (3 * x i ^ 2 + 2 * arrIdentity l * x i + l) ≤ 8 * X ^ 2 := by
    intro i hi
    have hxi := hx i hi
    have e1 := w.add_le (3 * x i ^ 2 + 2 * arrIdentity l * x i) l
    have e2 := w.add_le (3 * x i ^ 2) (2 * arrIdentity l * x i)
    rw [ofNatIdentity w hnatImpl 3, map_mul, ofNatIdentity w hnatImpl 2, map_pow] at e2
    have p1 : w (x i) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (w.nonneg _) hxi 2
    have p2 : w (arrIdentity l) * w (x i) ≤ (2 * X) * X := mul_le_mul ha2Impl hxi (w.nonneg _) (by linarith)
    nlinarith
  have hf : ∀ i ∈ s, w (x i * (x i - 1) * (x i - l)) ≤ 4 * X ^ 3 := by
    intro i hi
    have hxi := hx i hi
    have q1Impl : w (x i - 1) ≤ 2 * X := by
      have := subLeAdd_13 w (x i) 1
      rw [map_one] at this
      linarith
    have q2Impl : w (x i - l) ≤ 2 * X := by
      have := subLeAdd_13 w (x i) l
      linarith
    exact (mulBoundInProof_220 w (mulBoundInProof_220 w hxi q1Impl hClosedBallMembership) q2Impl (by positivity)).trans_eq (by ring)
  refine ⟨hsum _ _ (by positivity) hf', hsum _ _ (by positivity) fun i hi => ?_⟩
  have e := w.add_le (2 * (x i * (x i - 1) * (x i - l))) (x i * (3 * x i ^ 2 + 2 * arrIdentity l * x i + l))
  rw [ofNatIdentity w hnatImpl 2] at e
  have em := map_mul w (x i) (3 * x i ^ 2 + 2 * arrIdentity l * x i + l)
  have p := mul_le_mul (hx i hi) (hf' i hi) (w.nonneg _) hClosedBallMembership
  have := hf i hi
  have e2 : (OfNat.ofNat 2 : ℝ) = 2 := rfl
  nlinarith

structure ValuationSubmonoidCondition (l t1 t2 : F) (r : Fin 3 → F) : Prop where
  c2 : -(r 0 + r 1 + r 2) = -(1 + l)
  c1 : r 0 * r 1 + r 0 * r 2 + r 1 * r 2 = l - 5 * t1
  c0 : -(r 0 * r 1 * r 2) = -4 * arrIdentity l * t1 - 7 * t2

lemma optionEquivLeftEqZero_2 (r : Fin 3 → F) (i : Fin 3) :
    r i ^ 3 + (-(r 0 + r 1 + r 2)) * r i ^ 2 + (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) * r i +
      (-(r 0 * r 1 * r 2)) = 0 := by
  fin_cases i <;> simp <;> ring

lemma succLePow_2 (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y))
    (hint : ∀ k : ℕ, w (k : F) ≤ 1) {l t1 t2 : F} {r : Fin 3 → F} (hR : ValuationSubmonoidCondition l t1 t2 r)
    (X : ℝ) (hX : 1 ≤ X) (hl : w l ≤ X) (h1 : w t1 ≤ X ^ 2) (h2 : w t2 ≤ X ^ 3) :
    ∀ i : Fin 8, w (periodPair l r i.succ) ≤ X ^ 3 := by
  have hClosedBallMembership : 0 ≤ X := by linarith
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have varsX : X ^ 2 ≤ X ^ 3 := by nlinarith
  have w1Impl : w (1 : F) ≤ X := by rw [map_one]; exact hX
  have ha2Impl : w (arrIdentity l) ≤ X := by
    unfold arrIdentity
    rw [AbsoluteValue.map_neg]
    exact addLeB w hna w1Impl hl
  have e3Impl : w (-(r 0 + r 1 + r 2)) ≤ X ^ 3 := by
    rw [hR.c2]; exact ha2Impl.trans (hX2.trans varsX)
  have e4 : w (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) ≤ X ^ 3 := by
    rw [hR.c1]; exact (subLeB w hna (hl.trans hX2) (ofNatLeB w hint 5 h1)).trans varsX
  have e5 : w (-(r 0 * r 1 * r 2)) ≤ X ^ 3 := by
    rw [hR.c0]
    refine subLeB w hna ?_ (ofNatLeB w hint 7 h2)
    have : w (-4 * arrIdentity l * t1) = w (4 * (arrIdentity l * t1)) := by
      rw [show (-4 : F) * arrIdentity l * t1 = -(4 * (arrIdentity l * t1)) by ring, AbsoluteValue.map_neg]
    rw [this]
    exact ofNatLeB w hint 4 ((mulBoundInProof_220 w ha2Impl h1 hClosedBallMembership).trans_eq (by ring))
  have hr : ∀ j : Fin 3, w (r j) ≤ X ^ 3 := fun j =>
    bBound_49 w hna (one_le_pow₀ hX) e3Impl e4 e5 (optionEquivLeftEqZero_2 r j)
  intro i
  fin_cases i
  · exact hl.trans (hX2.trans varsX)
  · show w (-(1 + l)) ≤ _
    exact (show w (arrIdentity l) ≤ X by exact ha2Impl).trans (hX2.trans varsX)
  · exact e3Impl
  · exact e4
  · exact e5
  · exact hr 0
  · exact hr 1
  · exact hr 2

lemma succLePow (w : AbsoluteValue F ℝ) (hnatImpl : ∀ k : ℕ, w (k : F) = k) {l t1 t2 : F}
    {r : Fin 3 → F} (hR : ValuationSubmonoidCondition l t1 t2 r) (N X : ℝ) (hN : 1 ≤ N) (hX : 1 ≤ X) (hl : w l ≤ X)
    (h1 : w t1 ≤ N * (8 * X ^ 2)) (h2 : w t2 ≤ N * (16 * X ^ 3)) :
    ∀ i : Fin 8, w (periodPair l r i.succ) ≤ 220 * N * X ^ 3 := by
  have hClosedBallMembership : 0 ≤ X := by linarith
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have varsX : X ^ 2 ≤ X ^ 3 := by nlinarith
  have hNX : X ^ 3 ≤ N * X ^ 3 := le_mul_of_one_le_left (by positivity) hN
  have ha2Impl : w (arrIdentity l) ≤ 2 * X := by
    unfold arrIdentity
    rw [AbsoluteValue.map_neg]
    have := w.add_le 1 l
    rw [map_one] at this
    linarith
  have e3Impl : w (-(r 0 + r 1 + r 2)) ≤ 2 * X := by rw [hR.c2]; exact ha2Impl
  have e4 : w (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) ≤ X + 40 * N * X ^ 2 := by
    rw [hR.c1]
    have := subLeAdd_13 w l (5 * t1)
    rw [ofNatIdentity w hnatImpl 5] at this
    linarith
  have e5 : w (-(r 0 * r 1 * r 2)) ≤ 176 * N * X ^ 3 := by
    rw [hR.c0]
    have := subLeAdd_13 w (-4 * arrIdentity l * t1) (7 * t2)
    rw [ofNatIdentity w hnatImpl 7] at this
    have h4 : w (-4 * arrIdentity l * t1) = 4 * (w (arrIdentity l) * w t1) := by
      rw [show (-4 : F) * arrIdentity l * t1 = -(4 * (arrIdentity l * t1)) by ring, AbsoluteValue.map_neg,
        ofNatIdentity w hnatImpl 4, map_mul]
    have p : w (arrIdentity l) * w t1 ≤ (2 * X) * (N * (8 * X ^ 2)) :=
      mul_le_mul ha2Impl h1 (w.nonneg _) (by positivity)
    nlinarith
  have hr : ∀ j : Fin 3, w (r j) ≤ 220 * N * X ^ 3 := by
    intro j
    have := addBound_716 w (optionEquivLeftEqZero_2 r j)
    have hN2 : X ^ 2 ≤ N * X ^ 2 := le_mul_of_one_le_left (by positivity) hN
    nlinarith
  have hbig : X ≤ N * X ^ 3 := hX2.trans (varsX.trans hNX)
  intro i
  fin_cases i
  · show w l ≤ _; nlinarith
  · show w (-(1 + l)) ≤ _
    have : w (arrIdentity l) ≤ 2 * X := ha2Impl
    unfold arrIdentity at this
    nlinarith
  · show w (-(r 0 + r 1 + r 2)) ≤ _; nlinarith
  · show w (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) ≤ _
    have hN2 : X ^ 2 ≤ N * X ^ 2 := le_mul_of_one_le_left (by positivity) hN
    nlinarith
  · show w (-(r 0 * r 1 * r 2)) ≤ _; nlinarith
  · exact hr 0
  · exact hr 1
  · exact hr 2

end Entries

end

end IsogenyEstimates.TranscendenceMethod.DiteEntriesTheory

namespace IsogenyEstimates.TranscendenceMethod.DiteEntriesTheory

open Polynomial WeierstrassCurve.Affine IsogenyEstimates.V.CardNsmulEqZeroLogHeightMulLeTheory NumberField

noncomputable section

lemma aIdentity_139 {R : Type} [CommRing R] (a b c a' b' c' : R)
    (h : X ^ 3 + Polynomial.C a * X ^ 2 + Polynomial.C b * X + Polynomial.C c =
      X ^ 3 + Polynomial.C a' * X ^ 2 + Polynomial.C b' * X + Polynomial.C c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have h2 := congrArg (fun p => Polynomial.coeff p 2) h
  have h1 := congrArg (fun p => Polynomial.coeff p 1) h
  have h0 := congrArg (fun p => Polynomial.coeff p 0) h
  simp [coeff_X_pow, coeff_X, coeff_C] at h2 h1 h0
  exact ⟨h2, h1, h0⟩

lemma polynomialIdentity_203 {R : Type} [CommRing R] (ρ : Fin 3 → R) :
    ∏ i : Fin 3, (X - Polynomial.C (ρ i)) =
      X ^ 3 + Polynomial.C (-(ρ 0 + ρ 1 + ρ 2)) * X ^ 2 +
        Polynomial.C (ρ 0 * ρ 1 + ρ 0 * ρ 2 + ρ 1 * ρ 2) * X + Polynomial.C (-(ρ 0 * ρ 1 * ρ 2)) := by
  rw [Fin.prod_univ_three]
  simp only [map_neg, map_add, map_mul]
  ring

lemma logBound_640 : Real.log ((10 : ℝ) ^ 6) ≤ 143 / 10 := by
  have depCondition_6 : (10 : ℝ) ^ 6 < Real.exp 14 := by
    have h := Real.exp_one_gt_d9
    have e : Real.exp 14 = Real.exp 1 ^ 14 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc (10 : ℝ) ^ 6 < 2.7182818283 ^ 14 := by norm_num
      _ ≤ Real.exp 1 ^ 14 := pow_le_pow_left₀ (by norm_num) h.le 14
  have := (Real.log_lt_iff_lt_exp (by norm_num)).mpr depCondition_6
  exact le_of_lt (this.trans (by norm_num))

theorem hlengthLatticeBound (toAffineInProof_8 : IsogenyEstimates.TranscendenceMethod.U.IsAlgebraicToAffineCondition) : IsogenyEstimates.TranscendenceMethod.AbsLogHeightAbsMulHeightTheory.NumberFieldPolynomialCondition_16 := by
  intro l Λ K1 _ _ ι l1 r hl1Impl hg
  obtain ⟨hAlgebraMapNeZero, hToAffine_5⟩ := inrNeZero_2 Λ
  have hlength := latticeBound Λ
  set expSym := IsogenyEstimates.TranscendenceMethod.U.addSubgroupToAffine_2 Λ.L1 Λ.L2 (arrIdentity l) (weierstrassCurveSubmodule l) with hCdef
  haveI : Finite expSym := (IsogenyEstimates.TranscendenceMethod.hlengthArrIdentity_2 l Λ.L1 Λ.L2 Λ.sInfExp hlength).1
  have hordImpl : valuationIdentity l expSym = Λ.N := IsogenyEstimates.TranscendenceMethod.latticeInProof_3 l Λ.L1 Λ.L2 Λ.M Λ.sInfExp Λ.hM0Impl Λ.hM1
  have hMaxEqAdd : Λ.traceEqZero 2 = g l expSym := by
    have hb : Λ.detEqFromCols 2 = Λ.L2 := by simp [PeriodPairMatrixPrimData.detEqFromCols]
    rw [PeriodPairMatrixPrimData.traceEqZero, hb]
    exact IsogenyEstimates.TranscendenceMethod.hlengthArrIdentity l Λ.L1 Λ.L2 Λ.sInfExp hlength
  have hn : 0 < valuationIdentity l expSym := valuationIdentityPos l expSym
  rw [hMaxEqAdd, polynomialIdentity_203] at hg
  obtain ⟨hc2Impl, hc1, hc0⟩ := aIdentity_139 _ _ _ _ _ _ hg
  have hIsAlgebraicEqBy_10 : IsAlgebraic ℚ l := by
    rw [← hl1Impl]
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) l1).algHom ι.toRatAlgHom
  have hcoord : ∀ T ∈ toAffinePoint_12 l expSym, IsIntegral ℚ (pointSubmodule T) ∧ IsIntegral ℚ (IsogenyEstimates.V.pointSubmodule_2 T) := by
    intro T hT
    cases T with
    | zero => exact absurd rfl hT.2
    | some x y h =>
      have hLogBound_39 := valuationIdentityEqZero_16 l expSym hT.1
      have hfo : addOrderOf (Point.some x y h : (weierstrassCurveSubmodule l).toAffine.Point) ≠ 0 :=
        (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, hn, hLogBound_39⟩).addOrderOf_pos.ne'
      obtain ⟨ha, hb⟩ := toAffineInProof_8 l hIsAlgebraicEqBy_10 x y h hfo
      exact ⟨ha.isIntegral, hb.isIntegral⟩
  set S : Set ℂ := pointSubmodule '' toAffinePoint_12 l expSym ∪ IsogenyEstimates.V.pointSubmodule_2 '' toAffinePoint_12 l expSym with hS
  have hSfinImpl : S.Finite := ((subsetToFinite l expSym).image _).union ((subsetToFinite l expSym).image _)
  have hIsIntegralEqBy_3 : ∀ z ∈ S, IsIntegral ℚ z := by
    rintro z (⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩)
    · exact (hcoord T hT).1
    · exact (hcoord T hT).2
  obtain ⟨F, hfd, hAlgebraMapIdentity_50, modMonomialInProof⟩ := finiteDimensionalMembership_2 K1 ι S hSfinImpl hIsIntegralEqBy_3
  have : NumberField F := {}
  let φ : K1 →+* F := ι.codRestrict F hAlgebraMapIdentity_50
  have hφ : ∀ a, ((φ a : F) : ℂ) = ι a := fun a => rfl
  set lF : F := φ l1 with toAffineInProof_11
  have hOutDistinct : (lF : ℂ) = l := hl1Impl
  have hLFDistinct_2 : lF ≠ 0 := by
    intro h; apply hAlgebraMapNeZero; rw [← hOutDistinct, h]; rfl
  have hLFDistinct : lF ≠ 1 := by
    intro h; apply hToAffine_5; rw [← hOutDistinct, h]; rfl
  let algebraMapIdentity_13 : (weierstrassCurveSubmodule l).toAffine.Point → F := fun T =>
    @dite _ (pointSubmodule T ∈ F) (Classical.propDecidable _) (fun h => ⟨pointSubmodule T, h⟩) (fun _ => 0)
  have hxF : ∀ T ∈ toAffinePoint_12 l expSym, ((algebraMapIdentity_13 T : F) : ℂ) = pointSubmodule T := by
    intro T hT
    simp only [algebraMapIdentity_13]
    split
    · rfl
    · next h => exact absurd (modMonomialInProof (Or.inl ⟨T, hT, rfl⟩)) h
  have hpts : ∀ T ∈ toAffinePoint_12 l expSym, ∃ AddSubmonoidTotalDegreeCondition_2 : (weierstrassCurveSubmodule lF).toAffine.Point,
      pointSubmodule AddSubmonoidTotalDegreeCondition_2 = algebraMapIdentity_13 T ∧ valuationIdentity l expSym • AddSubmonoidTotalDegreeCondition_2 = 0 ∧ AddSubmonoidTotalDegreeCondition_2 ≠ 0 := by
    intro T hT
    obtain ⟨AddSubmonoidTotalDegreeCondition_2, h1, h2, h3⟩ := pointSubmoduleIdentity_11 F lF hOutDistinct T hT.2 (modMonomialInProof (Or.inl ⟨T, hT, rfl⟩))
      (modMonomialInProof (Or.inr ⟨T, hT, rfl⟩)) _ (valuationIdentityEqZero_16 l expSym hT.1)
    exact ⟨AddSubmonoidTotalDegreeCondition_2, Subtype.ext (h1.trans (hxF T hT).symm), h2, h3⟩
  set complexInProof_33 : F := matrixInProof_59 (toAffinePoint_12 l expSym) algebraMapIdentity_13 lF with matrixExpSym
  set complexInProof_39 : F := S2Impl (toAffinePoint_12 l expSym) algebraMapIdentity_13 lF with expSym_52
  have hdmemInProof_2 := subsetToFinite l expSym
  have hA : ∀ z : F, algebraMap F ℂ z = (z : ℂ) := fun _ => rfl
  have hExpSymIdentity : (complexInProof_33 : ℂ) = linearIndependentIff l expSym := by
    rw [matrixExpSym, matrixInProof_59, linearIndependentIff, finsum_mem_eq_finite_toFinset_sum _ hdmemInProof_2,
      finsum_mem_eq_finite_toFinset_sum _ hdmemInProof_2, ← hA, map_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Set.Finite.mem_toFinset] at hT
    rw [derivativeEqArrIdentity]
    simp only [map_add, map_mul, map_pow, map_ofNat, map_neg, map_one, map_sub, arrIdentity]
    simp only [hA, hxF T hT, hOutDistinct]
  have hReesAlgebraEqAdd : (complexInProof_39 : ℂ) = spanIff l expSym := by
    rw [expSym_52, S2Impl, spanIff, finsum_mem_eq_finite_toFinset_sum _ hdmemInProof_2,
      finsum_mem_eq_finite_toFinset_sum _ hdmemInProof_2, ← hA, map_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Set.Finite.mem_toFinset] at hT
    rw [derivativeEqArrIdentity, evalEqArrIdentity]
    simp only [map_add, map_mul, map_pow, map_ofNat, map_neg, map_one, map_sub, arrIdentity]
    simp only [hA, hxF T hT, hOutDistinct]
  set matrixZModEqEval_2 : Fin 3 → F := fun i => φ (r i) with hGt_12
  have hR : ValuationSubmonoidCondition lF complexInProof_33 complexInProof_39 matrixZModEqEval_2 := by
    refine ⟨?_, ?_, ?_⟩
    · apply (algebraMap F ℂ).injective
      simp only [map_neg, map_add, map_mul, map_sub, map_ofNat, map_one, arrIdentity]
      simp only [hA, hGt_12, hφ, hOutDistinct]
      have h := hc2Impl
      simp only [arrIdentity] at h
      linear_combination -h
    · apply (algebraMap F ℂ).injective
      simp only [map_neg, map_add, map_mul, map_sub, map_ofNat, map_one, arrIdentity]
      simp only [hA, hGt_12, hφ, hOutDistinct, hExpSymIdentity]
      linear_combination -hc1
    · apply (algebraMap F ℂ).injective
      simp only [map_neg, map_add, map_mul, map_sub, map_ofNat, map_one, arrIdentity]
      simp only [hA, hGt_12, hφ, hOutDistinct, hExpSymIdentity, hReesAlgebraEqAdd]
      have h := hc0
      simp only [arrIdentity] at h
      linear_combination -h
  have hNeInProof : periodPair l1 r ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have frameInProof_3 := IsogenyEstimates.G.heightDistinct K1 F φ (Fin 9) (periodPair l1 r) hNeInProof
  have hmapImpl : (fun i => φ (periodPair l1 r i)) = periodPair lF matrixZModEqEval_2 := by
    funext i
    fin_cases i <;> simp [periodPair, hGt_12, toAffineInProof_11]
  rw [hmapImpl] at frameInProof_3
  rw [← frameInProof_3, ← (IsogenyEstimates.G.affineHeightIdentity_2 K1 F φ l1), ← hordImpl]
  set N : ℕ := valuationIdentity l expSym with hXIdentity_2
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hn
  set y : Fin 8 → F := fun i => periodPair lF matrixZModEqEval_2 i.succ with hy
  have he : periodPair lF matrixZModEqEval_2 = IsogenyEstimates.G.elimInProof_31 y ∘ finSuccEquiv 8 := by
    funext i
    cases i using Fin.cases with
    | zero => simp [IsogenyEstimates.G.elimInProof_31, periodPair]
    | succ j => simp [IsogenyEstimates.G.elimInProof_31, hy]
  rw [he, Height.logHeight_comp_equiv]
  set c : ℝ := 10 ^ 6 * (N : ℝ) ^ 7 with hc
  have hc1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ (N : ℝ) ^ 7 := one_le_pow₀ hN1
    rw [hc]; nlinarith
  have inlInr : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hfin : ∀ (v : FinitePlace F) (i : Fin 8),
      v (y i) ≤ max 1 (v lF) ^ 3 * ((v (N : F))⁻¹) ^ 6 := by
    intro v i
    set m := max 1 (v lF) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v lF ≤ m := le_max_right _ _
    have hnpos : 0 < v (N : F) := FinitePlace.pos_iff.mpr inlInr
    set ι' := (v (N : F))⁻¹ with hι'
    have hOneLeInvIdentity : 1 ≤ ι' := (one_le_inv₀ hnpos).mpr (oneBound_203 v N)
    have hx : ∀ T ∈ toAffinePoint_12 l expSym, v (algebraMapIdentity_13 T) ≤ m * ι' ^ 2 := by
      intro T hT
      obtain ⟨AddSubmonoidTotalDegreeCondition_2, h1, h2, h3⟩ := hpts T hT
      have h := pointSubmoduleLeMax_2 IsogenyEstimates.C.submodulePointSubmodule v hLFDistinct_2 hLFDistinct hn h2 h3
      rw [h1] at h
      rw [hι', inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact h
    have hX : 1 ≤ m * ι' ^ 2 := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ hOneLeInvIdentity)
    have hSumNeZero : v lF ≤ m * ι' ^ 2 := hlm.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hOneLeInvIdentity))
    obtain ⟨h1, h2⟩ := matrixLePow_38 v.val (fun x y => v.add_le x y) (oneBound_203 v) (toAffinePoint_12 l expSym) hdmemInProof_2 algebraMapIdentity_13 lF
      (m * ι' ^ 2) hX hSumNeZero hx
    have := succLePow_2 v.val (fun x y => v.add_le x y) (oneBound_203 v) hR (m * ι' ^ 2) hX hSumNeZero h1 h2 i
    exact this.trans_eq (by ring)
  have hinf : ∀ (v : InfinitePlace F) (i : Fin 8), v (y i) ≤ c * max 1 (v lF) ^ 3 := by
    intro v i
    set m := max 1 (v lF) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v lF ≤ m := le_max_right _ _
    set X : ℝ := 15 * (N : ℝ) ^ 2 * m with hDerivativeIdentity_3
    have hN2 : 1 ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1
    have hX : 1 ≤ X := by rw [hDerivativeIdentity_3]; nlinarith
    have hSumNeZero : v lF ≤ X := hlm.trans (by rw [hDerivativeIdentity_3]; nlinarith)
    have hx : ∀ T ∈ toAffinePoint_12 l expSym, v (algebraMapIdentity_13 T) ≤ X := by
      intro T hT
      obtain ⟨AddSubmonoidTotalDegreeCondition_2, h1, h2, h3⟩ := hpts T hT
      have h := pointSubmoduleLeMax IsogenyEstimates.C.pointSubmoduleNormZero v hLFDistinct_2 hLFDistinct hn h2 h3
      rw [h1] at h
      exact h
    have hcard : ((toAffinePoint_12 l expSym).ncard : ℝ) ≤ (N : ℝ) := by exact_mod_cast ncardLeValuationIdentity l expSym
    obtain ⟨h1, h2⟩ := matrixLePow_35 v.val (fun k => InfinitePlace.map_natCast v k) (toAffinePoint_12 l expSym) hdmemInProof_2
      algebraMapIdentity_13 lF N X hcard hX hSumNeZero hx
    have := succLePow v.val (fun k => InfinitePlace.map_natCast v k) hR N X hN1 hX hSumNeZero h1 h2 i
    refine this.trans ?_
    rw [hDerivativeIdentity_3, hc]
    have hMBound : 0 ≤ m ^ 3 := by positivity
    have extInProof_21 : 0 ≤ (N : ℝ) ^ 7 := by positivity
    nlinarith
  have hG := IsogenyEstimates.G.mulHeightPos F (Fin 8) y lF 3 6 N c hn hc1 hfin hinf
  have hb1 := IsogenyEstimates.G.heightEqFinrank_2 F lF
  set d : ℝ := (Module.finrank ℚ F : ℝ) with hd
  have hd0Impl : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
  have hLogCard : Real.log c = Real.log ((10 : ℝ) ^ 6) + 7 * Real.log (N : ℝ) := by
    rw [hc, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hL := logBound_640
  have hLogBound_38 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  rw [hb1] at hG
  push_cast at hG
  rw [div_le_iff₀ hd0Impl]
  have hm : d * Real.log c ≤ d * (7 * Real.log (N : ℝ) + 143 / 10) :=
    mul_le_mul_of_nonneg_left (by rw [hLogCard]; linarith) hd0Impl.le
  nlinarith [hG, hm]

end

end IsogenyEstimates.TranscendenceMethod.DiteEntriesTheory

namespace IsogenyEstimates.TranscendenceMethod

theorem hlengthLatticeBound (toAffineInProof_8 : IsogenyEstimates.TranscendenceMethod.U.IsAlgebraicToAffineCondition) : IsogenyEstimates.TranscendenceMethod.AbsLogHeightAbsMulHeightTheory.NumberFieldPolynomialCondition_16 :=
  IsogenyEstimates.TranscendenceMethod.DiteEntriesTheory.hlengthLatticeBound toAffineInProof_8

end IsogenyEstimates.TranscendenceMethod
