import Mathlib
import P.EllipticTranscendence.HolomorphicPointCounting.OrderReductionHypotheses
import P.EllipticTranscendence.HolomorphicPointCounting.MulNonnegCastNonneg
import P.EllipticTranscendence.HolomorphicPointCounting.MatrixDetCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.H.AntidiagonalTupleDegreeOfTheory

open Metric Finset

noncomputable section

variable {n : ℕ}

def hdInProof_5 (g g' : Matrix (Fin 2) (Fin 2) ℤ) : Fin 8 → ℤ :=
  ![g 0 0, g 0 1, g 1 0, g 1 1, g' 0 0, g' 0 1, g' 1 0, g' 1 1]

theorem gIdentity_39 (g g' : Matrix (Fin 2) (Fin 2) ℤ) : matrixInProof_335 0 (hdInProof_5 g g') = g := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl

theorem finCasesEq_35 (g g' : Matrix (Fin 2) (Fin 2) ℤ) : matrixInProof_335 1 (hdInProof_5 g g') = g' := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl

theorem matrixEqAdd_12 (x : Fin 8 → ℤ) (j : Fin 8) : ∃ s a b : Fin 2, matrixInProof_335 s x a b = x j := by
  have hj := j.isLt
  refine ⟨⟨j.val / 4, by omega⟩, ⟨j.val % 4 / 2, by omega⟩, ⟨j.val % 2, by omega⟩, ?_⟩
  simp only [matrixInProof_335, Matrix.of_apply]
  exact congrArg x (Fin.ext (show 4 * (j.val / 4) + 2 * (j.val % 4 / 2) + j.val % 2 = j.val by omega))

theorem ncardBound_8 {P : cardCharZero n} {S : Finset (Fin n)} {i k i' k' v1 v2 : Fin n}
    (hs : IndepCondition P S i k i' k' v1 v2) :
    (∀ s ∈ matrixInProof_121 S i k i' k', P.e s = 0) ∨ ∃ submoduleExt : ℝ, ∀ X : ℝ, 1 ≤ X →
      {u | u ∈ matrixDet_19 P i k i' k' X ∧ submoduleExt * X < u.im}.Finite ∧
      ({u | u ∈ matrixDet_19 P i k i' k' X ∧ submoduleExt * X < u.im}.ncard : ℝ) ≤ submoduleExt := by
  by_cases h0 : ∀ s ∈ matrixInProof_121 S i k i' k', P.e s = 0
  · exact Or.inl h0
  right
  push Not at h0
  obtain ⟨s, hs0, uniformPoints⟩ := h0
  have hz : ∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), a ∈ matrixInProof_121 S i k i' k' ∨ P.e a = 0 := by
    intro a ha
    by_cases haS : a ∈ S
    · exact Or.inl (Finset.mem_inter.2 ⟨haS, ha⟩)
    · exact Or.inr (aevalIffSumAlgEquiv P a (hs.1 a haS))
  have hpos : 0 < P.e s := Nat.pos_of_ne_zero uniformPoints
  have hSBound_4 : s = i ∨ s = k ∨ s = i' ∨ s = k' := by
    have := (Finset.mem_inter.1 hs0).2
    simpa using this
  have pairInProof_27 : (0 < P.e i ∨ 0 < P.e k) ∨ (0 < P.e i' ∨ 0 < P.e k') := by
    rcases hSBound_4 with h | h | h | h
    · exact Or.inl (Or.inl (h ▸ hpos))
    · exact Or.inl (Or.inr (h ▸ hpos))
    · exact Or.inr (Or.inl (h ▸ hpos))
    · exact Or.inr (Or.inr (h ▸ hpos))
  rcases pairInProof_27 with hp | hp
  · obtain ⟨C, hC⟩ := JInvariantUnlikelyIntersections.H.hdetInProof n P (matrixInProof_121 S i k i' k') i k hs.2.1 (hz i (by simp))
      (hz k (by simp)) hp
    refine ⟨C, fun X hX => ?_⟩
    obtain ⟨hfin, hcard⟩ := hC X hX
    have hsub : {u | u ∈ matrixDet_19 P i k i' k' X ∧ C * X < u.im} ⊆
        {u | u ∈ R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
          DetCondition g (P.β u i) (P.β u k) ∧ (g.det : ℝ) ≤ X ∧ (i = k → MatrixScalarCondition g)} := by
      rintro u ⟨⟨hR, g, g', hd, hd', hm, hm', hn, hn'⟩, hu⟩
      exact ⟨hR, hu, g, hm, hd, hn⟩
    exact ⟨hfin.subset hsub, le_trans (by exact_mod_cast Set.ncard_le_ncard hsub hfin) hcard⟩
  · obtain ⟨C, hC⟩ := JInvariantUnlikelyIntersections.H.hdetInProof n P (matrixInProof_121 S i k i' k') i' k' hs.2.1 (hz i' (by simp))
      (hz k' (by simp)) hp
    refine ⟨C, fun X hX => ?_⟩
    obtain ⟨hfin, hcard⟩ := hC X hX
    have hsub : {u | u ∈ matrixDet_19 P i k i' k' X ∧ C * X < u.im} ⊆
        {u | u ∈ R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
          DetCondition g (P.β u i') (P.β u k') ∧ (g.det : ℝ) ≤ X ∧ (i' = k' → MatrixScalarCondition g)} := by
      rintro u ⟨⟨hR, g, g', hd, hd', hm, hm', hn, hn'⟩, hu⟩
      exact ⟨hR, hu, g', hm', hd', hn'⟩
    exact ⟨hfin.subset hsub, le_trans (by exact_mod_cast Set.ncard_le_ncard hsub hfin) hcard⟩

theorem rangeEqIdeal {P : cardCharZero n} {S : Finset (Fin n)} {i k i' k' v1 v2 : Fin n}
    (hs : IndepCondition P S i k i' k' v1 v2) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
      (matrixDet_19 P i k i' k' X).Finite ∧ ((matrixDet_19 P i k i' k' X).ncard : ℝ) ≤ C * X ^ ε := by
  classical
  obtain ⟨derivativeEqSubmodule, T1, hclImpl⟩ := binaryPolynomialLam hs (ε / 42) (by positivity) 6 le_rfl 1 le_rfl
  obtain ⟨xMemCard, hHcomm⟩ := JInvariantUnlikelyIntersections.H.mulNonnegCastNonneg_3 n P
  obtain ⟨submoduleExt, hCF⟩ : ∃ submoduleExt : ℝ, (∀ s ∈ matrixInProof_121 S i k i' k', P.e s = 0) ∨ ∀ X : ℝ, 1 ≤ X →
      {u | u ∈ matrixDet_19 P i k i' k' X ∧ submoduleExt * X < u.im}.Finite ∧
      ({u | u ∈ matrixDet_19 P i k i' k' X ∧ submoduleExt * X < u.im}.ncard : ℝ) ≤ submoduleExt := by
    rcases ncardBound_8 hs with h | ⟨submoduleExt, h⟩
    · exact ⟨0, Or.inl h⟩
    · exact ⟨submoduleExt, Or.inr h⟩
  have hK0 : 0 ≤ |xMemCard| + |submoduleExt| + (T1 : ℝ) + 6 := by positivity
  refine ⟨|submoduleExt| + |derivativeEqSubmodule| * (|xMemCard| + |submoduleExt| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)), fun X hX => ?_⟩
  have hXPos : 0 < X := by linarith
  have hX2 : 1 ≤ X ^ 2 := by nlinarith
  have hDetBound : ∀ u ∈ matrixDet_19 P i k i' k' X, ∃ x : Fin 8 → ℤ, ((matrixInProof_335 0 x).det : ℝ) ≤ X ∧
      ((matrixInProof_335 1 x).det : ℝ) ≤ X ∧ DetCondition (matrixInProof_335 0 x) (P.β u i) (P.β u k) ∧
      DetCondition (matrixInProof_335 1 x) (P.β u i') (P.β u k') ∧ (i = k → MatrixScalarCondition (matrixInProof_335 0 x)) ∧
      (i' = k' → MatrixScalarCondition (matrixInProof_335 1 x)) := by
    rintro u ⟨-, g, g', hd, hd', hm, hm', hn, hn'⟩
    refine ⟨hdInProof_5 g g', ?_⟩
    rw [gIdentity_39, finCasesEq_35]
    exact ⟨hd, hd', hm, hm', hn, hn'⟩
  choose! singleInProof_6 hxf using hDetBound
  have hMaxIdentity_41 : T1 ≤ max (max ⌈(|xMemCard| + 1) * X ^ 2⌉₊ ⌈(|submoduleExt| + 1) * X⌉₊) (max T1 2) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hPowBound_138 : (|xMemCard| + 1) * X ^ 2 ≤
      ((max (max ⌈(|xMemCard| + 1) * X ^ 2⌉₊ ⌈(|submoduleExt| + 1) * X⌉₊) (max T1 2) : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _))
  have hSubmoduleExtBound : (|submoduleExt| + 1) * X ≤
      ((max (max ⌈(|xMemCard| + 1) * X ^ 2⌉₊ ⌈(|submoduleExt| + 1) * X⌉₊) (max T1 2) : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _))
  have hMaxBound_13 : ((max (max ⌈(|xMemCard| + 1) * X ^ 2⌉₊ ⌈(|submoduleExt| + 1) * X⌉₊) (max T1 2) : ℕ) : ℝ) ≤
      (|xMemCard| + |submoduleExt| + (T1 : ℝ) + 6) * X ^ 2 := by
    have a1 := Nat.ceil_lt_add_one (show 0 ≤ (|xMemCard| + 1) * X ^ 2 by positivity)
    have a2 := Nat.ceil_lt_add_one (show 0 ≤ (|submoduleExt| + 1) * X by positivity)
    have b1Impl := abs_nonneg xMemCard
    have b2Impl := abs_nonneg submoduleExt
    have b3Impl : (0 : ℝ) ≤ T1 := Nat.cast_nonneg _
    push_cast
    apply max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> nlinarith
  set Tn : ℕ := max (max ⌈(|xMemCard| + 1) * X ^ 2⌉₊ ⌈(|submoduleExt| + 1) * X⌉₊) (max T1 2) with hTn
  have hpowImpl : (Tn : ℝ) ^ (3 * (ε / 42) * (((6 : ℕ) : ℝ) + 1)) ≤
      (|xMemCard| + |submoduleExt| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * X ^ ε := by
    have e1 : 3 * (ε / 42) * (((6 : ℕ) : ℝ) + 1) = 21 * (ε / 42) := by push_cast; ring
    rw [e1]
    calc (Tn : ℝ) ^ (21 * (ε / 42)) ≤ ((|xMemCard| + |submoduleExt| + (T1 : ℝ) + 6) * X ^ 2) ^ (21 * (ε / 42)) :=
          Real.rpow_le_rpow (by positivity) hMaxBound_13 (by positivity)
      _ = (|xMemCard| + |submoduleExt| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * (X ^ 2) ^ (21 * (ε / 42)) :=
          Real.mul_rpow hK0 (by positivity)
      _ = (|xMemCard| + |submoduleExt| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * X ^ ε := by
          congr 1
          rw [← Real.rpow_natCast X 2, ← Real.rpow_mul hXPos.le]
          congr 1
          push_cast
          ring
  have hXe : 1 ≤ X ^ ε := Real.one_le_rpow hX hε.le
  have hPowBound_151 : ∀ (Sub : Finset ℂ), (derivativeEqSubmodule * (Tn : ℝ) ^ (3 * (ε / 42) * (((6 : ℕ) : ℝ) + 1))) ≤
      |derivativeEqSubmodule| * ((|xMemCard| + |submoduleExt| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * X ^ ε) := by
    intro _
    exact (mul_le_mul_of_nonneg_right (le_abs_self derivativeEqSubmodule) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hpowImpl (abs_nonneg _))
  have hsplit : (|submoduleExt| + |derivativeEqSubmodule| * (|xMemCard| + |submoduleExt| + (T1 : ℝ) + 6) ^ (21 * (ε / 42))) * X ^ ε =
      |submoduleExt| * X ^ ε + |derivativeEqSubmodule| * ((|xMemCard| + |submoduleExt| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * X ^ ε) := by ring
  have hPowEqLeMulOfOneLeRight_9 : |submoduleExt| ≤ |submoduleExt| * X ^ ε := le_mul_of_one_le_right (abs_nonneg _) hXe
  apply ncardLeB
  intro subringMvPolynomial hAddIdentity_10
  have hbound : ∀ u ∈ subringMvPolynomial, ∀ j, |(singleInProof_6 u j : ℝ)| ≤ (Tn : ℝ) := by
    intro u hu j
    have hu' := hAddIdentity_10 hu
    obtain ⟨hd, hd', hm, hm', -, -⟩ := hxf u hu'
    obtain ⟨s, a, b, hab⟩ := matrixEqAdd_12 (singleInProof_6 u) j
    rw [← hab]
    have heightLeFinrank : |(matrixInProof_335 s (singleInProof_6 u) a b : ℝ)| ≤ xMemCard * X ^ 2 := by
      fin_cases s
      · exact hHcomm X u (matrixInProof_335 0 (singleInProof_6 u)) i k hX hu'.1 hm hd a b
      · exact hHcomm X u (matrixInProof_335 1 (singleInProof_6 u)) i' k' hX hu'.1 hm' hd' a b
    have : xMemCard * X ^ 2 ≤ (|xMemCard| + 1) * X ^ 2 := by nlinarith [le_abs_self xMemCard]
    linarith
  have mk : ∀ Sub : Finset ℂ, Sub ⊆ subringMvPolynomial → ((∀ s ∈ matrixInProof_121 S i k i' k', P.e s = 0) ∨
      ∀ u ∈ Sub, u.im ≤ (Tn : ℝ)) → OrderReductionHypotheses P S i k i' k' Sub singleInProof_6 Tn := by
    intro Sub hsub hlast
    exact ⟨fun u hu => (hAddIdentity_10 (hsub hu)).1, fun u hu => (hxf u (hAddIdentity_10 (hsub hu))).2.2.1,
      fun u hu => (hxf u (hAddIdentity_10 (hsub hu))).2.2.2.1,
      fun e u hu => (hxf u (hAddIdentity_10 (hsub hu))).2.2.2.2.1 e,
      fun e u hu => (hxf u (hAddIdentity_10 (hsub hu))).2.2.2.2.2 e,
      fun u hu => hbound u (hsub hu), hlast⟩
  by_cases hz : ∀ s ∈ matrixInProof_121 S i k i' k', P.e s = 0
  · have hc := hclImpl Tn subringMvPolynomial singleInProof_6 hMaxIdentity_41 (mk subringMvPolynomial (subset_refl _) (Or.inl hz)) (cardLeUniv _ _ (by norm_num) _ _)
    have := hPowBound_151 subringMvPolynomial
    have : 0 ≤ |submoduleExt| * X ^ ε := by positivity
    linarith
  · have hF := hCF.resolve_left hz
    obtain ⟨hVolumeNeTop, hEncardEqIndex⟩ := hF X hX
    have hl := hclImpl Tn (subringMvPolynomial.filter (fun u => u.im ≤ (Tn : ℝ))) singleInProof_6 hMaxIdentity_41
      (mk _ (Finset.filter_subset _ _) (Or.inr fun u hu => (Finset.mem_filter.1 hu).2))
      (cardLeUniv _ _ (by norm_num) _ _)
    have hFilterInclusion : ((subringMvPolynomial.filter (fun u => ¬ u.im ≤ (Tn : ℝ)) : Finset ℂ) : Set ℂ) ⊆
        {u | u ∈ matrixDet_19 P i k i' k' X ∧ submoduleExt * X < u.im} := by
      intro u hu
      have hu' := Finset.mem_filter.1 (Finset.mem_coe.1 hu)
      refine ⟨hAddIdentity_10 hu'.1, ?_⟩
      have h1 : submoduleExt * X ≤ (|submoduleExt| + 1) * X := by nlinarith [le_abs_self submoduleExt]
      push Not at hu'
      linarith [hu'.2]
    have hh : ((subringMvPolynomial.filter (fun u => ¬ u.im ≤ (Tn : ℝ))).card : ℝ) ≤ submoduleExt := by
      have := Set.ncard_le_ncard hFilterInclusion hVolumeNeTop
      rw [Set.ncard_coe_finset] at this
      exact le_trans (by exact_mod_cast this) hEncardEqIndex
    have hu : subringMvPolynomial ⊆ subringMvPolynomial.filter (fun u => u.im ≤ (Tn : ℝ)) ∪ subringMvPolynomial.filter (fun u => ¬ u.im ≤ (Tn : ℝ)) := by
      intro u hu
      by_cases h : u.im ≤ (Tn : ℝ)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hu, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hu, h⟩)
    have hcu := (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
    have hCardLeFilter : (subringMvPolynomial.card : ℝ) ≤ ((subringMvPolynomial.filter (fun u => u.im ≤ (Tn : ℝ))).card : ℝ) +
        ((subringMvPolynomial.filter (fun u => ¬ u.im ≤ (Tn : ℝ))).card : ℝ) := by exact_mod_cast hcu
    have := hPowBound_151 subringMvPolynomial
    have := le_abs_self submoduleExt
    linarith

end

end JInvariantUnlikelyIntersections.H.AntidiagonalTupleDegreeOfTheory

namespace JInvariantUnlikelyIntersections.H

theorem hdInProof_2 : IndepMatrixCondition := by
  intro n P S i k i' k' v1 v2 hc hI hV1Membership hv1 hV1Distinct_2 hV1Distinct hV2Membership hv2Impl ε hε
  exact AntidiagonalTupleDegreeOfTheory.rangeEqIdeal ⟨hc, hI, hV1Membership, hv1, hV1Distinct_2, hV1Distinct, hV2Membership, hv2Impl⟩ ε hε

end JInvariantUnlikelyIntersections.H
