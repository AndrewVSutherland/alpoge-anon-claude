import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight
import P.EllipticTranscendence.IsogenyEstimates.Subfield

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.G.AbsLogHeightAbsMulHeightTheory_4

open Height MvPolynomial AdmissibleAbsValues

noncomputable section

variable {K : Type*} [Field K]

def optionEquivLeftEqZero (a b : ℕ) (c : K) : MvPolynomial (Fin 2) K :=
  monomial (Finsupp.single 0 a + Finsupp.single 1 b) c

theorem isHomogeneousInProof_93 (a b : ℕ) (c : K) : (optionEquivLeftEqZero a b c).IsHomogeneous (a + b) :=
  isHomogeneous_monomial c (by simp)

theorem evalIdentity_214 (a b : ℕ) (c : K) (x : Fin 2 → K) :
    eval x (optionEquivLeftEqZero a b c) = c * x 0 ^ a * x 1 ^ b := by
  rw [optionEquivLeftEqZero, eval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp [mul_assoc]

theorem addMonoidAlgebraEqSupport (v : AbsoluteValue K ℝ) (p : MvPolynomial (Fin 2) K) :
    (AddMonoidAlgebra.coeff p).sum (fun _ c => v c) = ∑ s ∈ p.support, v (p.coeff s) := rfl

theorem supportBound_22 (v : AbsoluteValue K ℝ) (p q : MvPolynomial (Fin 2) K) :
    ∑ s ∈ (p + q).support, v ((p + q).coeff s) ≤
      ∑ s ∈ p.support, v (p.coeff s) + ∑ s ∈ q.support, v (q.coeff s) := by
  classical
  have h1 : ∑ s ∈ (p + q).support, v ((p + q).coeff s) =
      ∑ s ∈ p.support ∪ q.support, v ((p + q).coeff s) :=
    Finset.sum_subset support_add (fun s _ hs => by rw [notMem_support_iff.mp hs, map_zero])
  have h2 : ∑ s ∈ p.support, v (p.coeff s) = ∑ s ∈ p.support ∪ q.support, v (p.coeff s) :=
    Finset.sum_subset Finset.subset_union_left
      (fun s _ hs => by rw [notMem_support_iff.mp hs, map_zero])
  have h3 : ∑ s ∈ q.support, v (q.coeff s) = ∑ s ∈ p.support ∪ q.support, v (q.coeff s) :=
    Finset.sum_subset Finset.subset_union_right
      (fun s _ hs => by rw [notMem_support_iff.mp hs, map_zero])
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun s _ => by rw [MvPolynomial.coeff_add]; exact v.add_le _ _

theorem supportBound_20 (v : AbsoluteValue K ℝ) (a b : ℕ) (c : K) :
    ∑ s ∈ (optionEquivLeftEqZero a b c).support, v ((optionEquivLeftEqZero a b c).coeff s) ≤ v c := by
  classical
  calc ∑ s ∈ (optionEquivLeftEqZero a b c).support, v ((optionEquivLeftEqZero a b c).coeff s)
      ≤ ∑ s ∈ {Finsupp.single 0 a + Finsupp.single 1 b}, v ((optionEquivLeftEqZero a b c).coeff s) :=
        Finset.sum_le_sum_of_subset_of_nonneg (support_monomial_subset) (fun _ _ _ => v.nonneg _)
    _ = v c := by rw [Finset.sum_singleton, optionEquivLeftEqZero, coeff_monomial, if_pos rfl]

theorem coeffBound_33 (v : AbsoluteValue K ℝ) (a b : ℕ) (c : K) (s : Fin 2 →₀ ℕ) :
    v ((optionEquivLeftEqZero a b c).coeff s) ≤ v c := by
  classical
  rw [optionEquivLeftEqZero, coeff_monomial]
  split_ifs
  · exact le_rfl
  · rw [map_zero]; exact v.nonneg _

def subgroupEquiv_4 : MvPolynomial (Fin 2) K :=
  optionEquivLeftEqZero 6 0 (256 : K) + optionEquivLeftEqZero 5 1 (-768) + optionEquivLeftEqZero 4 2 1536 + optionEquivLeftEqZero 3 3 (-1792) + optionEquivLeftEqZero 2 4 1536 +
    optionEquivLeftEqZero 1 5 (-768) + optionEquivLeftEqZero 0 6 256

def colIdentityMemValuationSubring : MvPolynomial (Fin 2) K :=
  optionEquivLeftEqZero 4 2 (1 : K) + optionEquivLeftEqZero 3 3 (-2) + optionEquivLeftEqZero 2 4 1

def pp : Fin 2 → MvPolynomial (Fin 2) K := ![subgroupEquiv_4, colIdentityMemValuationSubring]

theorem isHomogeneousFinCases : ∀ i, (pp (K := K) i).IsHomogeneous 6 := by
  intro i
  fin_cases i
  · simp only [pp, Fin.zero_eta, Matrix.cons_val_zero, subgroupEquiv_4]
    exact (((((((isHomogeneousInProof_93 6 0 _).add (isHomogeneousInProof_93 5 1 _)).add (isHomogeneousInProof_93 4 2 _)).add
      (isHomogeneousInProof_93 3 3 _)).add (isHomogeneousInProof_93 2 4 _)).add (isHomogeneousInProof_93 1 5 _)).add (isHomogeneousInProof_93 0 6 _))
  · simp only [pp, Fin.mk_one, Matrix.cons_val_one, colIdentityMemValuationSubring]
    exact ((isHomogeneousInProof_93 4 2 _).add (isHomogeneousInProof_93 3 3 _)).add (isHomogeneousInProof_93 2 4 _)

theorem supportLeAdd_2 (v : AbsoluteValue K ℝ) {p q : MvPolynomial (Fin 2) K} {A B : ℝ}
    (hp : ∑ s ∈ p.support, v (p.coeff s) ≤ A) (hq : ∑ s ∈ q.support, v (q.coeff s) ≤ B) :
    ∑ s ∈ (p + q).support, v ((p + q).coeff s) ≤ A + B :=
  (supportBound_22 v p q).trans (add_le_add hp hq)

theorem supportLeN (v : AbsoluteValue K ℝ) (a b n : ℕ) :
    ∑ s ∈ (optionEquivLeftEqZero a b (n : K)).support, v ((optionEquivLeftEqZero a b (n : K)).coeff s) ≤ n :=
  (supportBound_20 v a b _).trans (v.apply_nat_le_self n)

theorem supportLeN_2 (v : AbsoluteValue K ℝ) (a b n : ℕ) :
    ∑ s ∈ (optionEquivLeftEqZero a b (-(n : K))).support, v ((optionEquivLeftEqZero a b (-(n : K))).coeff s) ≤ n :=
  (supportBound_20 v a b _).trans (by rw [map_neg_eq_map]; exact v.apply_nat_le_self n)

theorem subgroupEquivEqAdd : (subgroupEquiv_4 : MvPolynomial (Fin 2) K) =
    optionEquivLeftEqZero 6 0 ((256 : ℕ) : K) + optionEquivLeftEqZero 5 1 (-((768 : ℕ) : K)) + optionEquivLeftEqZero 4 2 ((1536 : ℕ) : K) +
      optionEquivLeftEqZero 3 3 (-((1792 : ℕ) : K)) + optionEquivLeftEqZero 2 4 ((1536 : ℕ) : K) + optionEquivLeftEqZero 1 5 (-((768 : ℕ) : K)) +
      optionEquivLeftEqZero 0 6 ((256 : ℕ) : K) := by
  simp only [subgroupEquiv_4, Nat.cast_ofNat]

theorem mvPolynomialEqAdd_6 : (colIdentityMemValuationSubring : MvPolynomial (Fin 2) K) =
    optionEquivLeftEqZero 4 2 ((1 : ℕ) : K) + optionEquivLeftEqZero 3 3 (-((2 : ℕ) : K)) + optionEquivLeftEqZero 2 4 ((1 : ℕ) : K) := by
  simp only [colIdentityMemValuationSubring, Nat.cast_ofNat, Nat.cast_one]

theorem sumMembership_79 (v : AbsoluteValue K ℝ) (j : Fin 2) :
    ∑ s ∈ (pp (K := K) j).support, v ((pp j).coeff s) ≤ 6912 := by
  fin_cases j
  · show ∑ s ∈ (subgroupEquiv_4 : MvPolynomial (Fin 2) K).support, v (subgroupEquiv_4.coeff s) ≤ 6912
    rw [subgroupEquivEqAdd]
    have := supportLeAdd_2 v (supportLeAdd_2 v (supportLeAdd_2 v (supportLeAdd_2 v (supportLeAdd_2 v (supportLeAdd_2 v
      (supportLeN v 6 0 256) (supportLeN_2 v 5 1 768)) (supportLeN v 4 2 1536))
      (supportLeN_2 v 3 3 1792)) (supportLeN v 2 4 1536)) (supportLeN_2 v 1 5 768))
      (supportLeN v 0 6 256)
    refine this.trans (le_of_eq ?_)
    norm_num
  · show ∑ s ∈ (colIdentityMemValuationSubring : MvPolynomial (Fin 2) K).support, v (colIdentityMemValuationSubring.coeff s) ≤ 6912
    rw [mvPolynomialEqAdd_6]
    have := supportLeAdd_2 v (supportLeAdd_2 v (supportLeN v 4 2 1) (supportLeN_2 v 3 3 2))
      (supportLeN v 2 4 1)
    refine this.trans ?_
    norm_num

theorem coeffLeOne {v : AbsoluteValue K ℝ} (hvImpl : IsNonarchimedean v) {p q : MvPolynomial (Fin 2) K}
    (hp : ∀ s, v (p.coeff s) ≤ 1) (hq : ∀ s, v (q.coeff s) ≤ 1) :
    ∀ s, v ((p + q).coeff s) ≤ 1 :=
  fun s => by rw [MvPolynomial.coeff_add]; exact (hvImpl _ _).trans (max_le (hp s) (hq s))

theorem coeffLeOne_20 {v : AbsoluteValue K ℝ} (hvImpl : IsNonarchimedean v) (a b n : ℕ) :
    ∀ s, v ((optionEquivLeftEqZero a b (n : K)).coeff s) ≤ 1 :=
  fun s => (coeffBound_33 v a b _ s).trans (hvImpl.apply_natCast_le_one (by simp) (by simp))

theorem coeffLeOne_14 {v : AbsoluteValue K ℝ} (hvImpl : IsNonarchimedean v) (a b n : ℕ) :
    ∀ s, v ((optionEquivLeftEqZero a b (-(n : K))).coeff s) ≤ 1 :=
  fun s => (coeffBound_33 v a b _ s).trans (by rw [map_neg_eq_map]; exact hvImpl.apply_natCast_le_one (by simp) (by simp))

theorem coeffFinCases {v : AbsoluteValue K ℝ} (hvImpl : IsNonarchimedean v) (j : Fin 2) :
    ∀ s, v ((pp (K := K) j).coeff s) ≤ 1 := by
  fin_cases j
  · show ∀ s, v ((subgroupEquiv_4 : MvPolynomial (Fin 2) K).coeff s) ≤ 1
    rw [subgroupEquivEqAdd]
    exact coeffLeOne hvImpl (coeffLeOne hvImpl (coeffLeOne hvImpl (coeffLeOne hvImpl (coeffLeOne hvImpl (coeffLeOne hvImpl
      (coeffLeOne_20 hvImpl 6 0 256) (coeffLeOne_14 hvImpl 5 1 768)) (coeffLeOne_20 hvImpl 4 2 1536))
      (coeffLeOne_14 hvImpl 3 3 1792)) (coeffLeOne_20 hvImpl 2 4 1536)) (coeffLeOne_14 hvImpl 1 5 768)) (coeffLeOne_20 hvImpl 0 6 256)
  · show ∀ s, v ((colIdentityMemValuationSubring : MvPolynomial (Fin 2) K).coeff s) ≤ 1
    rw [mvPolynomialEqAdd_6]
    exact coeffLeOne hvImpl (coeffLeOne hvImpl (coeffLeOne_20 hvImpl 4 2 1) (coeffLeOne_14 hvImpl 3 3 2)) (coeffLeOne_20 hvImpl 2 4 1)

theorem sqrtLeExp (L : Type*) [Field L] [NumberField L] :
    mulHeightBound (pp (K := L)) ≤ 6912 ^ totalWeight L := by
  rw [mulHeightBound_eq]
  have hn : ∏ᶠ v : nonarchAbsVal (K := L),
      ⨆ j, max (⨆ s : (pp (K := L) j).support, v.val ((pp j).coeff s)) 1 = 1 := by
    refine (finprod_congr (g := fun _ => (1 : ℝ)) fun v => ?_).trans finprod_one
    have hvImpl := isNonarchimedean _ v.prop
    exact le_antisymm (ciSup_le fun j => max_le (Real.iSup_le (fun s => coeffFinCases hvImpl j s) zero_le_one)
      le_rfl) (Finite.le_ciSup_of_le 0 (le_max_right _ _))
  rw [hn, mul_one]
  calc (archAbsVal.map fun v ↦ ⨆ j, (AddMonoidAlgebra.coeff (pp (K := L) j)).sum
        (fun _ c ↦ v c)).prod
      ≤ (archAbsVal.map fun _ ↦ (6912 : ℝ)).prod :=
        Multiset.prod_map_le_prod_map₀ _ _
          (fun v _ => Real.iSup_nonneg fun j => by
            rw [addMonoidAlgebraEqSupport]; exact Finset.sum_nonneg fun _ _ => v.nonneg _)
          (fun v _ => ciSup_le fun j => by rw [addMonoidAlgebraEqSupport]; exact sumMembership_79 v j)
    _ = 6912 ^ totalWeight L := by simp [totalWeight]

theorem evalEqPow_3 (g : K) :
    (fun j => eval ![g, 1] (pp j)) = ![256 * (g ^ 2 - g + 1) ^ 3, g ^ 2 * (g - 1) ^ 2] := by
  funext j
  fin_cases j
  · simp [pp, subgroupEquiv_4, evalIdentity_214]; ring
  · simp [pp, colIdentityMemValuationSubring, evalIdentity_214]; ring

theorem logHeightLeFinrank_59 (L : Type*) [Field L] [NumberField L] (g : L) :
    logHeight₁ (256 * (g ^ 2 - g + 1) ^ 3 / (g ^ 2 * (g - 1) ^ 2)) ≤
      (Module.finrank ℚ L : ℝ) * Real.log 6912 + 6 * logHeight₁ g := by
  have h := logHeight_eval_le (isHomogeneousFinCases (K := L)) ![g, 1]
  rw [evalEqPow_3, ← logHeight₁_div_eq_logHeight, ← logHeight₁_eq_logHeight] at h
  have hm : max (mulHeightBound (pp (K := L))) 1 ≤ 6912 ^ totalWeight L :=
    max_le (sqrtLeExp L) (one_le_pow₀ (by norm_num))
  have hb : Real.log (max (mulHeightBound (pp (K := L))) 1) ≤
      (Module.finrank ℚ L : ℝ) * Real.log 6912 := by
    calc Real.log (max (mulHeightBound (pp (K := L))) 1) ≤ Real.log (6912 ^ totalWeight L) :=
          Real.log_le_log (by positivity) hm
      _ = _ := by rw [Real.log_pow, NumberField.totalWeight_eq_finrank]
  push_cast at h
  linarith

theorem affineHeightBound_13 (L : Type) [Field L] [NumberField L] (g : L) :
    affineHeightImpl (256 * (g ^ 2 - g + 1) ^ 3 / (g ^ 2 * (g - 1) ^ 2)) ≤ 6 * affineHeightImpl g + Real.log 6912 := by
  have h := logHeightLeFinrank_59 L g
  rw [coreInProof_45 L, coreInProof_45 L] at h
  have hd : (0 : ℝ) < Module.finrank ℚ L := by
    have := Module.finrank_pos (R := ℚ) (M := L); exact_mod_cast this
  refine le_of_mul_le_mul_left ?_ hd
  linarith

end

end IsogenyEstimates.G.AbsLogHeightAbsMulHeightTheory_4


namespace IsogenyEstimates.G

open NumberField IntermediateField

theorem isIntegralFiniteDimensional : subfieldInProof_13 := by
  intro F _ _ t ht0Impl ht1Impl
  by_cases hi : IsIntegral ℚ t
  · have : FiniteDimensional ℚ ℚ⟮t⟯ := adjoin.finiteDimensional hi
    have : NumberField ℚ⟮t⟯ := {}
    have hg : algebraMap ℚ⟮t⟯ F (AdjoinSimple.gen ℚ t) = t := AdjoinSimple.algebraMap_gen ℚ t
    have key := AbsLogHeightAbsMulHeightTheory_4.affineHeightBound_13 ℚ⟮t⟯ (AdjoinSimple.gen ℚ t)
    have e1 := coreInProof_30 ℚ⟮t⟯ F (algebraMap ℚ⟮t⟯ F)
      (256 * (AdjoinSimple.gen ℚ t ^ 2 - AdjoinSimple.gen ℚ t + 1) ^ 3 /
        (AdjoinSimple.gen ℚ t ^ 2 * (AdjoinSimple.gen ℚ t - 1) ^ 2))
    have e2 := coreInProof_30 ℚ⟮t⟯ F (algebraMap ℚ⟮t⟯ F) (AdjoinSimple.gen ℚ t)
    simp only [map_div₀, map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, hg] at e1 e2
    rw [e1, e2]
    exact key
  · have h0 : affineHeightImpl t = 0 := by
      show absLogHeight₁ t = 0
      unfold absLogHeight₁ absMulHeight₁
      rw [dif_neg hi, Real.log_one]
    rw [h0, mul_zero, zero_add]
    set j := 256 * (t ^ 2 - t + 1) ^ 3 / (t ^ 2 * (t - 1) ^ 2) with hJInvEqPow
    by_cases hj : IsIntegral ℚ j
    · exfalso
      apply hi
      have : FiniteDimensional ℚ ℚ⟮j⟯ := adjoin.finiteDimensional hj
      have : Algebra.IsAlgebraic ℚ ℚ⟮j⟯ := Algebra.IsAlgebraic.of_finite ℚ ℚ⟮j⟯
      have hden : t ^ 2 * (t - 1) ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ ht0Impl) (pow_ne_zero _ (sub_ne_zero.mpr ht1Impl))
      have hrel : j * (t ^ 2 * (t - 1) ^ 2) = 256 * (t ^ 2 - t + 1) ^ 3 := by
        rw [hJInvEqPow]; exact div_mul_cancel₀ _ hden
      have halg : IsAlgebraic ℚ⟮j⟯ t := by
        refine ⟨Polynomial.C 256 * (Polynomial.X ^ 2 - Polynomial.X + 1) ^ 3 -
          Polynomial.C (AdjoinSimple.gen ℚ j) * (Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2), ?_, ?_⟩
        · intro h
          have h' := congrArg (Polynomial.eval 0) h
          norm_num at h'
        · simp only [map_sub, map_mul, map_pow, map_add, map_one, Polynomial.aeval_C,
            Polynomial.aeval_X, AdjoinSimple.algebraMap_gen, map_ofNat]
          linear_combination -hrel
      exact (halg.restrictScalars ℚ).isIntegral
    · show absLogHeight₁ j ≤ Real.log 6912
      unfold absLogHeight₁ absMulHeight₁
      rw [dif_neg hj, Real.log_one]
      exact Real.log_nonneg (by norm_num)

end IsogenyEstimates.G
