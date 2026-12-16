import P.NumberFieldHouses.IdealNormBounds.BoundedDegree

noncomputable section
namespace Arithmetic.F
open NumberField UniqueFactorizationMonoid
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex idealInclusion pNeNatDegree)

namespace ProdMultisetCountCountPosTheory

theorem idealInclusionIdentity_17 {r v : ℕ} (hvImpl : 0 < v) (h : v ≤ r ^ 2) : ex r (idealInclusion r v) = v ∧
    pNeNatDegree r v = 1 := by
  have : (⟨v, Nat.lt_succ_of_le h⟩ : Fin (r ^ 2 + 1)) ≠ 0 := fun e => hvImpl.ne' (congrArg Fin.val e)
  simp only [ex, idealInclusion, pNeNatDegree, h, ↓reduceDIte, ↓reduceIte, this, and_self]

theorem idealInclusionIdentity_14 {r v : ℕ} (h : r ^ 2 < v) : ex r (idealInclusion r v) = r ∧ pNeNatDegree r v = v / r := by
  simp only [ex, idealInclusion, pNeNatDegree, h.not_ge, ↓reduceDIte, ↓reduceIte, and_self]

theorem idealInclusionLeV {r v : ℕ} (hvImpl : 0 < v) : ex r (idealInclusion r v) * pNeNatDegree r v ≤ v := by
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(idealInclusionIdentity_17 hvImpl h).2, (idealInclusionIdentity_17 hvImpl h).1, mul_one]
  · rw [(idealInclusionIdentity_14 h).2, (idealInclusionIdentity_14 h).1]
    exact Nat.mul_div_le v r

theorem mulLeIdealInclusion {r : ℕ} (hr : 1 ≤ r) {v : ℕ} (hvImpl : 0 < v) :
    (v : ℝ) - 1 - 2 / r * v ≤ ((ex r (idealInclusion r v) : ℝ) - 1) * pNeNatDegree r v := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(idealInclusionIdentity_17 hvImpl h).2, (idealInclusionIdentity_17 hvImpl h).1, Nat.cast_one, mul_one]
    exact sub_le_self _ (by positivity)
  · rw [(idealInclusionIdentity_14 h).2, (idealInclusionIdentity_14 h).1]
    have h₁ : (v : ℝ) ≤ r * (v / r : ℕ) + r := by exact_mod_cast (Nat.lt_mul_div_succ v hr).le
    have h₂ : ((v / r : ℕ) : ℝ) ≤ v / r := Nat.cast_div_le
    have h₃ : (r : ℝ) ≤ v / r := by
      rw [le_div_iff₀ hr', ← sq]
      exact_mod_cast h.le
    have h₄ : 2 / (r : ℝ) * v = 2 * (v / r) := by ring
    linarith

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Ideal (𝓞 F))]

def idealInProof_22 (r : ℕ) (I : Ideal (𝓞 F)) (j : Fin (r ^ 2 + 1)) : Ideal (𝓞 F) :=
  ∏ P ∈ (normalizedFactors I).toFinset with idealInclusion r ((normalizedFactors I).count P) = j,
    P ^ pNeNatDegree r ((normalizedFactors I).count P)

theorem normalizedFactorsPos {I P : Ideal (𝓞 F)} (hP : P ∈ (normalizedFactors I).toFinset) :
    0 < (normalizedFactors I).count P :=
  Multiset.count_pos.2 (Multiset.mem_toFinset.1 hP)

theorem idealNeZero_2 {I P : Ideal (𝓞 F)} (hP : P ∈ (normalizedFactors I).toFinset) :
    (Ideal.absNorm P : ℝ) ≠ 0 := by
  have h0 : P ≠ ⊥ := (prime_of_normalized_factor P (Multiset.mem_toFinset.1 hP)).ne_zero
  exact Nat.cast_ne_zero.2 fun e => h0 (Ideal.absNorm_eq_zero_iff.1 e)

theorem logIdentity_74 (t : Finset (Ideal (𝓞 F))) (e : Ideal (𝓞 F) → ℕ)
    (ht : ∀ P ∈ t, (Ideal.absNorm P : ℝ) ≠ 0) :
    Real.log (Ideal.absNorm (∏ P ∈ t, P ^ e P) : ℝ) =
      ∑ P ∈ t, (e P : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
  rw [map_prod, Nat.cast_prod, Real.log_prod fun P hP => ?_]
  · refine Finset.sum_congr rfl fun P _ => ?_
    rw [map_pow, Nat.cast_pow, Real.log_pow]
  · rw [map_pow, Nat.cast_pow]
    exact pow_ne_zero _ (ht P hP)

theorem normalizedFactorsEqI {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    ∏ P ∈ (normalizedFactors I).toFinset, P ^ (normalizedFactors I).count P = I := by
  rw [← Finset.prod_multiset_count]
  exact associated_iff_eq.1 (prod_normalizedFactors hI)

theorem idealEqNormalizedFactors (r : ℕ) (I : Ideal (𝓞 F)) :
    ∏ j, idealInProof_22 r I j ^ ex r j = ∏ P ∈ (normalizedFactors I).toFinset,
      P ^ (ex r (idealInclusion r ((normalizedFactors I).count P)) * pNeNatDegree r
          ((normalizedFactors I).count P)) := by
  rw [← Finset.prod_fiberwise (normalizedFactors I).toFinset
    (fun P => idealInclusion r ((normalizedFactors I).count P))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [idealInProof_22, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun P hP => ?_
  rw [(Finset.mem_filter.1 hP).2, ← pow_mul, mul_comm]

theorem logEqNormalizedFactors (r : ℕ) (I : Ideal (𝓞 F)) (j : Fin (r ^ 2 + 1)) :
    Real.log (Ideal.absNorm (idealInProof_22 r I j) : ℝ) =
      ∑ P ∈ (normalizedFactors I).toFinset with idealInclusion r ((normalizedFactors I).count P) = j,
        (pNeNatDegree r ((normalizedFactors I).count P) : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
  rw [idealInProof_22]
  exact logIdentity_74 _ _ fun P hP => idealNeZero_2 (Finset.mem_filter.1 hP).1

end ProdMultisetCountCountPosTheory

open ProdMultisetCountCountPosTheory in
theorem group_ideal_powers_with_radical_bound : PairwiseCoprimeCondition := by
  intro F _ _ r hr I hI
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr
  refine ⟨idealInProof_22 r I, ?_, ?_⟩
  · rw [idealEqNormalizedFactors]
    conv_rhs => rw [← normalizedFactorsEqI hI]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun P hP => pow_dvd_pow _ (idealInclusionLeV (normalizedFactorsPos hP))
  · have hLogEqArithmetic : Real.log (Ideal.absNorm I : ℝ) = ∑ P ∈ (normalizedFactors I).toFinset,
        ((normalizedFactors I).count P : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
      conv_lhs => rw [← normalizedFactorsEqI hI]
      exact logIdentity_74 _ _ fun P hP => idealNeZero_2 hP
    have hR : ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (idealInProof_22 r I j) : ℝ) =
        ∑ P ∈ (normalizedFactors I).toFinset,
            ((ex r (idealInclusion r ((normalizedFactors I).count P)) : ℝ) - 1) *
          ((pNeNatDegree r ((normalizedFactors I).count P) : ℝ) * Real.log (Ideal.absNorm P : ℝ)) := by
      simp_rw [logEqNormalizedFactors, Finset.mul_sum]
      rw [← Finset.sum_fiberwise (normalizedFactors I).toFinset
        (fun P => idealInclusion r ((normalizedFactors I).count P))]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun P hP => ?_
      rw [(Finset.mem_filter.1 hP).2]
    rw [hR, hLogEqArithmetic, uniqueFactorizationMonoidInProof, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun P hP => ?_
    have h1 := mulLeIdealInclusion hr1 (normalizedFactorsPos hP)
    have h2 : 0 ≤ Real.log (Ideal.absNorm P : ℝ) := Real.log_natCast_nonneg _
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    calc (1 - 2 / (r : ℝ)) * (((normalizedFactors I).count P : ℝ) * Real.log
          (Ideal.absNorm P : ℝ)) -
          Real.log (Ideal.absNorm P : ℝ)
        = (((normalizedFactors I).count P : ℝ) - 1 - 2 / r * ((normalizedFactors I).count P : ℝ)) *
            Real.log (Ideal.absNorm P : ℝ) := by ring
      _ ≤ _ := h3
      _ = _ := by ring

end Arithmetic.F
