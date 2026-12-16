module
public import P.DiophantineApplications.AbcStatementSettings.Pair
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights.PairRegularCondition
open AbcStatement MvPolynomial Arithmetic.V.EffectiveForm

def equivRefl_3 (M : ℕ) : Fin 2 × Fin (M + 1) × Fin (M + 1) ≃ Fin (2 * (M + 1) ^ 2) :=
  ((Equiv.refl (Fin 2)).prodCongr finProdFinEquiv).trans
    (finProdFinEquiv.trans (finCongr (by ring)))

def equivRefl_5 (P : Pair) (l : Fin (2 * (P.M + 1) ^ 2)) : P.K :=
  ((((equivRefl_3 P.M).symm l).1 : ℕ) : P.K) +
    P.x ((equivRefl_3 P.M).symm l).2.2 / P.x ((equivRefl_3 P.M).symm l).2.1

private theorem supportBound_3 {σ : Type} (p q : MvPolynomial σ ℤ) :
    ∑ a ∈ (p + q).support, ((p + q).coeff a).natAbs ≤
      ∑ a ∈ p.support, (p.coeff a).natAbs + ∑ a ∈ q.support, (q.coeff a).natAbs := by
  classical
  calc ∑ a ∈ (p + q).support, ((p + q).coeff a).natAbs
      ≤ ∑ a ∈ p.support ∪ q.support, ((p + q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ ∑ a ∈ p.support ∪ q.support, ((p.coeff a).natAbs + (q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (p.coeff a) (q.coeff a)
    _ = ∑ a ∈ p.support, (p.coeff a).natAbs + ∑ a ∈ q.support, (q.coeff a).natAbs := by
        rw [Finset.sum_add_distrib,
          ← Finset.sum_subset Finset.subset_union_left fun a _ h => by
            rw [notMem_support_iff.mp h, Int.natAbs_zero],
          ← Finset.sum_subset Finset.subset_union_right fun a _ h => by
            rw [notMem_support_iff.mp h, Int.natAbs_zero]]

private theorem mvPolynomialEqOne_6 {σ : Type} (i : σ) :
    ∑ a ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff a).natAbs = 1 := by
  simp [support_X]

private theorem boundedDegreeMvPolynomial {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i : σ) :
    Bounded g (X i : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_X]; exact hg, by rw [mvPolynomialEqOne_6]; exact Nat.one_le_two_pow⟩

private theorem boundedDegreeMvPolynomial_98 {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i j : σ) :
    Bounded g (X i + X j : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_add _ _).trans ?_, (supportBound_3 _ _).trans ?_⟩
  · rw [totalDegree_X, totalDegree_X, max_self]; exact hg
  · rw [mvPolynomialEqOne_6, mvPolynomialEqOne_6]
    calc 1 + 1 = 2 ^ 1 := rfl
      _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg

theorem equivReflIdentity_6 (P : Pair) (b i : Fin (P.M + 1)) :
    equivRefl_5 P (equivRefl_3 P.M (0, b, i)) = P.x i / P.x b := by
  simp [equivRefl_5]

theorem equivReflEqAdd (P : Pair) (b i : Fin (P.M + 1)) :
    equivRefl_5 P (equivRefl_3 P.M (1, b, i)) = 1 + P.x i / P.x b := by
  simp [equivRefl_5]

theorem quotOfSizeEquivRefl (P : Pair) (l : Fin (2 * (P.M + 1) ^ 2)) :
    QuotOfSize (2 * (P.M + 1) ^ 2) P.x (equivRefl_5 P l) := by
  have hg : 1 ≤ 2 * (P.M + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  obtain ⟨⟨e, b, i⟩, rfl⟩ := (equivRefl_3 P.M).surjective l
  have hb : aeval P.x (X b : MvPolynomial (Fin (P.M + 1)) ℤ) ≠ 0 := by rw [aeval_X]; exact P.x_ne b
  rcases (by fin_cases e <;> simp : e = 0 ∨ e = 1) with rfl | rfl
  · refine ⟨X i, X b, boundedDegreeMvPolynomial hg i, boundedDegreeMvPolynomial hg b, hb, ?_⟩
    rw [equivReflIdentity_6, aeval_X, aeval_X, mul_div_cancel₀ _ (P.x_ne b)]
  · refine ⟨X b + X i, X b, boundedDegreeMvPolynomial_98 hg b i, boundedDegreeMvPolynomial hg b, hb, ?_⟩
    rw [equivReflEqAdd, map_add, aeval_X, aeval_X, mul_add, mul_one, mul_div_cancel₀ _ (P.x_ne b)]

end Arithmetic.ExplicitHeights.PairRegularCondition
