module
public import P.NumberFieldHouses.CandidateOrderBounds.MaxCandidateOrder

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.BinaryForms
open ArithmeticProofFramework MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex)

namespace PrimeCharPCondition_16

variable {R : Type} [CommRing R]

theorem renameIdentity_19 (r : ℕ) (G : MvPolynomial (Fin 2) R) :
    mvPolynomialIteratedPreimage R r G = rename ![IhCases.polynomialMvPolynomial_4, IhCases.valuationEqSubring] G := by
  rw [mvPolynomialIteratedPreimage, rename_eq_aeval]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem totalDegreeLeQ_3 {q : ℕ} (r : ℕ) {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q) :
    (mvPolynomialIteratedPreimage R r G).totalDegree ≤ q := by
  rw [renameIdentity_19]
  exact (totalDegree_rename_le _ G).trans hG.totalDegree_le

theorem logBound_66 {r : ℕ} (hr : 2 ≤ r) : ∑ j, ex r j ≤ r ^ 4 := by
  rw [Fin.sum_univ_succ]
  have h0 : ex r 0 = r := by simp [ex]
  have hs : ∀ i : Fin (r ^ 2), ex r i.succ = (i : ℕ) + 1 := fun i => by
    simp [ex, Fin.succ_ne_zero]
  simp only [h0, hs]
  have hshift := Finset.sum_range_succ' (fun i => i) (r ^ 2)
  rw [add_zero] at hshift
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) (r ^ 2), ← hshift]
  have hg := Finset.sum_range_id_mul_two (r ^ 2 + 1)
  simp only [Nat.add_sub_cancel] at hg
  have h4 : 4 * r ^ 2 ≤ r ^ 4 := by
    have : 4 ≤ r ^ 2 := by nlinarith
    nlinarith
  have h2 : 2 * r ≤ r ^ 2 := by nlinarith
  nlinarith

theorem isHomogeneousInProof_67 (r : ℕ) : (mvPolynomialInProof_227 R r).IsHomogeneous (∑ j, ex r j) :=
  IsHomogeneous.prod _ _ _ fun _ _ => isHomogeneous_X_pow _ _

theorem isHomogeneousInProof_80 (r : ℕ) : (mvPolynomialInProof_93 R r).IsHomogeneous (∑ j, (ex r j - 1)) :=
  IsHomogeneous.prod _ _ _ fun _ _ => isHomogeneous_X_pow _ _

theorem mvPolynomialBound_6 {σ : Type} (x y : σ) : (X x * X y : MvPolynomial σ R).totalDegree ≤ 2 :=
  ((isHomogeneous_X R x).mul (isHomogeneous_X R y)).totalDegree_le

end PrimeCharPCondition_16

open PrimeCharPCondition_16 in
theorem systemInProof : PrimeCharPCondition_16 := by
  intro R _ q r K' G s₀ n₀ M hr hG i
  have hF := totalDegreeLeQ_3 r hG
  have hS := logBound_66 hr
  have hS' : ∑ j, (ex r j - 1) ≤ r ^ 4 :=
    (Finset.sum_le_sum fun j _ => Nat.sub_le (ex r j) 1).trans hS
  have hr4 : r + 1 ≤ r ^ 4 + 1 := by
    have : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
    omega
  have h2 : 2 ≤ r ^ 4 := le_trans hr (Nat.le_self_pow (by norm_num) r)
  fin_cases i
  ·
    have hC : (C s₀ ^ r * mvPolynomialIteratedPreimage R r G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by
        rw [← C_pow, totalDegree_C]
        omega)
    have hB : (X IhCases.beta ^ r * X IhCases.sMemEval : MvPolynomial (IhCases r) R).totalDegree ≤ r + 1 :=
      ((isHomogeneous_X_pow IhCases.beta r).mul (isHomogeneous_X R IhCases.sMemEval)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  ·
    have hC : (C n₀ * mvPolynomialIteratedPreimage R r G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by
        rw [totalDegree_C]
        omega)
    have hP : (mvPolynomialInProof_227 R r * X IhCases.sumMemSubmodule_2).totalDegree ≤ ∑ j, ex r j + 1 :=
      ((isHomogeneousInProof_67 r).mul (isHomogeneous_X R IhCases.sumMemSubmodule_2)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  ·
    exact (totalDegree_sub_C_le _ _).trans ((mvPolynomialBound_6 _ _).trans (by omega))
  ·
    have hL : (X IhCases.lead : MvPolynomial (IhCases r) R).totalDegree ≤ 1 :=
      (isHomogeneous_X R IhCases.lead).totalDegree_le
    have hP : (X IhCases.polynomialMvPolynomial_4 ^ K' * mvPolynomialInProof_93 R r).totalDegree ≤ K' + ∑ j, (ex r j - 1) :=
      ((isHomogeneous_X_pow IhCases.polynomialMvPolynomial_4 K').mul (isHomogeneousInProof_80 r)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  ·
    refine (totalDegree_sub_C_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ ?_))
    · exact (mvPolynomialBound_6 _ _).trans (by omega)
    · exact (mvPolynomialBound_6 _ _).trans (by omega)

end Arithmetic.BinaryForms
