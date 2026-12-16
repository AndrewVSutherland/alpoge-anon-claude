module
public import P.Framework.PointHyperplaneModels.SL2Representations.ValueNonpos

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OnePointInftyTheory

variable {k : Type} [Field k]

theorem wronskianIdentity (f g : k[X]) (c : k) : wronskian f (g - C c * f) = wronskian f g := by
  simp only [wronskian, derivative_sub, derivative_C_mul]
  ring

theorem wronskianLeMul {f g : k[X]} (hW : wronskian f g ≠ 0) :
    (wronskian f g).natDegree + 2 ≤ 2 * maxNatDegree f g := by
  have hf := natDegreeBound_3 f g
  have hg := natDegreeBound_2 f g
  rcases hf.lt_or_eq with hlt | heq
  · have := natDegree_wronskian_lt_add hW
    omega
  have rEqZero : f ≠ 0 := by
    rintro rfl
    exact hW (wronskian_zero_left g)
  have hlc : f.coeff (maxNatDegree f g) ≠ 0 := by
    rw [← heq, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr rEqZero
  obtain ⟨c, hc⟩ : ∃ c, c * f.coeff (maxNatDegree f g) = g.coeff (maxNatDegree f g) := ⟨_, div_mul_cancel₀ _ hlc⟩
  have hh : (g - C c * f).natDegree ≤ maxNatDegree f g - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    obtain rfl | hn' : n = maxNatDegree f g ∨ maxNatDegree f g < n := by omega
    · rw [coeff_sub, coeff_C_mul, hc, sub_self]
    · rw [coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hg.trans_lt hn'),
        coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
  have hW' : wronskian f (g - C c * f) ≠ 0 := by rwa [wronskianIdentity]
  have := natDegree_wronskian_lt_add hW'
  rw [wronskianIdentity] at this
  omega

theorem vAddBound_4 {f g : k[X]} (hW : wronskian f g ≠ 0) (v : OnePoint k) :
    vAdd v (maxNatDegree f g) (elimVAdd v f g) ≤ vAdd v (2 * maxNatDegree f g - 2) (wronskian f g) + 1 := by
  induction v using OnePoint.rec with
  | infty =>
    rw [elimVAddEqF, vAddEqNatDegree, vAddEqNatDegree]
    have h1 := wronskianLeMul hW
    have h2 := natDegree_wronskian_lt_add hW
    have h3 := natDegreeBound_2 f g
    omega
  | coe c =>
    rw [elimVAddEqMul, vAddEqMultiplicity, vAddEqMultiplicity]
    have hdvd := pow_rootMultiplicity_dvd (g - C c * f) c
    have hd : (X - C c) ^ (rootMultiplicity c (g - C c * f) - 1) ∣ wronskian f g := by
      rw [← wronskianIdentity f g c, wronskian]
      exact dvd_sub (dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd hdvd) _)
        (dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.sub_le _ _)).trans hdvd) _)
    have := (le_rootMultiplicity_iff hW).mpr hd
    omega

theorem vAddLeCard {f g : k[X]} (hW : wronskian f g ≠ 0) (N : Finset (OnePoint k)) :
    ∑ v ∈ N, vAdd v (maxNatDegree f g) (elimVAdd v f g) + 2 ≤ 2 * maxNatDegree f g + N.card := by
  have hdegImpl := wronskianLeMul hW
  have hsum := vAddLeD hW (show (wronskian f g).natDegree ≤ 2 * maxNatDegree f g - 2 by omega) N
  have hle : ∑ v ∈ N, vAdd v (maxNatDegree f g) (elimVAdd v f g) ≤
      ∑ v ∈ N, (vAdd v (2 * maxNatDegree f g - 2) (wronskian f g) + 1) :=
    Finset.sum_le_sum fun v _ => vAddBound_4 hW v
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hle
  omega

theorem gEqMul_2 {f g : k[X]} (hD : maxNatDegree f g = 1) {N : Finset (OnePoint k)} (h3 : N.card = 3)
    (hfix : ∀ v ∈ N, vAdd v 1 (elimVAdd v f g) ≠ 0) : g = f * X := by
  have hf := natDegreeBound_3 f g
  have hg := natDegreeBound_2 f g
  rw [hD] at hf hg
  by_contra hNeInProof
  have hP : g - f * X ≠ 0 := sub_ne_zero.mpr hNeInProof
  have hfX : (f * X).natDegree ≤ f.natDegree + 1 :=
    natDegree_mul_le.trans (Nat.add_le_add_left natDegree_X_le _)
  have hPle : ∀ n, g.natDegree ≤ n → f.natDegree + 1 ≤ n → (g - f * X).natDegree ≤ n :=
    fun n h1 h2 => (natDegree_sub_le _ _).trans (max_le h1 (hfX.trans h2))
  have key : ∀ v ∈ N, 1 ≤ vAdd v 2 (g - f * X) := by
    intro v hvImpl
    have hv' := hfix v hvImpl
    induction v using OnePoint.rec with
    | infty =>
      rw [elimVAddEqF, vAddEqNatDegree] at hv'
      rw [vAddEqNatDegree]
      have := hPle 1 (by omega) (by omega)
      omega
    | coe c =>
      rw [elimVAddEqMul, vAddEqMultiplicity] at hv'
      rw [vAddEqMultiplicity]
      have hr := (rootMultiplicity_pos'.mp (Nat.pos_of_ne_zero hv')).2
      apply (rootMultiplicity_pos hP).mpr
      simp only [IsRoot, eval_sub, eval_mul, eval_C, eval_X] at hr ⊢
      linear_combination hr
  have hsum := vAddLeD hP (hPle 2 (by omega) (by omega)) N
  have hcard := Finset.card_nsmul_le_sum N _ 1 key
  rw [smul_eq_mul, mul_one] at hcard
  omega

end ArithmeticProofFramework.ResidueGeometry.OnePointInftyTheory
