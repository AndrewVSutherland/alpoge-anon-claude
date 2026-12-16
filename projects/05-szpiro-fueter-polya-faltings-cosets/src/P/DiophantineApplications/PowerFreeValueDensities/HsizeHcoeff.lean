module
public import P.DiophantineApplications.PowerFreeValueDensities.CorollariesUpdateConditionCondition3
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

noncomputable section

namespace Corollaries.PowerFreeValues

open Polynomial Finset

private def corollariesUpdateCondition_39 {n : ℕ} (e : ℕ) (s : Fin n →₀ ℕ) : ℕ :=
  ∑ i : Fin n, s i * (e + 1) ^ (i : ℕ)

private def mvPolynomialInProof_862 {n : ℕ} (e : ℕ) : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℤ[X] :=
  MvPolynomial.aeval fun i : Fin n => (X : ℤ[X]) ^ ((e + 1) ^ (i : ℕ))

private lemma powStrictBound_138 {n e : ℕ} {s : Fin n →₀ ℕ} (h : ∀ i, s i ≤ e) :
    corollariesUpdateCondition_39 e s < (e + 1) ^ n := by
  let f : Fin n → Fin (e + 1) := fun i => ⟨s i, Nat.lt_succ_of_le (h i)⟩
  have hf := (finFunctionFinEquiv f).isLt
  rw [finFunctionFinEquiv_apply] at hf
  exact hf

private lemma sEqT_9 {n e : ℕ} {s t : Fin n →₀ ℕ} (hs : ∀ i, s i ≤ e)
    (ht : ∀ i, t i ≤ e) (hst : corollariesUpdateCondition_39 e s = corollariesUpdateCondition_39 e t) : s = t := by
  let f : Fin n → Fin (e + 1) := fun i => ⟨s i, Nat.lt_succ_of_le (hs i)⟩
  let g : Fin n → Fin (e + 1) := fun i => ⟨t i, Nat.lt_succ_of_le (ht i)⟩
  have hfg : finFunctionFinEquiv f = finFunctionFinEquiv g := by
    apply Fin.ext
    rw [finFunctionFinEquiv_apply, finFunctionFinEquiv_apply]
    exact hst
  have := finFunctionFinEquiv.injective hfg
  ext i
  exact congrArg Fin.val (congrFun this i)

private lemma eBound_9 {n e : ℕ} {P : MvPolynomial (Fin n) ℤ}
    (hP : P.totalDegree ≤ e) {s : Fin n →₀ ℕ} (hs : s ∈ P.support) (i : Fin n) : s i ≤ e :=
  calc s i ≤ ∑ j, s j := Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) (mem_univ i)
    _ = s.sum fun _ m => m := (Finsupp.sum_fintype s (fun _ m => m) fun _ => rfl).symm
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hs
    _ ≤ e := hP

private lemma mvPolynomialEqPow_27 {n : ℕ} (e : ℕ) (s : Fin n →₀ ℕ) (c : ℤ) :
    mvPolynomialInProof_862 e (MvPolynomial.monomial s c) = C c * X ^ corollariesUpdateCondition_39 e s := by
  have hprodImpl : ∏ i : Fin n, ((X : ℤ[X]) ^ ((e + 1) ^ (i : ℕ))) ^ (s i) =
      X ^ corollariesUpdateCondition_39 e s := by
    rw [corollariesUpdateCondition_39, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_comm]
  rw [mvPolynomialInProof_862, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), hprodImpl, Polynomial.algebraMap_eq]

private lemma mvPolynomialEqSupport_23 {n : ℕ} (e : ℕ) (P : MvPolynomial (Fin n) ℤ) :
    mvPolynomialInProof_862 e P =
      ∑ s ∈ P.support, C (P.coeff s) * X ^ corollariesUpdateCondition_39 e s := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun s _ => mvPolynomialEqPow_27 e s (P.coeff s)

private lemma mvPolynomialEqSupport_33 {n : ℕ} (e : ℕ) (P : MvPolynomial (Fin n) ℤ) (k : ℕ) :
    (mvPolynomialInProof_862 e P).coeff k =
      ∑ s ∈ P.support, if k = corollariesUpdateCondition_39 e s then P.coeff s else 0 := by
  rw [mvPolynomialEqSupport_23, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun s _ => coeff_C_mul_X_pow _ _ _

private lemma mvPolynomialEqCoeff_47 {n e : ℕ} {P : MvPolynomial (Fin n) ℤ}
    (hP : P.totalDegree ≤ e) {s : Fin n →₀ ℕ} (hs : s ∈ P.support) :
    (mvPolynomialInProof_862 e P).coeff (corollariesUpdateCondition_39 e s) = P.coeff s := by
  rw [mvPolynomialEqSupport_33, Finset.sum_eq_single s]
  · exact ite_eq_left_iff.2 fun h => absurd rfl h
  · intro t ht htsImpl
    refine ite_eq_right_iff.2 fun h => absurd ?_ htsImpl
    exact (sEqT_9 (eBound_9 hP hs)
      (eBound_9 hP ht) h).symm
  · intro h
    exact absurd hs h

private lemma mvPolynomialEqZero_88 {n e : ℕ} {P : MvPolynomial (Fin n) ℤ} {k : ℕ}
    (hk : ∀ s ∈ P.support, corollariesUpdateCondition_39 e s ≠ k) : (mvPolynomialInProof_862 e P).coeff k = 0 := by
  rw [mvPolynomialEqSupport_33]
  exact Finset.sum_eq_zero fun s hs => ite_eq_right_iff.2 fun h => absurd h.symm (hk s hs)

private lemma mvPolynomialCoeff_17 {n e H : ℕ} {P : MvPolynomial (Fin n) ℤ}
    (hP : P.totalDegree ≤ e) (hH : ∀ s, |P.coeff s| ≤ (H : ℤ)) (k : ℕ) :
    |(mvPolynomialInProof_862 e P).coeff k| ≤ (H : ℤ) := by
  by_cases h : ∃ s ∈ P.support, corollariesUpdateCondition_39 e s = k
  · obtain ⟨s, hs, rfl⟩ := h
    rw [mvPolynomialEqCoeff_47 hP hs]
    exact hH s
  · push Not at h
    rw [mvPolynomialEqZero_88 h, abs_zero]
    exact Int.natCast_nonneg H

private lemma mvPolynomialLtPow_2 {n e : ℕ} {P : MvPolynomial (Fin n) ℤ}
    (hP : P.totalDegree ≤ e) : (mvPolynomialInProof_862 e P).natDegree < (e + 1) ^ n := by
  have hpos : 0 < (e + 1) ^ n := by positivity
  have hle : (mvPolynomialInProof_862 e P).natDegree ≤ (e + 1) ^ n - 1 := by
    rw [mvPolynomialEqSupport_23]
    refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans
      (Nat.le_sub_one_of_lt (powStrictBound_138 (eBound_9 hP hs)))
  omega

private lemma mvPolynomialNeZero_44 {n e : ℕ} {P : MvPolynomial (Fin n) ℤ} (hP0 : P ≠ 0)
    (hP : P.totalDegree ≤ e) : mvPolynomialInProof_862 e P ≠ 0 := by
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.1 hP0
  intro h
  have := mvPolynomialEqCoeff_47 hP (MvPolynomial.mem_support_iff.2 hs)
  rw [h, Polynomial.coeff_zero] at this
  exact hs this.symm

theorem hsizeHcoeff : MvPolynomialCondition_23 := by
  intro n F A B e H hF hF0 hsize
  obtain ⟨hdegImpl, hcoeff⟩ := hsize
  subst hF
  have hA : A ≠ 0 := left_ne_zero_of_mul hF0
  have hB : B ≠ 0 := right_ne_zero_of_mul hF0
  have hNatDegreeEqNatDegreeMul_2 := MvPolynomial.totalDegree_mul_of_isDomain hA hB
  have hMatrixNonneg : A.totalDegree ≤ e := by omega
  have hBe : B.totalDegree ≤ e := by omega
  refine ⟨hMatrixNonneg, fun s => ?_⟩
  by_cases hs : s ∈ A.support
  swap
  · rw [MvPolynomial.notMem_support_iff.1 hs, abs_zero]
    exact Int.natCast_nonneg _
  set f := (mvPolynomialInProof_862 e (A * B)).map (Int.castRingHom ℂ) with hf
  set g := (mvPolynomialInProof_862 e A).map (Int.castRingHom ℂ) with hg
  set h := (mvPolynomialInProof_862 e B).map (Int.castRingHom ℂ) with hh
  have hFEqMapMul : f = g * h := by rw [hf, hg, hh, map_mul, Polynomial.map_mul]
  have hinj : Function.Injective (Int.castRingHom ℂ) := fun a b hab => by
    simpa using hab
  have hh1Impl : 1 ≤ h.mahlerMeasure := by
    refine one_le_mahlerMeasure_of_one_le_norm_leadingCoeff ?_
    have hlc : (mvPolynomialInProof_862 e B).leadingCoeff ≠ 0 :=
      leadingCoeff_ne_zero.2 (mvPolynomialNeZero_44 hB hBe)
    have h1 : (1 : ℤ) ≤ |(mvPolynomialInProof_862 e B).leadingCoeff| := Int.one_le_abs hlc
    rw [hh, leadingCoeff_map_of_injective hinj, eq_intCast, Complex.norm_intCast]
    exact_mod_cast h1
  have hCNotMemAdjoin : g.coeff (corollariesUpdateCondition_39 e s) = (A.coeff s : ℂ) := by
    rw [hg, Polynomial.coeff_map, mvPolynomialEqCoeff_47 hMatrixNonneg hs, eq_intCast]
  have hNatDegreeMapOfLeadingCoeffNeZero : g.natDegree < (e + 1) ^ n :=
    (natDegree_map_le).trans_lt (mvPolynomialLtPow_2 hMatrixNonneg)
  have hfdegImpl : f.natDegree < (e + 1) ^ n :=
    (natDegree_map_le).trans_lt (mvPolynomialLtPow_2 hdegImpl)
  have hRangeEqNatDegree : ((g.natDegree.choose (corollariesUpdateCondition_39 e s) : ℕ) : ℝ) ≤ 2 ^ ((e + 1) ^ n) := by
    have : g.natDegree.choose (corollariesUpdateCondition_39 e s) ≤ 2 ^ ((e + 1) ^ n) :=
      (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hNatDegreeMapOfLeadingCoeffNeZero.le)
    exact_mod_cast this
  have hM : f.mahlerMeasure ≤ (e + 1) ^ n * (H : ℝ) := by
    refine (mahlerMeasure_le_sum_norm_coeff f).trans ?_
    rw [Polynomial.sum_def]
    calc ∑ k ∈ f.support, ‖f.coeff k‖ ≤ ∑ k ∈ range ((e + 1) ^ n), ‖f.coeff k‖ :=
          sum_le_sum_of_subset_of_nonneg (supp_subset_range hfdegImpl) fun _ _ _ => norm_nonneg _
      _ ≤ ∑ _k ∈ range ((e + 1) ^ n), (H : ℝ) := by
          refine sum_le_sum fun k _ => ?_
          have hk := mvPolynomialCoeff_17 hdegImpl hcoeff k
          rw [hf, Polynomial.coeff_map, eq_intCast, Complex.norm_intCast]
          exact_mod_cast hk
      _ = (e + 1) ^ n * (H : ℝ) := by simp
  have key : (|A.coeff s| : ℝ) ≤ 2 ^ ((e + 1) ^ n) * ((e + 1) ^ n * H) :=
    calc (|A.coeff s| : ℝ) = ‖g.coeff (corollariesUpdateCondition_39 e s)‖ := by
          rw [hCNotMemAdjoin, Complex.norm_intCast]
      _ ≤ g.natDegree.choose (corollariesUpdateCondition_39 e s) * (g * h).mahlerMeasure :=
          norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure _ _ _ hh1Impl
      _ ≤ 2 ^ ((e + 1) ^ n) * ((e + 1) ^ n * H) := by
          rw [← hFEqMapMul]
          exact mul_le_mul hRangeEqNatDegree hM (mahlerMeasure_nonneg _) (by positivity)
  unfold corollariesUpdateCondition_11
  exact_mod_cast key

end Corollaries.PowerFreeValues
