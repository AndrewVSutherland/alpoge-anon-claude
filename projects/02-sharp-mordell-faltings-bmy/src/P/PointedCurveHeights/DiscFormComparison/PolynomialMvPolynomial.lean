import Mathlib

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PlaneCurves.StepProofs.IsHomogeneousIsSmoothFormCondition.SummableIntIffSummableNatAndNegSumTheory

noncomputable def derivationInProof_2 (y : ℂ⸨X⸩) (s : ℂ) : ℂ := ∑' n : ℤ, y.coeff n * s ^ n

def SummableCoeffCondition (y : ℂ⸨X⸩) : Prop :=
  ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → Summable fun n : ℤ => ‖y.coeff n * s ^ n‖

private lemma coeffEqZero_45 (y : ℂ⸨X⸩) : ∃ N : ℤ, ∀ n < N, y.coeff n = 0 := by
  by_cases hy : y = 0
  · exact ⟨0, fun n _ => by simp [hy]⟩
  · exact ⟨y.order, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn⟩

theorem summableIntIffSummableNatAndNeg (y : ℂ⸨X⸩) (hy : ∀ n, ‖y.coeff n‖ ≤ 1) :
    SummableCoeffCondition y := by
  intro s hs hs1
  obtain ⟨N, hN⟩ := coeffEqZero_45 y
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one (norm_nonneg s) hs1)
    rw [norm_mul, zpow_natCast, norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hy _)
  · refine summable_of_ne_finset_zero (s := Finset.range (Int.toNat (-N) + 1)) (fun n hn => ?_)
    have hlt : -(n : ℤ) < N := by
      simp only [Finset.mem_range, not_lt] at hn
      omega
    simp [hN _ hlt]

private lemma idealEqLSeries (a b : ℂ⸨X⸩) {s : ℂ} (hs : s ≠ 0) (n : ℤ) :
    HasSum (fun p : {p : ℤ × ℤ // p.1 + p.2 = n} =>
      (a.coeff p.1.1 * s ^ p.1.1) * (b.coeff p.1.2 * s ^ p.1.2)) ((a * b).coeff n * s ^ n) := by
  classical
  set S := Finset.antidiagonal a.isPWO_support b.isPWO_support n
  have hzeroImpl : ∀ p ∉ S.subtype (fun p : ℤ × ℤ => p.1 + p.2 = n),
      (a.coeff p.1.1 * s ^ p.1.1) * (b.coeff p.1.2 * s ^ p.1.2) = 0 := by
    rintro ⟨p, hp⟩ hpS
    simp only [Finset.mem_subtype, S, Finset.mem_antidiagonal, HahnSeries.mem_support,
      ne_eq, not_and] at hpS
    by_cases ha : a.coeff p.1 = 0
    · simp [ha]
    · have hb : b.coeff p.2 = 0 := by
        by_contra hb
        exact hpS ha hb hp
      simp [hb]
  convert hasSum_sum_of_ne_finset_zero hzeroImpl using 1
  swap
  · infer_instance
  rw [Finset.sum_subtype_eq_sum_filter
      (f := fun q : ℤ × ℤ => a.coeff q.1 * s ^ q.1 * (b.coeff q.2 * s ^ q.2)),
    Finset.filter_true_of_mem, HahnSeries.coeff_mul, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := (Finset.mem_antidiagonal.mp hp).2.2
    rw [← hp', zpow_add₀ hs]
    ring
  · intro p hp
    exact (Finset.mem_antidiagonal.mp hp).2.2

private lemma coeffBound_41 (a b : ℂ⸨X⸩) {s : ℂ} (hs : s ≠ 0) (n : ℤ) :
    ‖(a * b).coeff n * s ^ n‖ ≤ ∑' p : {p : ℤ × ℤ // p.1 + p.2 = n},
      ‖a.coeff p.1.1 * s ^ p.1.1‖ * ‖b.coeff p.1.2 * s ^ p.1.2‖ := by
  classical
  have h := idealEqLSeries a b hs n
  rw [← h.tsum_eq]
  have hsum : Summable fun p : {p : ℤ × ℤ // p.1 + p.2 = n} =>
      ‖(a.coeff p.1.1 * s ^ p.1.1) * (b.coeff p.1.2 * s ^ p.1.2)‖ := by
    refine summable_of_ne_finset_zero
      (s := (Finset.antidiagonal a.isPWO_support b.isPWO_support n).subtype
        (fun p : ℤ × ℤ => p.1 + p.2 = n)) (fun p hpS => ?_)
    obtain ⟨p, hp⟩ := p
    simp only [Finset.mem_subtype, Finset.mem_antidiagonal, HahnSeries.mem_support,
      ne_eq, not_and] at hpS
    by_cases ha : a.coeff p.1 = 0
    · simp [ha]
    · have hb : b.coeff p.2 = 0 := by
        by_contra hb
        exact hpS ha hb hp
      simp [hb]
  refine (norm_tsum_le_tsum_norm hsum).trans (le_of_eq ?_)
  simp only [norm_mul]

private lemma summableGtCoeff_2 {a b : ℂ⸨X⸩} {s : ℂ} (ha : Summable fun n : ℤ => ‖a.coeff n * s ^ n‖)
    (hb : Summable fun n : ℤ => ‖b.coeff n * s ^ n‖) :
    Summable fun n : ℤ => ∑' p : {p : ℤ × ℤ // p.1 + p.2 = n},
      ‖a.coeff p.1.1 * s ^ p.1.1‖ * ‖b.coeff p.1.2 * s ^ p.1.2‖ := by
  have hprodImpl : Summable fun q : ℤ × ℤ => ‖a.coeff q.1 * s ^ q.1‖ * ‖b.coeff q.2 * s ^ q.2‖ :=
    ha.mul_of_nonneg hb (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hsigImpl := (Equiv.sigmaFiberEquiv (fun q : ℤ × ℤ => q.1 + q.2)).summable_iff.mpr hprodImpl
  exact hsigImpl.sigma

private lemma algebraMapEqC_2 (c : ℂ) (n : ℤ) :
    (algebraMap ℂ ℂ⸨X⸩ c).coeff n = if n = 0 then c else 0 := by
  rw [HahnSeries.algebraMap_apply']
  simp [HahnSeries.coeff_single]

def subalgebraInProof_44 : Subalgebra ℂ ℂ⸨X⸩ where
  carrier := {y | SummableCoeffCondition y}
  mul_mem' := by
    intro a b ha hb s hs hs1
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (coeffBound_41 a b hs)
      (summableGtCoeff_2 (ha s hs hs1) (hb s hs hs1))
  add_mem' := by
    intro a b ha hb s hs hs1
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((ha s hs hs1).add (hb s hs hs1))
    simp only [HahnSeries.coeff_add, add_mul]
    exact norm_add_le _ _
  algebraMap_mem' := by
    intro c s hs hs1
    refine summable_of_ne_finset_zero (s := {0}) (fun n hn => ?_)
    rw [Finset.mem_singleton] at hn
    simp [algebraMapEqC_2, hn]

theorem subalgebraIff_8 {y : ℂ⸨X⸩} : y ∈ subalgebraInProof_44 ↔ SummableCoeffCondition y := Iff.rfl

private lemma hasSumGtCoeff_4 {y : ℂ⸨X⸩} (hy : y ∈ subalgebraInProof_44) {s : ℂ} (hs : s ≠ 0) (hs1 : ‖s‖ < 1) :
    HasSum (fun n : ℤ => y.coeff n * s ^ n) (derivationInProof_2 y s) :=
  (hy s hs hs1).of_norm.hasSum

private lemma derivationIdentity_12 {a b : ℂ⸨X⸩} (ha : a ∈ subalgebraInProof_44) (hb : b ∈ subalgebraInProof_44) {s : ℂ} (hs : s ≠ 0)
    (hs1 : ‖s‖ < 1) : derivationInProof_2 (a * b) s = derivationInProof_2 a s * derivationInProof_2 b s := by
  have hprodImpl := tsum_mul_tsum_of_summable_norm (f := fun n : ℤ => a.coeff n * s ^ n)
    (g := fun n : ℤ => b.coeff n * s ^ n) (ha s hs hs1) (hb s hs hs1)
  unfold derivationInProof_2
  rw [hprodImpl]
  have hsum : Summable fun q : ℤ × ℤ => (a.coeff q.1 * s ^ q.1) * (b.coeff q.2 * s ^ q.2) :=
    summable_mul_of_summable_norm (f := fun n : ℤ => a.coeff n * s ^ n)
      (g := fun n : ℤ => b.coeff n * s ^ n) (ha s hs hs1) (hb s hs hs1)
  have hsigImpl := (Equiv.sigmaFiberEquiv (fun q : ℤ × ℤ => q.1 + q.2)).hasSum_iff.mpr hsum.hasSum
  exact (HasSum.sigma hsigImpl (fun n => idealEqLSeries a b hs n)).tsum_eq

noncomputable def polynomialMvPolynomial_19 (s : ℂ) (hs : s ≠ 0) (hs1 : ‖s‖ < 1) : subalgebraInProof_44 →ₐ[ℂ] ℂ where
  toFun y := derivationInProof_2 y s
  map_one' := by
    change derivationInProof_2 1 s = 1
    unfold derivationInProof_2
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [HahnSeries.coeff_one, hn]
  map_mul' a b := derivationIdentity_12 a.2 b.2 hs hs1
  map_zero' := by simp [derivationInProof_2]
  map_add' a b := by
    change derivationInProof_2 (a.1 + b.1) s = derivationInProof_2 a.1 s + derivationInProof_2 b.1 s
    unfold derivationInProof_2
    simp only [HahnSeries.coeff_add, add_mul]
    exact ((hasSumGtCoeff_4 a.2 hs hs1).add (hasSumGtCoeff_4 b.2 hs hs1)).tsum_eq
  commutes' c := by
    change derivationInProof_2 (algebraMap ℂ ℂ⸨X⸩ c) s = c
    unfold derivationInProof_2
    rw [tsum_eq_single 0]
    · simp [algebraMapEqC_2]
    · intro n hn
      simp [algebraMapEqC_2, hn]

theorem derivationIdentity_14 (s : ℂ) (hs : s ≠ 0) (hs1 : ‖s‖ < 1) (y : subalgebraInProof_44) :
    polynomialMvPolynomial_19 s hs hs1 y = derivationInProof_2 y s := rfl

end Arithmetic.MilnorWood.PlaneCurves.StepProofs.IsHomogeneousIsSmoothFormCondition.SummableIntIffSummableNatAndNegSumTheory
