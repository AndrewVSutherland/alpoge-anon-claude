import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

namespace IcoSubsetIcoLeftInsertIcoAddOneTheory

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (P : PlaceImpl k F)

private theorem zNeZero_2 {z : F} (hz : P.valuationIdentity z = 1) : z ≠ 0 := by
  rintro rfl
  rw [P.valuationEqWithZero] at hz
  exact absurd hz (by norm_num)

private theorem algebraMapInProof_121 (hM : PlaceValuationIdentityCondition_2) (hC : PlaceValuationIdentityCondition_3) {z : F} (hz : P.valuationIdentity z = 1) (c : k)
    {n i : ℤ} (hi : n ≤ i) : P.oneLeFinrank n (algebraMap k F c * z ^ i) := by
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  · refine Or.inr ?_
    rw [P.valuationIdentityIdentity_7 hM hC hc, P.valuationIdentityIdentity hM (zNeZero_2 P hz), hz, mul_one]
    exact hi

private theorem inrMulOne (hM : PlaceValuationIdentityCondition_2) {z g : F} (hz : P.valuationIdentity z = 1) (hg : P.oneLeFinrank 0 g) {n N : ℤ}
    (hN : n ≤ N) : P.oneLeFinrank n (z ^ N * g) := by
  have h1 : P.oneLeFinrank N (z ^ N) :=
    Or.inr (by rw [P.valuationIdentityIdentity hM (zNeZero_2 P hz), hz, mul_one])
  exact P.leTransInProof hN (by simpa using P.algebraMapInProof_3 hM h1 hg)

private theorem sumMemIco (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) {z g : F} (hz : P.valuationIdentity z = 1)
    (c : ℤ → k) (hg : P.oneLeFinrank 0 g) {m N : ℤ} (hmN : m ≤ N) :
    P.oneLeFinrank m ((∑ i ∈ Finset.Ico m N, algebraMap k F (c i) * z ^ i) + z ^ N * g) :=
  hA k F P m _ _ (P.sumMembership hA _ m _ fun i hi =>
      algebraMapInProof_121 P hM hC hz (c i) (Finset.mem_Ico.mp hi).1)
    (inrMulOne P hM hz hg hmN)

private theorem subEqIco (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) {z g : F}
    (hz : P.valuationIdentity z = 1) (c : ℤ → k) (hg : P.oneLeFinrank 0 g) (n : ℕ) :
    ∀ m N : ℤ, N - m = n →
      (∑ i ∈ Finset.Ico m N, algebraMap k F (c i) * z ^ i) + z ^ N * g = 0 →
      ∀ i ∈ Finset.Ico m N, c i = 0 := by
  have hz0Impl := zNeZero_2 P hz
  induction n with
  | zero =>
    intro m N hn _ i hi
    rw [Finset.mem_Ico] at hi
    omega
  | succ n ih =>
    intro m N hn hsum
    have hmN : m < N := by omega
    rw [← Finset.insert_Ico_add_one_left_eq_Ico hmN, Finset.sum_insert (by simp),
      add_assoc] at hsum
    have hrestImpl := sumMemIco P hM hA hC hz c hg (show m + 1 ≤ N by omega)
    have hcmImpl : c m = 0 := by
      by_contra hc
      have h1 := eq_neg_of_add_eq_zero_left hsum
      have h2 := P.unfoldMapNeg hM hrestImpl
      rw [← h1] at h2
      have hNeInProof : algebraMap k F (c m) * z ^ m ≠ 0 :=
        mul_ne_zero ((map_ne_zero _).mpr hc) (zpow_ne_zero _ hz0Impl)
      rw [P.valuationIdentityIff hNeInProof, P.valuationIdentityIdentity_7 hM hC hc, P.valuationIdentityIdentity hM hz0Impl, hz] at h2
      omega
    rw [hcmImpl, map_zero, zero_mul, zero_add] at hsum
    intro i hi
    by_cases himImpl : i = m
    · rw [himImpl]
      exact hcmImpl
    · exact ih (m + 1) N (by omega) hsum i (by rw [Finset.mem_Ico] at hi ⊢; omega)

private theorem icoIdentity_16 (hM : PlaceValuationIdentityCondition_2) (hV : PlaceAlgebraMapCondition) {z : F}
    (hz : P.valuationIdentity z = 1) (f : F) (n : ℕ) :
    P.oneLeFinrank 0 (P.polynomialMvPolynomial_17 z f n) ∧
      f = (∑ i ∈ Finset.Ico (P.valuationIdentity f) (P.valuationIdentity f + n), algebraMap k F (P.aevalEqZero_4 z i f) * z ^ i) +
        z ^ (P.valuationIdentity f + n) * P.polynomialMvPolynomial_17 z f n := by
  have hz0Impl := zNeZero_2 P hz
  induction n with
  | zero =>
    have hr : P.polynomialMvPolynomial_17 z f 0 = f * z ^ (-P.valuationIdentity f) := rfl
    refine ⟨?_, ?_⟩
    · by_cases hf : f = 0
      · exact Or.inl (by rw [hr, hf, zero_mul])
      · refine Or.inr ?_
        rw [hr, hM k F P _ _ hf (zpow_ne_zero _ hz0Impl), P.valuationIdentityIdentity hM hz0Impl, hz]
        omega
    · rw [hr, Nat.cast_zero, add_zero, Finset.Ico_self, Finset.sum_empty, zero_add, zpow_neg,
        mul_comm f, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ hz0Impl), one_mul]
  | succ n ih =>
    obtain ⟨h0, hf⟩ := ih
    have hr : P.polynomialMvPolynomial_17 z f (n + 1) =
        (P.polynomialMvPolynomial_17 z f n - algebraMap k F (P.val (P.polynomialMvPolynomial_17 z f n))) / z := rfl
    have hcoefImpl : P.aevalEqZero_4 z (P.valuationIdentity f + n) f = P.val (P.polynomialMvPolynomial_17 z f n) := by
      have hn : ¬P.valuationIdentity f + n < P.valuationIdentity f := by omega
      unfold PlaceImpl.aevalEqZero_4
      simp only [hn, ↓reduceIte]
      congr 2
      omega
    refine ⟨?_, ?_⟩
    · rw [hr, div_eq_mul_inv]
      have hi : P.oneLeFinrank (-1) z⁻¹ := Or.inr (by rw [P.orderIdentity hM hz0Impl, hz])
      simpa using P.algebraMapInProof_3 hM (P.algebraMapInProof_8 hV h0) hi
    · rw [Nat.cast_succ, ← add_assoc,
        ← Finset.insert_Ico_right_eq_Ico_add_one (by omega : P.valuationIdentity f ≤ P.valuationIdentity f + n),
        Finset.sum_insert Finset.right_notMem_Ico, hcoefImpl, hr, zpow_add_one₀ hz0Impl]
      conv_lhs => rw [hf]
      field_simp
      ring

private theorem analyticOnNhdLeDeriv (hM : PlaceValuationIdentityCondition_2) (hV : PlaceAlgebraMapCondition) {z f : F}
    (hz : P.valuationIdentity z = 1) (hf : f ≠ 0) {m : ℤ} (hm : m ≤ P.valuationIdentity f) (N : ℤ) :
    ∃ g, P.oneLeFinrank 0 g ∧
      f = (∑ i ∈ Finset.Ico m N, algebraMap k F (P.aevalEqZero_4 z i f) * z ^ i) + z ^ N * g := by
  have hz0Impl := zNeZero_2 P hz
  have hlowImpl : ∀ i < P.valuationIdentity f, P.aevalEqZero_4 z i f = 0 := fun i hi => by
    unfold PlaceImpl.aevalEqZero_4
    simp only [hi, ↓reduceIte]
  by_cases hN : N ≤ P.valuationIdentity f
  · refine ⟨f * z ^ (-N), Or.inr ?_, ?_⟩
    · rw [hM k F P _ _ hf (zpow_ne_zero _ hz0Impl), P.valuationIdentityIdentity hM hz0Impl, hz]
      omega
    · rw [Finset.sum_eq_zero fun i hi => by
          rw [hlowImpl i (by rw [Finset.mem_Ico] at hi; omega), map_zero, zero_mul],
        zero_add, zpow_neg, mul_comm f, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ hz0Impl),
        one_mul]
  · obtain ⟨h0, hexpImpl⟩ := icoIdentity_16 P hM hV hz f (N - P.valuationIdentity f).toNat
    have hN' : P.valuationIdentity f + ((N - P.valuationIdentity f).toNat : ℤ) = N := by omega
    rw [hN'] at hexpImpl
    refine ⟨_, h0, ?_⟩
    rw [← Finset.sum_subset (Finset.Ico_subset_Ico_left hm) fun i hi hi' => by
      rw [hlowImpl i (by rw [Finset.mem_Ico] at hi hi'; omega), map_zero, zero_mul]]
    exact hexpImpl

private theorem valueEqZero_380 (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) (hV : PlaceAlgebraMapCondition) (z : F) (n : ℕ) :
    P.polynomialMvPolynomial_17 z 0 n = 0 := by
  induction n with
  | zero => exact zero_mul _
  | succ n ih =>
    have hr : P.polynomialMvPolynomial_17 z 0 (n + 1) =
        (P.polynomialMvPolynomial_17 z 0 n - algebraMap k F (P.val (P.polynomialMvPolynomial_17 z 0 n))) / z := rfl
    have hvImpl : P.val (0 : F) = 0 := by
      simpa using P.algebraMapEqC hM hA hC hV (0 : k)
    rw [hr, ih, hvImpl, map_zero, sub_zero, zero_div]

end IcoSubsetIcoLeftInsertIcoAddOneTheory

theorem unfoldPlace : PlaceConditionCondition_15 := by
  intro hM hA hC _ hV _
  refine ⟨?_, ?_⟩
  · intro k F _ _ _ _ P z f hz hf
    refine ⟨fun i hi => by unfold PlaceImpl.aevalEqZero_4; simp only [hi, ↓reduceIte], ?_⟩
    unfold PlaceImpl.aevalEqZero_4
    simp only [lt_irrefl, ↓reduceIte, sub_self, Int.toNat_zero]
    intro hvImpl
    have h0 := (IcoSubsetIcoLeftInsertIcoAddOneTheory.icoIdentity_16 P hM hV hz f 0).1
    have h1 := P.algebraMapInProof_8 hV h0
    rw [hvImpl, map_zero, sub_zero] at h1
    have hz0Impl := IcoSubsetIcoLeftInsertIcoAddOneTheory.zNeZero_2 P hz
    have hr : P.polynomialMvPolynomial_17 z f 0 = f * z ^ (-P.valuationIdentity f) := rfl
    have hNeInProof : P.polynomialMvPolynomial_17 z f 0 ≠ 0 := by
      rw [hr]
      exact mul_ne_zero hf (zpow_ne_zero _ hz0Impl)
    rw [P.valuationIdentityIff hNeInProof, hr, hM k F P _ _ hf (zpow_ne_zero _ hz0Impl), P.valuationIdentityIdentity hM hz0Impl, hz] at h1
    omega
  · intro k F _ _ _ _ P z f g m N c hz hg hmN hf
    have hlowImpl : ∀ i < P.valuationIdentity f, P.aevalEqZero_4 z i f = 0 := fun i hi => by
      unfold PlaceImpl.aevalEqZero_4
      simp only [hi, ↓reduceIte]
    by_cases rEqZero : f = 0
    · have hcoefImpl : ∀ i, P.aevalEqZero_4 z i f = 0 := fun i => by
        unfold PlaceImpl.aevalEqZero_4
        split_ifs
        · rfl
        · rw [rEqZero, IcoSubsetIcoLeftInsertIcoAddOneTheory.valueEqZero_380 P hM hA hC hV]
          simpa using P.algebraMapEqC hM hA hC hV (0 : k)
      have hsum := hf.symm.trans rEqZero
      refine ⟨fun i _ => hcoefImpl i, fun i hi => ?_⟩
      rw [hcoefImpl i, eq_comm]
      exact IcoSubsetIcoLeftInsertIcoAddOneTheory.subEqIco P hM hA hC hz c hg (N - m).toNat m N
        (by omega) hsum i hi
    · have hgeImpl : P.oneLeFinrank m f := by
        rw [hf]
        exact IcoSubsetIcoLeftInsertIcoAddOneTheory.sumMemIco P hM hA hC hz c hg hmN
      have hm : m ≤ P.valuationIdentity f := (P.valuationIdentityIff rEqZero).mp hgeImpl
      refine ⟨fun i hi => hlowImpl i (by omega), fun i hi => ?_⟩
      obtain ⟨g', hg', hexpImpl⟩ := IcoSubsetIcoLeftInsertIcoAddOneTheory.analyticOnNhdLeDeriv P hM hV hz rEqZero hm N
      have hdiff : (∑ j ∈ Finset.Ico m N, algebraMap k F (P.aevalEqZero_4 z j f - c j) * z ^ j) +
          z ^ N * (g' - g) = 0 := by
        have h : (∑ j ∈ Finset.Ico m N, algebraMap k F (P.aevalEqZero_4 z j f - c j) * z ^ j) +
            z ^ N * (g' - g) =
            ((∑ j ∈ Finset.Ico m N, algebraMap k F (P.aevalEqZero_4 z j f) * z ^ j) + z ^ N * g') -
            ((∑ j ∈ Finset.Ico m N, algebraMap k F (c j) * z ^ j) + z ^ N * g) := by
          simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
          ring
        rw [h, ← hexpImpl, ← hf, sub_self]
      exact sub_eq_zero.mp (IcoSubsetIcoLeftInsertIcoAddOneTheory.subEqIco P hM hA hC hz _
        (P.subEqAddNeg hM hA hg' hg) (N - m).toNat m N (by omega) hdiff i hi)

end Arithmetic.FunctionFieldCurves
