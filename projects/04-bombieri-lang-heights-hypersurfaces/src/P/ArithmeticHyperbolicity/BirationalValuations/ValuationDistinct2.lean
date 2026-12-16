import P.ArithmeticHyperbolicity.BirationalValuations.BirationalData

namespace Arithmetic.BombieriLang.AevalEqSumRangeValuationSubringTheory

open Polynomial

variable {k L : Type} [Field k] [Field L] [Algebra k L]

private theorem existsExistsMaxImageLeZeroIff {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) (s : Finset ℕ) (f : ℕ → L) (hsum : ∑ i ∈ s, f i = 0)
    (hNeInProof : ∃ i ∈ s, f i ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ v (f i) = v (f j) ∧ f i ≠ 0 := by
  obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun i => v (f i)) (by
    obtain ⟨i, hi, _⟩ := hNeInProof; exact ⟨i, hi⟩)
  have hg : v (f i₀) ≠ 0 := by
    obtain ⟨i, hi, hfi⟩ := hNeInProof
    intro h0
    have := hmax i hi
    rw [h0, le_zero_iff, Valuation.zero_iff] at this
    exact hfi this
  by_contra hcon
  push Not at hcon
  have hlt : ∀ j ∈ s.erase i₀, v (f j) < v (f i₀) := by
    intro j hj
    obtain ⟨hji, hjs⟩ := Finset.mem_erase.1 hj
    refine lt_of_le_of_ne (hmax j hjs) ?_
    intro heq
    exact ((Valuation.ne_zero_iff v).1 hg) (hcon i₀ hi₀ j hjs (Ne.symm hji) heq.symm)
  have hrestImpl : v (∑ j ∈ s.erase i₀, f j) < v (f i₀) := v.map_sum_lt hg hlt
  have haddImpl : v (f i₀ + ∑ j ∈ s.erase i₀, f j) = v (f i₀) :=
    v.map_add_eq_of_lt_left hrestImpl
  rw [Finset.add_sum_erase s f hi₀, hsum, map_zero] at haddImpl
  exact hg haddImpl.symm

private theorem powIdentity_824 {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) {y a b : L} (hy : y ≠ 0) (hb : b ≠ 0) {i j : ℕ} (hij : i < j)
    (h : v (a * y ^ i) = v (b * y ^ j)) : v (y ^ (j - i)) = v (a / b) := by
  have hj : y ^ j = y ^ i * y ^ (j - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hij.le]
  have hvb : v b ≠ 0 := (Valuation.ne_zero_iff v).2 hb
  have hPowNeValuation : v (y ^ i) ≠ 0 := (Valuation.ne_zero_iff v).2 (pow_ne_zero _ hy)
  rw [hj, map_mul, map_mul, map_mul, ← mul_assoc, mul_comm (v b) (v (y ^ i)), mul_assoc,
    mul_comm (v a), mul_comm (v (y ^ i))] at h
  have h' : v a = v b * v (y ^ (j - i)) := mul_right_cancel₀ hPowNeValuation (by
    rw [mul_comm (v a), mul_comm (v b * _)]; simpa [mul_comm, mul_assoc, mul_left_comm] using h)
  rw [map_div₀, h', mul_div_cancel_left₀ _ hvb]

theorem valuationDistinct_10 {O : ValuationSubring L} {E : IntermediateField k L} {y : L} (hy : y ≠ 0)
    (isAlgebraicInProof_148 : IsAlgebraic E y) :
    ∃ e : ℕ, 0 < e ∧ ∃ a : L, a ∈ E ∧ a ≠ 0 ∧ O.valuation (y ^ e) = O.valuation a := by
  set P := minpoly E y with hP
  have hmonImpl : P.Monic := minpoly.monic isAlgebraicInProof_148.isIntegral
  set f : ℕ → L := fun i => algebraMap E L (P.coeff i) * y ^ i with hf
  have hsum : ∑ i ∈ Finset.range (P.natDegree + 1), f i = 0 := by
    have h0 := minpoly.aeval E y
    rw [aeval_eq_sum_range] at h0
    simpa [hf, Algebra.smul_def] using h0
  have hNeInProof : ∃ i ∈ Finset.range (P.natDegree + 1), f i ≠ 0 := by
    refine ⟨P.natDegree, Finset.self_mem_range_succ _, ?_⟩
    simp only [hf, Polynomial.Monic.coeff_natDegree hmonImpl, map_one, one_mul]
    exact pow_ne_zero _ hy
  obtain ⟨i, -, j, -, hij, hvImpl, hfi⟩ := existsExistsMaxImageLeZeroIff O.valuation _ f hsum hNeInProof
  have hFEqMvPolynomial : f j ≠ 0 := by
    intro h0
    rw [h0, map_zero, Valuation.zero_iff] at hvImpl
    exact hfi hvImpl
  have hci : algebraMap E L (P.coeff i) ≠ 0 := left_ne_zero_of_mul hfi
  have hcj : algebraMap E L (P.coeff j) ≠ 0 := left_ne_zero_of_mul hFEqMvPolynomial
  have hmem : ∀ m n : ℕ, algebraMap E L (P.coeff m) / algebraMap E L (P.coeff n) ∈ E :=
    fun m n => E.div_mem (P.coeff m).2 (P.coeff n).2
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact ⟨j - i, Nat.sub_pos_of_lt hlt, _, hmem i j, div_ne_zero hci hcj,
      powIdentity_824 O.valuation hy hcj hlt hvImpl⟩
  · exact ⟨i - j, Nat.sub_pos_of_lt hlt, _, hmem j i, div_ne_zero hcj hci,
      powIdentity_824 O.valuation hy hci hlt hvImpl.symm⟩

end Arithmetic.BombieriLang.AevalEqSumRangeValuationSubringTheory
