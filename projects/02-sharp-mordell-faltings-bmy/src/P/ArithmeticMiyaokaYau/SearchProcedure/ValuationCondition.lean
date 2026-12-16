import P.ArithmeticMiyaokaYau.SearchProcedure.IntermediateFieldAevalAlgHomApply
noncomputable section
namespace Arithmetic.EffectiveFormImpl
namespace MemFlatMapFlatMapTheory
open MvPolynomial V.SchemeSetting SearchHeights

def ValuationCondition (E : List SearchProcedure) (x : ℕ → ℂ) (n : ℕ) (D : MvPolynomial ℕ ℤ) (submoduleBinaryPolynomial R : ℕ → MvPolynomial ℕ ℤ) : Prop :=
  aeval x D ≠ 0 ∧ ∀ θ : ℂ, aeval x D * θ ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), aeval x (submoduleBinaryPolynomial k) * θ ^ k = 0 →
    ∀ c ∈ E, c.val (normLeBoundedContinuousFunction x fun i => if i < logHeightBound E then aeval (logGtRec θ x) (R i) / aeval x D else 0) = 0

theorem aevalIdentity_676 (x : ℕ → ℂ) (D : MvPolynomial ℕ ℤ) (p : Polynomial (IntermediateField.adjoin ℚ (Set.range x)))
    (P : ℕ → MvPolynomial ℕ ℤ) (hP : ∀ k, (p.coeff k : ℂ) * aeval x D = aeval x (P k)) (s : ℂ) :
    aeval (logGtRec s x) (∑ k ∈ Finset.range (p.natDegree + 1), rename Nat.succ (P k) * X 0 ^ k) =
      aeval x D * Polynomial.aeval s p := by
  rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  simp only [map_sum, map_mul, map_pow, aeval_rename, aeval_X]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e1 : (logGtRec s x ∘ Nat.succ) = x := rfl
  have e0 : logGtRec s x 0 = s := rfl
  rw [e1, e0, ← hP k, Algebra.smul_def, IntermediateField.algebraMap_apply]
  ring

theorem algebIdentity (tendstoGtCoeff : TopCondition_2) (E : List SearchProcedure) (x : ℕ → ℂ) (hs : ArithmeticSearchHeightsCondition E x) :
    ∃ n D submoduleBinaryPolynomial R, ValuationCondition E x n D submoduleBinaryPolynomial R := by
  classical
  obtain ⟨y, hy, halg⟩ := tendstoGtCoeff.witness E x hs
  obtain ⟨θ, hθ, q, hq⟩ := monicEqAlgebraMap E x y hy halg
  let W := minpoly (IntermediateField.adjoin ℚ (Set.range x)) θ
  have hN : 0 < W.natDegree := minpoly.natDegree_pos hθ
  have hmonImpl : W.coeff W.natDegree = 1 := (minpoly.monic hθ).coeff_natDegree
  let l : List ℂ := (List.range (W.natDegree + 1)).map (fun k => (W.coeff k : ℂ)) ++
    (List.range (logHeightBound E)).flatMap fun i => (List.range ((q i).natDegree + 1)).map fun k => ((q i).coeff k : ℂ)
  have hl : ∀ z ∈ l, z ∈ IntermediateField.adjoin ℚ (Set.range x) := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hz
      exact (W.coeff k).2
    · obtain ⟨i, -, hz⟩ := List.mem_flatMap.mp hz
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hz
      exact ((q i).coeff k).2
  obtain ⟨D, hD, hP⟩ := aevalNeMvPolynomial_2 x l hl
  have hPW : ∀ k, ∃ P : MvPolynomial ℕ ℤ, (W.coeff k : ℂ) * aeval x D = aeval x P := by
    intro k
    by_cases hk : k < W.natDegree + 1
    · exact hP _ (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))
    · refine ⟨0, ?_⟩
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have realInProof_31 : ∀ i k, ∃ P : MvPolynomial ℕ ℤ, i < logHeightBound E → ((q i).coeff k : ℂ) * aeval x D = aeval x P := by
    intro i k
    by_cases hi : i < logHeightBound E
    · by_cases hk : k < (q i).natDegree + 1
      · obtain ⟨P, e⟩ := hP _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩⟩))
        exact ⟨P, fun _ => e⟩
      · refine ⟨0, fun _ => ?_⟩
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    · exact ⟨0, fun h => absurd h hi⟩
  choose submoduleBinaryPolynomial hPW using hPW
  choose MvPolynomialCarrier_3 realInProof_31 using realInProof_31
  let R : ℕ → MvPolynomial ℕ ℤ := fun i =>
    ∑ k ∈ Finset.range ((q i).natDegree + 1), rename Nat.succ (MvPolynomialCarrier_3 i k) * X 0 ^ k
  have hR : ∀ i < logHeightBound E, ∀ s, aeval (logGtRec s x) (R i) = aeval x D * Polynomial.aeval s (q i) :=
    fun i hi s => aevalIdentity_676 x D (q i) (MvPolynomialCarrier_3 i) (fun k => realInProof_31 i k hi) s
  have hWe : ∀ s : ℂ, aeval x D * s ^ (W.natDegree - 1 + 1) +
      ∑ k ∈ Finset.range (W.natDegree - 1 + 1), aeval x (submoduleBinaryPolynomial k) * s ^ k = aeval x D * Polynomial.aeval s W := by
    intro s
    rw [Nat.sub_add_cancel hN, Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hmonImpl, mul_add, Finset.mul_sum]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hPW k, Algebra.smul_def, IntermediateField.algebraMap_apply]
      ring
    · simp
  refine ⟨W.natDegree - 1, D, submoduleBinaryPolynomial, R, hD, fun θ' hIcoMembership c hc => ?_⟩
  rw [hWe] at hIcoMembership
  have hPolynomialGtAlgebraMap : Polynomial.aeval θ' W = 0 := (mul_eq_zero.mp hIcoMembership).resolve_left hD
  have := hq θ' hPolynomialGtAlgebraMap c hc
  refine Eq.trans ?_ this
  congr 2
  funext i
  by_cases hi : i < logHeightBound E
  · simp only [hi, ite_true]
    rw [hR i hi, mul_div_cancel_left₀ _ hD]
  · simp [hi]

end MemFlatMapFlatMapTheory
end Arithmetic.EffectiveFormImpl
