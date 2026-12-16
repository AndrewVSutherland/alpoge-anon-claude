import P.ArithmeticHyperbolicity.BirationalValuations.BirationalData

noncomputable section

open MvPolynomial Arithmetic.V Arithmetic.V.SchemeSetting NumberField Module

namespace Arithmetic.BombieriLang.FinsumCondEqSumOfCondIffFiniteSetTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def evalDistinct_2 {n : ℕ} (D : ℕ) (A : MvPolynomial (Fin (n + 1)) k) : MvPolynomial (Fin (n + 1)) k :=
  ∑ j ∈ Finset.range (D + 1), X 0 ^ (D - j) * homogeneousComponent j A

theorem evalDistinctIsHomogeneous_2 {n : ℕ} (D : ℕ) (A : MvPolynomial (Fin (n + 1)) k) :
    (evalDistinct_2 D A).IsHomogeneous D := by
  apply IsHomogeneous.sum
  intro j hj
  have hj : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h := (isHomogeneous_X_pow (R := k) (0 : Fin (n + 1)) (D - j)).mul
    (homogeneousComponent_isHomogeneous j A)
  rwa [Nat.sub_add_cancel hj] at h

theorem aevalEqAlgebraMap_5 {n : ℕ} (x : Fin (n + 1) → K) (hx : x 0 = 1) {D : ℕ}
    (A : MvPolynomial (Fin (n + 1)) k) (hD : A.totalDegree ≤ D) : aeval x (evalDistinct_2 D A) = aeval x A := by
  have hsum : ∑ j ∈ Finset.range (D + 1), homogeneousComponent j A = A := by
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hD))
      (fun j _ hj => homogeneousComponent_eq_zero j A (by simp at hj; omega))]
    exact sum_homogeneousComponent A
  conv_rhs => rw [← hsum]
  simp [evalDistinct_2, map_sum, hx]

theorem evalDistinct_4 (Y : Model k K) (z : K) : ∃ a b : MvPolynomial (Fin (Y.M + 1)) k,
    aeval Y.x b ≠ 0 ∧ aeval Y.x a = aeval Y.x b * z := by
  have hz : z ∈ IntermediateField.adjoin k (Set.range Y.x) := Y.adjoin_x ▸ IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨a, rfl⟩ := hr
  obtain ⟨b, rfl⟩ := hs
  by_cases hb : aeval Y.x b = 0
  · exact ⟨0, 1, by simp, by simp [hb]⟩
  · exact ⟨a, b, hb, (mul_div_cancel₀ _ hb).symm⟩

theorem mvPolynomialNeAeval_3 {p : ℕ} (Y : Model k K) (f : Fin (p + 1) → K) :
    ∃ (e : ℕ) (q : Fin (p + 1) → MvPolynomial (Fin (Y.M + 1)) k) (c : K), c ≠ 0 ∧
      ∀ i, (q i).IsHomogeneous e ∧ aeval Y.x (q i) = c * f i := by
  choose a b hb hab using fun i => evalDistinct_4 Y (f i)
  let A : Fin (p + 1) → MvPolynomial (Fin (Y.M + 1)) k := fun i => a i * ∏ j ∈ Finset.univ.erase i, b j
  have hA : ∀ i, aeval Y.x (A i) = (∏ j, aeval Y.x (b j)) * f i := by
    intro i
    simp only [A, map_mul, map_prod, hab, ← Finset.mul_prod_erase _ (fun j => aeval Y.x (b j))
      (Finset.mem_univ i)]
    ring
  refine ⟨Finset.univ.sup fun i => (A i).totalDegree, fun i => evalDistinct_2 _ (A i), ∏ j, aeval Y.x (b j),
    Finset.prod_ne_zero_iff.mpr fun j _ => hb j, fun i => ⟨evalDistinctIsHomogeneous_2 _ _, ?_⟩⟩
  rw [aevalEqAlgebraMap_5 Y.x Y.x_zero _ (Finset.le_sup (f := fun i => (A i).totalDegree) (Finset.mem_univ i)), hA]

def mvPolynomialInProof_626 {n : ℕ} (μ : Polynomial k) (U V : MvPolynomial (Fin (n + 1)) k) :
    MvPolynomial (Fin (n + 1)) k :=
  ∑ i ∈ Finset.range (μ.natDegree + 1), C (μ.coeff i) * U ^ i * V ^ (μ.natDegree - i)

theorem mvPolynomialIsHomogeneous_30 {n e : ℕ} (μ : Polynomial k) {U V : MvPolynomial (Fin (n + 1)) k}
    (hU : U.IsHomogeneous e) (hV : V.IsHomogeneous e) :
    (mvPolynomialInProof_626 μ U V).IsHomogeneous (e * μ.natDegree) := by
  apply IsHomogeneous.sum
  intro i hi
  have hi : i ≤ μ.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h := ((isHomogeneous_C _ (μ.coeff i)).mul (hU.pow i)).mul (hV.pow (μ.natDegree - i))
  rwa [zero_add, ← mul_add, Nat.add_sub_cancel' hi] at h

theorem aevalIdentity_380 {n : ℕ} {A : Type} [Field A] [Algebra k A] (z : Fin (n + 1) → A) (μ : Polynomial k)
    (U V : MvPolynomial (Fin (n + 1)) k) (hV : aeval z V ≠ 0) :
    aeval z (mvPolynomialInProof_626 μ U V) = aeval z V ^ μ.natDegree * Polynomial.aeval (aeval z U / aeval z V) μ := by
  rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  simp only [mvPolynomialInProof_626, map_sum, map_mul, map_pow, aeval_C]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ μ.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpowImpl : aeval z V ^ μ.natDegree = aeval z V ^ (μ.natDegree - i) * aeval z V ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  rw [hpowImpl, Algebra.smul_def, div_pow]
  field_simp

theorem logBound_698 {Y : Model k K} (Δ : ModelCountSizeEqnData Y) {F : Type} [Field F] [NumberField F] [Algebra k F]
    (y : Fin (Y.M + 1) → F) (S : Finset (FinitePlace F)) (h : ∀ w, Δ.AevalEqnCondition y w → w ∈ S) :
    Δ.heightOneSpectrumValuation_4 y ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
  classical
  unfold ModelCountSizeEqnData.heightOneSpectrumValuation_4
  rw [finsum_cond_eq_sum_of_cond_iff _ (t := S.filter (Δ.AevalEqnCondition y))
    fun {w} _ => ⟨fun hb => Finset.mem_filter.mpr ⟨h w hb, hb⟩, fun hw => (Finset.mem_filter.mp hw).2⟩]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ => Real.log_natCast_nonneg _

end Arithmetic.BombieriLang.FinsumCondEqSumOfCondIffFiniteSetTheory

namespace Arithmetic.BombieriLang

open FinsumCondEqSumOfCondIffFiniteSetTheory

theorem succPiTensorProduct : ArithmeticCondition_389 := by
  intro hCompInProof_9 k K _ _ _ _ Y Δ p m τ f hf F _ _ _ S
  obtain ⟨hp, ⟨hValueNeZero_18, g, hg, hLe_66⟩, -⟩ := id hf
  let i₀ : Fin p := ⟨0, hp⟩
  let j : Fin (p + 1) := i₀.succ
  have rEqZero : f 0 ≠ 0 := by
    rintro h
    apply hValueNeZero_18
    simp [existsSubalgebraAlgebraicIndependent, h]
  have hT : (PiTensorProduct.tprod K fun _ => wedgeD k p τ : PluriForm k K p m) ≠ 0 := by
    rintro h
    apply hValueNeZero_18
    simp [existsSubalgebraAlgebraicIndependent, h]
  have hFEqMvPolynomial : f j = g i₀ * f 0 := by
    have h := hLe_66 i₀
    simp only [existsSubalgebraAlgebraicIndependent, smul_smul] at h
    exact smul_left_injective K hT h
  obtain ⟨e, q, c, hc, hq⟩ := mvPolynomialNeAeval_3 Y f
  obtain ⟨G, valuationLtOne, hG, hEvalNeZero, hC⟩ := hCompInProof_9 k K Y Δ p m e τ f q c hf hq 1 one_pos
  obtain ⟨C, hC⟩ := hC (finrank ℚ F)
  let B : ℝ := (1 + 1) * m * ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
    C * (1 + Real.log |(discr F : ℝ)|)
  let T := (finite_setOfPred_logHeight₁_le F B).toFinset
  refine ⟨G * q 0 * ∏ a ∈ T, mvPolynomialInProof_626 (minpoly k a) (q j) (q 0),
    valuationLtOne + e + ∑ a ∈ T, e * (minpoly k a).natDegree, ?_, ?_, ?_⟩
  · exact (hG.mul (hq 0).1).mul (IsHomogeneous.prod _ _ _ fun a _ => mvPolynomialIsHomogeneous_30 _ (hq j).1 (hq 0).1)
  · have h0 : aeval Y.x (q 0) ≠ 0 := by
      rw [(hq 0).2]
      exact mul_ne_zero hc rEqZero
    simp only [map_mul, map_prod]
    refine mul_ne_zero (mul_ne_zero hEvalNeZero h0) (Finset.prod_ne_zero_iff.mpr fun a _ => ?_)
    rw [aevalIdentity_380 Y.x _ _ _ h0]
    refine mul_ne_zero (pow_ne_zero _ h0) fun h => ?_
    have ha : IsIntegral k a := (Algebra.IsIntegral.isIntegral (R := ℚ) a).tower_top
    have infinitePlaceInProof_41 : aeval Y.x (q j) / aeval Y.x (q 0) = g i₀ := by
      rw [(hq j).2, (hq 0).2, hFEqMvPolynomial]
      field_simp
    rw [infinitePlaceInProof_41] at h
    exact hg.transcendental i₀ ⟨minpoly k a, minpoly.ne_zero ha, h⟩
  · intro y hy hUnivGtGood
    by_contra hNeInProof
    simp only [map_mul, map_prod] at hNeInProof
    have polynomialEval_19 : aeval y G ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hNeInProof)
    have h0 : aeval y (q 0) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hNeInProof)
    have hprodImpl := right_ne_zero_of_mul hNeInProof
    let a := aeval y (q j) / aeval y (q 0)
    have carrierInProof_15 : Height.logHeight₁ a ≤ B := by
      have hsub : (fun i => aeval y (q i)) ∘ ![j, 0] = ![aeval y (q j), aeval y (q 0)] := by
        ext i
        fin_cases i <;> rfl
      have h1 := Height.logHeight_comp_le ![j, 0] fun i => aeval y (q i)
      rw [hsub, ← Height.logHeight₁_div_eq_logHeight] at h1
      have h2 := hC F rfl y hy polynomialEval_19
      have h3 := logBound_698 Δ y S hUnivGtGood
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (1 + 1) * m)
      simp only [B]
      linarith
    have ha : a ∈ T := (Set.Finite.mem_toFinset _).mpr carrierInProof_15
    apply Finset.prod_ne_zero_iff.mp hprodImpl a ha
    rw [aevalIdentity_380 y _ _ _ h0, minpoly.aeval, mul_zero]

end Arithmetic.BombieriLang
