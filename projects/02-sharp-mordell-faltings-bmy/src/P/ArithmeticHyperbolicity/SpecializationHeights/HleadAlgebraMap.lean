import P.ArithmeticHyperbolicity.SpecializationHeights.ArithmeticCondition
import P.ArithmeticHyperbolicity.SpecializationHeights.LogHeightLeTotalWeight
import P.ArithmeticHyperbolicity.SpecializationHeights.Pull

noncomputable section

open MvPolynomial Arithmetic.V NumberField Module Height

namespace Arithmetic.BombieriLang.NatDegreePosOfAevalRootAdmissibleTheory

open LastTotalWeightTheory

variable {K ι : Type} [Field K]

theorem mvPolynomialIdentity_65 (R : MvPolynomial ι ℚ) :
    ∃ (n : ℕ) (P : MvPolynomial ι ℤ), n ≠ 0 ∧ map (algebraMap ℤ ℚ) P = C (n : ℚ) * R := by
  induction R using MvPolynomial.induction_on with
  | C q =>
    refine ⟨q.den, C q.num, q.den_nz, ?_⟩
    rw [map_C, ← map_mul, eq_intCast, Rat.den_mul_eq_num]
  | add p r hp hr =>
    obtain ⟨n₁, P₁, hn₁, h₁⟩ := hp
    obtain ⟨n₂, P₂, hn₂, h₂⟩ := hr
    refine ⟨n₁ * n₂, C (n₂ : ℤ) * P₁ + C (n₁ : ℤ) * P₂, mul_ne_zero hn₁ hn₂, ?_⟩
    simp only [map_add, map_mul, h₁, h₂, map_natCast, Nat.cast_mul]
    ring
  | mul_X p i hp =>
    obtain ⟨n, P, hn, h⟩ := hp
    exact ⟨n, P * X i, hn, by rw [map_mul, h, map_X, mul_assoc]⟩

variable [CharZero K] (g : ι → K)

theorem aevalDistinct_39 {x : K} (hx : x ∈ IntermediateField.adjoin ℚ (Set.range g)) :
    ∃ P Q : MvPolynomial ι ℤ, aeval g Q ≠ 0 ∧ x * aeval g Q = aeval g P := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_range_iff ℚ g x).mp hx
  by_cases hs : aeval g s = 0
  · exact ⟨0, 1, by simp, by simp [hs]⟩
  obtain ⟨n, P, hn, hP⟩ := mvPolynomialIdentity_65 r
  obtain ⟨m, Q, hm, hQ⟩ := mvPolynomialIdentity_65 s
  have ePImpl : aeval g P = n * aeval g r := by
    rw [← aeval_map_algebraMap ℚ, hP, map_mul, aeval_C, map_natCast]
  have eQImpl : aeval g Q = m * aeval g s := by
    rw [← aeval_map_algebraMap ℚ, hQ, map_mul, aeval_C, map_natCast]
  refine ⟨C (m : ℤ) * P, C (n : ℤ) * Q, ?_, ?_⟩
  · rw [map_mul, aeval_C, eQImpl]
    simp [hn, hm, hs]
  · rw [map_mul, map_mul, aeval_C, aeval_C, ePImpl, eQImpl]
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast]
    field_simp

theorem mvPolynomialEqAlgebraMap (s : Finset K)
    (hs : ∀ x ∈ s, x ∈ IntermediateField.adjoin ℚ (Set.range g)) :
    ∃ Q : MvPolynomial ι ℤ, aeval g Q ≠ 0 ∧ ∀ x ∈ s, ∃ P : MvPolynomial ι ℤ, x * aeval g Q = aeval g P := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨Q, hQ, hP⟩ := ih fun y hy => hs y (Finset.mem_insert_of_mem hy)
    obtain ⟨P₁, Q₁, hQ₁, hx⟩ := aevalDistinct_39 g (hs x (Finset.mem_insert_self x s))
    refine ⟨Q * Q₁, by rw [map_mul]; exact mul_ne_zero hQ hQ₁, fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ⟨P₁ * Q, by rw [map_mul, map_mul, ← hx]; ring⟩
    · obtain ⟨P, hP'⟩ := hP y hy
      exact ⟨P * Q₁, by rw [map_mul, map_mul, ← hP']; ring⟩

theorem mvPolynomialNeAeval_13 {a : K} (ha : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range g)) a) :
    ∃ (N : ℕ) (R : Fin (N + 2) → MvPolynomial ι ℤ), aeval g (R (Fin.last _)) ≠ 0 ∧
      ∑ j, aeval g (R j) * a ^ (j : ℕ) = 0 := by
  classical
  set L := IntermediateField.adjoin ℚ (Set.range g)
  obtain ⟨q, hq0Impl, hqa⟩ := ha
  have hdegImpl : 0 < q.natDegree :=
    Polynomial.natDegree_pos_of_aeval_root hq0Impl hqa fun b hb => Subtype.ext (by simpa using hb)
  obtain ⟨N, hN⟩ : ∃ N, q.natDegree = N + 1 := ⟨q.natDegree - 1, by omega⟩
  obtain ⟨Q, hQ, hP⟩ := mvPolynomialEqAlgebraMap g (Finset.univ.image fun j : Fin (N + 2) => ((q.coeff j : L) : K))
    (by
      simp only [Finset.mem_image]
      rintro _ ⟨j, -, rfl⟩
      exact (q.coeff j).2)
  choose R hR using fun j : Fin (N + 2) => hP _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  refine ⟨N, R, ?_, ?_⟩
  · rw [← hR]
    refine mul_ne_zero ?_ hQ
    have : q.coeff (N + 1) ≠ 0 := by
      rw [← hN]
      exact Polynomial.leadingCoeff_ne_zero.mpr hq0Impl
    simpa using this
  · simp_rw [← hR]
    rw [Polynomial.aeval_eq_sum_range, hN, Finset.sum_range (fun i => q.coeff i • a ^ i)] at hqa
    calc ∑ j : Fin (N + 2), ((q.coeff j : L) : K) * aeval g Q * a ^ (j : ℕ)
        = aeval g Q * ∑ j : Fin (N + 2), q.coeff j • a ^ (j : ℕ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Algebra.smul_def]
          change _ = aeval g Q * (((q.coeff j : L) : K) * a ^ (j : ℕ))
          ring
      _ = 0 := by rw [hqa, mul_zero]

omit [CharZero K] in
theorem aevalIdentity_877 {F : Type} [Field F] (z : PointImpl K F) {σ : Type} (y : σ → K) (hy : ∀ i, y i ∈ z.A)
    (R : MvPolynomial σ ℤ) : aeval y R ∈ z.A ∧ z.val (aeval y R) = aeval (fun i => z.val (y i)) R := by
  induction R using MvPolynomial.induction_on with
  | C n =>
    rw [aeval_C, aeval_C, algebraMap_int_eq, eq_intCast, eq_intCast]
    have hn : (n : K) ∈ z.A := intCast_mem z.A n
    have e : (⟨(n : K), hn⟩ : z.A) = (n : z.A) := Subtype.ext (by simp)
    exact ⟨hn, by rw [pointEq z hn, e, map_intCast]⟩
  | add p r hp hr =>
    simp only [map_add]
    exact ⟨z.A.add_mem hp.1 hr.1, by rw [addNePadicValRat z hp.1 hr.1, hp.2, hr.2]⟩
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    exact ⟨z.A.mul_mem hp.1 (hy i), by rw [algebraMapInProof_2 z hp.1 (hy i), hp.2]⟩

omit [CharZero K] in
theorem logHeightLeFinrank_28 [Fintype ι] {F : Type} [Field F] [NumberField F] (z : PointImpl K F) (hg : ∀ i, g i ∈ z.A)
    (P : MvPolynomial ι ℤ) {A E : ℝ} (hE : 0 ≤ E)
    (hMulLeExp_5 : ∀ (F : Type) [Field F] [CharZero F] [AdmissibleAbsValues F] (y : ι → F),
      logHeight₁ (aeval y (map (algebraMap ℤ ℚ) P)) ≤ totalWeight F * A + E * ∑ i, logHeight₁ (y i)) :
    logHeight₁ (z.val (aeval g P)) ≤ (|A| + E) * (finrank ℚ F + ∑ i, logHeight₁ (z.val (g i))) := by
  rw [(aevalIdentity_877 z g hg P).2, ← aeval_map_algebraMap ℚ]
  refine (hMulLeExp_5 F _).trans ?_
  rw [totalWeight_eq_finrank]
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hS : 0 ≤ ∑ i, logHeight₁ (z.val (g i)) := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self A) hd, mul_nonneg (abs_nonneg A) hS, mul_nonneg hE hd]

end Arithmetic.BombieriLang.NatDegreePosOfAevalRootAdmissibleTheory

namespace Arithmetic.BombieriLang

open NatDegreePosOfAevalRootAdmissibleTheory LastTotalWeightTheory

theorem hleadAlgebraMap : CharZeroIsAlgebraicCondition_2 := by
  classical
  intro K ι _ _ _ g G₀ hG₀
  choose N R hlead hrel using fun a : G₀ => mvPolynomialNeAeval_13 g (hG₀ a a.2)
  choose A E hE hMulLeExp_5 using fun (a : G₀) (j : Fin (N a + 2)) =>
    logHeightLeTotalWeight_3 (map (algebraMap ℤ ℚ) (R a j))
  set h : MvPolynomial ι ℤ := ∏ a : G₀, R a (Fin.last _) with hh
  obtain ⟨A₀, E₀, distInProof_12, hAlgebraMap_15⟩ := logHeightLeTotalWeight_3 (map (algebraMap ℤ ℚ) h)
  set MatrixConditionCondition : G₀ → ℝ := fun a => Real.log (N a + 1) + ∑ j, (|A a j| + E a j)
  have arithmeticSubmoduleMatrix_87 : ∀ a, 0 ≤ MatrixConditionCondition a := fun a =>
    add_nonneg (Real.log_nonneg (by linarith [(Nat.cast_nonneg (N a) : (0 : ℝ) ≤ N a)]))
      (Finset.sum_nonneg fun j _ => add_nonneg (abs_nonneg _) (hE a j))
  have hC₀ : 0 ≤ |A₀| + E₀ := add_nonneg (abs_nonneg _) distInProof_12
  have hle : ∀ a, MatrixConditionCondition a ≤ (|A₀| + E₀) + ∑ b, MatrixConditionCondition b := fun a => by
    have := Finset.single_le_sum (f := MatrixConditionCondition) (fun b _ => arithmeticSubmoduleMatrix_87 b) (Finset.mem_univ a)
    linarith
  have listHeightLog : aeval g h ≠ 0 := by
    rw [hh, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun a _ => hlead a
  refine ⟨h, (|A₀| + E₀) + ∑ a, MatrixConditionCondition a, listHeightLog, ?_⟩
  intro F _ _ z hg hHV_51 x hx hxA
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hS : 0 ≤ ∑ i, logHeight₁ (z.val (g i)) := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have hD : 0 ≤ (finrank ℚ F : ℝ) + ∑ i, logHeight₁ (z.val (g i)) := add_nonneg hd hS
  have hmem : ∀ P : MvPolynomial ι ℤ, aeval g P ∈ z.A := fun P => (aevalIdentity_877 z g hg P).1
  have hDegIdentity_2 : z.val (aeval g h) ≠ 0 := valuationNeZero z listHeightLog (hmem h) hHV_51
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · have e : z.val (aeval g h)⁻¹ = (z.val (aeval g h))⁻¹ := by
      refine eq_inv_of_mul_eq_one_right ?_
      rw [← algebraMapInProof_2 z (hmem h) hHV_51, mul_inv_cancel₀ listHeightLog, valuationEqOne]
    rw [e, logHeight₁_inv]
    have h1 := logHeightLeFinrank_28 g z hg h distInProof_12 hAlgebraMap_15
    have h2 := mul_le_mul_of_nonneg_right (Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) => arithmeticSubmoduleMatrix_87 b) hD
    nlinarith
  · set a : G₀ := ⟨x, hx⟩
    have hc : ∀ j, aeval g (R a j) ∈ z.A := fun j => hmem _
    have hEvalIdentity_2 := sumEqZero_10 z _ x hc hxA (hrel a)
    have hCoeffNeHlead : z.val (aeval g (R a (Fin.last _))) ≠ 0 := by
      have e : aeval g h = aeval g (R a (Fin.last _)) * aeval g (∏ b ∈ Finset.univ.erase a, R b (Fin.last _)) := by
        rw [hh, ← map_mul, Finset.mul_prod_erase Finset.univ (fun b => R b (Fin.last (N b + 1))) (Finset.mem_univ a)]
      rw [e, algebraMapInProof_2 z (hc _) (hmem _)] at hDegIdentity_2
      exact left_ne_zero_of_mul hDegIdentity_2
    have h1 := logHeightLeTotalWeight _ _ hCoeffNeHlead hEvalIdentity_2
    have h2 := heightBound_2 fun j => z.val (aeval g (R a j))
    have h3 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => logHeightLeFinrank_28 g z hg (R a j) (hE a j) (hMulLeExp_5 a j)
    rw [← Finset.sum_mul] at h3
    rw [totalWeight_eq_finrank] at h1
    have h4 : (finrank ℚ F : ℝ) * Real.log (N a + 1) ≤
        Real.log (N a + 1) * ((finrank ℚ F : ℝ) + ∑ i, logHeight₁ (z.val (g i))) := by
      have := Real.log_nonneg (by linarith [(Nat.cast_nonneg (N a) : (0 : ℝ) ≤ N a)] : (1 : ℝ) ≤ N a + 1)
      nlinarith
    have h5 := mul_le_mul_of_nonneg_right (hle a) hD
    have h6Impl : MatrixConditionCondition a = Real.log (N a + 1) + ∑ j, (|A a j| + E a j) := rfl
    rw [h6Impl, add_mul] at h5
    linarith

end Arithmetic.BombieriLang
