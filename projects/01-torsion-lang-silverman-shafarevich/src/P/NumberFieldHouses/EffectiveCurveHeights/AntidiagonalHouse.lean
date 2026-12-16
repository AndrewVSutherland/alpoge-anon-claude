import P.NumberFieldHouses.EffectiveCurveHeights.NumberFieldMvPolynomialCondition

noncomputable section
namespace Arithmetic.D
open Polynomial NumberField

variable {F : Type} [Field F] [NumberField F]

private theorem houseNonneg_5 (x : 𝓞 F) : 0 ≤ house (x : F) := by
  unfold house
  exact norm_nonneg _

private theorem houseEqZero_4 : house ((0 : 𝓞 F) : F) = 0 := by
  rw [show ((0 : 𝓞 F) : F) = 0 from map_zero (algebraMap (𝓞 F) F)]
  unfold house
  simp

private theorem houseLeOne_3 : house ((1 : 𝓞 F) : F) ≤ 1 := by
  rw [show ((1 : 𝓞 F) : F) = 1 from map_one (algebraMap (𝓞 F) F)]
  unfold house
  rw [map_one]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => ?_)
  simp

private theorem houseBound_37 (x y : 𝓞 F) : house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
  rw [show ((x + y : 𝓞 F) : F) = (x : F) + (y : F) from map_add (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_add]
  exact norm_add_le _ _

private theorem houseBound_33 (x y : 𝓞 F) : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
  rw [show ((x * y : 𝓞 F) : F) = (x : F) * (y : F) from map_mul (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

private theorem houseIdentity_10 (x : 𝓞 F) : house ((-x : 𝓞 F) : F) = house (x : F) := by
  rw [show ((-x : 𝓞 F) : F) = -(x : F) from map_neg (algebraMap (𝓞 F) F) x]
  unfold house
  rw [map_neg, norm_neg]

private theorem houseBound_29 {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) :
    house (((∑ i ∈ s, f i : 𝓞 F)) : F) ≤ ∑ i ∈ s, house ((f i : 𝓞 F) : F) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [houseEqZero_4]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (houseBound_37 _ _).trans (by linarith)

private theorem houseBound_40 (n : ℕ) (x : 𝓞 F) : house (((n • x : 𝓞 F)) : F) ≤ n * house (x : F) := by
  induction n with
  | zero => rw [zero_nsmul, houseEqZero_4]; simp
  | succ n ih =>
    rw [succ_nsmul]
    refine (houseBound_37 _ _).trans ?_
    rw [Nat.cast_succ]
    linarith

def HouseFilterRangeCondition (P : (𝓞 F)[X][X]) (B : ℝ) : Prop := ∀ e : ℕ × ℕ, house ((filterRange P e : 𝓞 F) : F) ≤ B

theorem HouseFilterRangeCondition.mono {P : (𝓞 F)[X][X]} {B B' : ℝ} (h : HouseFilterRangeCondition P B) (hB : B ≤ B') : HouseFilterRangeCondition P B' :=
  fun e => (h e).trans hB

theorem HouseFilterRangeCondition.valueNonneg_3 {P : (𝓞 F)[X][X]} {B : ℝ} (h : HouseFilterRangeCondition P B) : 0 ≤ B :=
  (houseNonneg_5 _).trans (h (0, 0))

theorem HouseFilterRangeCondition.add {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : HouseFilterRangeCondition P B) (hQ : HouseFilterRangeCondition Q C) :
    HouseFilterRangeCondition (P + Q) (B + C) := fun e => by
  unfold filterRange
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  exact (houseBound_37 _ _).trans (add_le_add (hP e) (hQ e))

theorem HouseFilterRangeCondition.existsCharZeroIsAlgClosed {P : (𝓞 F)[X][X]} {B : ℝ} (hP : HouseFilterRangeCondition P B) : HouseFilterRangeCondition (-P) B := fun e => by
  unfold filterRange
  rw [Polynomial.coeff_neg, Polynomial.coeff_neg, houseIdentity_10]
  exact hP e

theorem HouseFilterRangeCondition.intermediateFieldGt {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : HouseFilterRangeCondition P B) (hQ : HouseFilterRangeCondition Q C) :
    HouseFilterRangeCondition (P - Q) (B + C) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.existsCharZeroIsAlgClosed

private theorem hasAntidiagonalLeAdd (i A : ℕ) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, (if x.1 ≤ A then (1 : ℝ) else 0) ≤ A + 1 := by
  rw [Finset.sum_boole]
  have h : ((Finset.HasAntidiagonal.antidiagonal i).filter (fun x => x.1 ≤ A)).card ≤ (Finset.range (A + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun x => x.1) ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_range] at hx ⊢
      omega
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
      exact Prod.ext hxy (by simp only at hxy; omega)
  rw [Finset.card_range] at h
  exact_mod_cast h

private theorem hasAntidiagonalNonneg (i A : ℕ) :
    0 ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, (if x.1 ≤ A then (1 : ℝ) else 0) :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num

theorem HouseFilterRangeCondition.mul {P Q : (𝓞 F)[X][X]} {A T : ℕ} {B C : ℝ} (prodMulDistribHprod : NatDegreeCoeffCondition_4 A T P) (hP : HouseFilterRangeCondition P B)
    (hQ : HouseFilterRangeCondition Q C) : HouseFilterRangeCondition (P * Q) ((A + 1) * (T + 1) * (B * C)) := by
  rintro ⟨i, j⟩
  have hB := hP.valueNonneg_3
  have hC := hQ.valueNonneg_3
  have htermImpl : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i, ∀ y ∈ Finset.HasAntidiagonal.antidiagonal j,
      house ((((P.coeff x.1).coeff y.1 * (Q.coeff x.2).coeff y.2 : 𝓞 F)) : F) ≤
        (if x.1 ≤ A then (1 : ℝ) else 0) * (if y.1 ≤ T then (1 : ℝ) else 0) * (B * C) := by
    intro x _ y _
    by_cases hx : x.1 ≤ A
    · by_cases hy : y.1 ≤ T
      · rw [if_pos hx, if_pos hy, one_mul, one_mul]
        exact (houseBound_33 _ _).trans
          (mul_le_mul (hP (x.1, y.1)) (hQ (x.2, y.2)) (houseNonneg_5 _) hB)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (prodMulDistribHprod.2 x.1) (not_le.1 hy)), zero_mul,
          houseEqZero_4, if_neg hy]
        simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt prodMulDistribHprod.1 (not_le.1 hx)), Polynomial.coeff_zero,
        zero_mul, houseEqZero_4, if_neg hx]
      simp
  unfold filterRange
  simp only [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
  calc _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal j,
        house ((((P.coeff x.1).coeff y.1 * (Q.coeff x.2).coeff y.2 : 𝓞 F)) : F) :=
        (houseBound_29 _ _).trans (Finset.sum_le_sum fun x _ => houseBound_29 _ _)
    _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal j,
        (if x.1 ≤ A then (1 : ℝ) else 0) * (if y.1 ≤ T then (1 : ℝ) else 0) * (B * C) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => htermImpl x hx y hy
    _ = (∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, (if x.1 ≤ A then (1 : ℝ) else 0)) *
        (∑ y ∈ Finset.HasAntidiagonal.antidiagonal j, (if y.1 ≤ T then (1 : ℝ) else 0)) * (B * C) := by
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul (mul_le_mul (hasAntidiagonalLeAdd i A) (hasAntidiagonalLeAdd j T)
          (hasAntidiagonalNonneg j T) (by positivity)) le_rfl (mul_nonneg hB hC) (by positivity)

theorem coeffEqDerivative_3 {R : Type} [CommRing R] (u : R[X][X]) (i : ℕ) : (valueNonnegUnfold_3 u).coeff i = derivative (u.coeff i) := by
  classical
  simp only [valueNonnegUnfold_3, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Polynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · push_neg at h
    rw [h, derivative_zero]

theorem HouseFilterRangeCondition.derivPowerSeries {P : (𝓞 F)[X][X]} {A T : ℕ} {B : ℝ} (prodMulDistribHprod : NatDegreeCoeffCondition_4 A T P) (hP : HouseFilterRangeCondition P B) :
    HouseFilterRangeCondition (Polynomial.derivative P) (A * B) := by
  rintro ⟨i, j⟩
  have hB := hP.valueNonneg_3
  unfold filterRange
  simp only
  rw [Polynomial.coeff_derivative]
  by_cases hi : i + 1 ≤ A
  · rw [show P.coeff (i + 1) * ((i : (𝓞 F)[X]) + 1) = (i + 1) • P.coeff (i + 1) by
      rw [nsmul_eq_mul]; push_cast; ring, Polynomial.coeff_smul]
    exact (houseBound_40 _ _).trans
      (mul_le_mul (by exact_mod_cast hi) (hP (i + 1, j)) (houseNonneg_5 _) (Nat.cast_nonneg _))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt prodMulDistribHprod.1 (by omega)), zero_mul,
      Polynomial.coeff_zero, houseEqZero_4]
    exact mul_nonneg (Nat.cast_nonneg _) hB

theorem HouseFilterRangeCondition.valueNonnegUnfold_3 {P : (𝓞 F)[X][X]} {A T : ℕ} {B : ℝ} (prodMulDistribHprod : NatDegreeCoeffCondition_4 A T P) (hP : HouseFilterRangeCondition P B) :
    HouseFilterRangeCondition (valueNonnegUnfold_3 P) (T * B) := by
  rintro ⟨i, j⟩
  have hB := hP.valueNonneg_3
  unfold filterRange
  simp only
  rw [coeffEqDerivative_3, Polynomial.coeff_derivative]
  by_cases hj : j + 1 ≤ T
  · rw [show (P.coeff i).coeff (j + 1) * ((j : 𝓞 F) + 1) = (j + 1) • (P.coeff i).coeff (j + 1) by
      rw [nsmul_eq_mul]; push_cast; ring]
    exact (houseBound_40 _ _).trans
      (mul_le_mul (by exact_mod_cast hj) (hP (i, j + 1)) (houseNonneg_5 _) (Nat.cast_nonneg _))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (prodMulDistribHprod.2 i) (by omega)), zero_mul,
      houseEqZero_4]
    exact mul_nonneg (Nat.cast_nonneg _) hB

section Box
variable {R : Type} [CommRing R]

theorem NatDegreeCoeffCondition_4.mono {A T A' T' : ℕ} {u : R[X][X]} (h : NatDegreeCoeffCondition_4 A T u) (hA : A ≤ A') (hT : T ≤ T') :
    NatDegreeCoeffCondition_4 A' T' u :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩

theorem NatDegreeCoeffCondition_4.derivPowerSeries {A T : ℕ} {u : R[X][X]} (h : NatDegreeCoeffCondition_4 A T u) : NatDegreeCoeffCondition_4 A T (Polynomial.derivative u) := by
  refine ⟨(Polynomial.natDegree_derivative_le u).trans (by have := h.1; omega), fun i => ?_⟩
  rw [Polynomial.coeff_derivative, show u.coeff (i + 1) * ((i : R[X]) + 1) = (i + 1) • u.coeff (i + 1) by
    rw [nsmul_eq_mul]; push_cast; ring]
  exact (Polynomial.natDegree_smul_le _ _).trans (h.2 _)

theorem NatDegreeCoeffCondition_4.valueNonnegUnfold_3 {A T : ℕ} {u : R[X][X]} (h : NatDegreeCoeffCondition_4 A T u) : NatDegreeCoeffCondition_4 A T (valueNonnegUnfold_3 u) := by
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_, fun i => ?_⟩
  · rw [coeffEqDerivative_3, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h.1 (by exact_mod_cast hi)),
      Polynomial.derivative_zero]
  · rw [coeffEqDerivative_3]
    exact (Polynomial.natDegree_derivative_le _).trans (by have := h.2 i; omega)

theorem polynomialNatDegreeMonomialLe (e : ℕ × ℕ) : NatDegreeCoeffCondition_4 e.1 e.2 (monomialInProof_4 e : R[X][X]) := by
  refine ⟨Polynomial.natDegree_monomial_le _, fun i => ?_⟩
  simp only [monomialInProof_4, Polynomial.coeff_monomial]
  split_ifs
  · exact Polynomial.natDegree_monomial_le _
  · simp

theorem ltSuccIffFinProdFinEquivLe {A T : ℕ} (k : Fin ((A + 1) * (T + 1))) : (finProdFinEquivInProof_4 A T k).1 ≤ A ∧ (finProdFinEquivInProof_4 A T k).2 ≤ T :=
  ⟨Nat.lt_succ_iff.1 (finProdFinEquiv.symm k).1.isLt, Nat.lt_succ_iff.1 (finProdFinEquiv.symm k).2.isLt⟩

theorem filterRangeEqCoeff_2 (G : (MvPolynomial (Fin 2) R)[X]) (i j : ℕ) :
    filterRange (mvPolynomialAeval_9 G) (i, j) = ∑ m ∈ (G.coeff i).support, if j = m 1 then (G.coeff i).coeff m else 0 := by
  simp only [filterRange, mvPolynomialAeval_9, Polynomial.coeff_map]
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two, Polynomial.coeff_C_mul_X_pow, Polynomial.algebraMap_eq]

theorem MvPolynomialMonicMonicWittVectorData.szpiroConjectureEqRoot {a N i : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : MvPolynomialMonicMonicWittVectorData a N G) {m : Fin 2 →₀ ℕ}
    (hm : m ∈ (G.coeff i).support) : i ≤ N ∧ m 0 + m 1 = a * (N - i) := by
  by_cases hi : i ≤ N
  · refine ⟨hi, ?_⟩
    have h1 := hG.hom i hi (MvPolynomial.mem_support_iff.1 hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h1
    simpa [Fin.sum_univ_two] using h1
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)] at hm
    simp at hm

theorem MvPolynomialMonicMonicWittVectorData.polynomialNatDegreeMapLe {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : MvPolynomialMonicMonicWittVectorData a N G) :
    NatDegreeCoeffCondition_4 N (a * N) (mvPolynomialAeval_9 G) := by
  refine ⟨(Polynomial.natDegree_map_le).trans hG.deg.le, fun i => ?_⟩
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_
  have := filterRangeEqCoeff_2 G i j
  simp only [filterRange] at this
  rw [this]
  refine Finset.sum_eq_zero fun m hm => if_neg fun hjm => ?_
  obtain ⟨-, h⟩ := hG.szpiroConjectureEqRoot hm
  have : a * (N - i) ≤ a * N := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have : (a * N : ℕ) < j := by exact_mod_cast hj
  omega

end Box

theorem filterRangePolynomial (e : ℕ × ℕ) : HouseFilterRangeCondition (monomialInProof_4 e : (𝓞 F)[X][X]) 1 := by
  rintro ⟨i, j⟩
  simp only [filterRange, monomialInProof_4, Polynomial.coeff_monomial]
  by_cases h1 : e.1 = i
  · rw [if_pos h1, Polynomial.coeff_monomial]
    split_ifs
    · exact houseLeOne_3
    · rw [houseEqZero_4]
      norm_num
  · rw [if_neg h1, Polynomial.coeff_zero, houseEqZero_4]
    norm_num

theorem MvPolynomialMonicMonicWittVectorData.expInProof_120 {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} {Λ : ℝ} (hG : MvPolynomialMonicMonicWittVectorData a N G)
    (hΛ : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) :
    HouseFilterRangeCondition (mvPolynomialAeval_9 G) (Real.exp Λ) := by
  classical
  rintro ⟨i, j⟩
  rw [filterRangeEqCoeff_2]
  refine (houseBound_29 _ _).trans ?_
  have hle : ∀ m, house ((((G.coeff i).coeff m : 𝓞 F)) : F) ≤ Real.exp Λ := fun m =>
    (le_max_right _ _).trans
      ((Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).1 (hΛ i m))
  have hcard : ((G.coeff i).support.filter (fun m => j = m 1)).card ≤ 1 := by
    refine Finset.card_le_one.2 fun m hm m' hm' => ?_
    rw [Finset.mem_filter] at hm hm'
    have h1 := (hG.szpiroConjectureEqRoot hm.1).2
    have h2 := (hG.szpiroConjectureEqRoot hm'.1).2
    have h3 := hm.2
    have h4 := hm'.2
    ext k
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue]
      omega
    · simp only [Fin.mk_one, Fin.isValue]
      omega
  calc ∑ m ∈ (G.coeff i).support, house (((if j = m 1 then (G.coeff i).coeff m else 0 : 𝓞 F)) : F)
      = ∑ m ∈ (G.coeff i).support.filter (fun m => j = m 1), house ((((G.coeff i).coeff m : 𝓞 F)) : F) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs
        · rfl
        · exact houseEqZero_4
    _ ≤ ∑ _m ∈ (G.coeff i).support.filter (fun m => j = m 1), Real.exp Λ := Finset.sum_le_sum fun m _ => hle m
    _ = ((G.coeff i).support.filter (fun m => j = m 1)).card * Real.exp Λ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 * Real.exp Λ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.exp_pos _).le
    _ = Real.exp Λ := one_mul _

private theorem powBoundInProof_1070 {n m B K : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (hK : K = 64 * (n + 1) ^ 6 * (m + 1) ^ 4) :
    4 * ((n + 1) * (m + 1)) ^ 2 * n ^ 2 * m * B ^ 2 ≤ K * B ^ 2 := by
  have hx : 1 ≤ n + 1 := by linarith
  have hy : 1 ≤ m + 1 := by linarith
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg B)
  calc 4 * ((n + 1) * (m + 1)) ^ 2 * n ^ 2 * m ≤ 4 * ((n + 1) * (m + 1)) ^ 2 * (n + 1) ^ 2 * (m + 1) := by
        gcongr <;> linarith
    _ = 4 * ((n + 1) ^ 4 * (m + 1) ^ 3) := by ring
    _ ≤ 64 * ((n + 1) ^ 6 * (m + 1) ^ 4) :=
        mul_le_mul (by norm_num) (mul_le_mul (pow_le_pow_right₀ hx (by norm_num))
          (pow_le_pow_right₀ hy (by norm_num)) (by positivity) (by positivity)) (by positivity) (by norm_num)
    _ = K := by rw [hK]; ring

private theorem addLePow_124 {n m B K : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (hB : 1 ≤ B)
    (hK : K = 64 * (n + 1) ^ 6 * (m + 1) ^ 4) : (n + 1) * (m + 1) * ((n + 1) * B) ≤ K * B ^ 2 := by
  have hx : 1 ≤ n + 1 := by linarith
  have hy : 1 ≤ m + 1 := by linarith
  calc (n + 1) * (m + 1) * ((n + 1) * B) = (n + 1) ^ 2 * (m + 1) * B := by ring
    _ ≤ 64 * (n + 1) ^ 6 * (m + 1) ^ 4 * B ^ 2 := by
        have h1 : (n + 1) ^ 2 ≤ (n + 1) ^ 6 := pow_le_pow_right₀ hx (by norm_num)
        have h2 : m + 1 ≤ (m + 1) ^ 4 := by
          calc m + 1 = (m + 1) ^ 1 := (pow_one _).symm
            _ ≤ (m + 1) ^ 4 := pow_le_pow_right₀ hy (by norm_num)
        have h3 : B ≤ B ^ 2 := by nlinarith
        have h4 : (n + 1) ^ 2 * (m + 1) * B ≤ (n + 1) ^ 6 * (m + 1) ^ 4 * B ^ 2 :=
          mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by linarith) (by positivity)
        nlinarith [h4, show (0 : ℝ) ≤ (n + 1) ^ 6 * (m + 1) ^ 4 * B ^ 2 by positivity]
    _ = K * B ^ 2 := by rw [hK]

private theorem logBound_581 {h K Λ : ℝ} (hK : 1 ≤ K) (hΛ : 0 ≤ Λ) (hh : h ≤ K * Real.exp Λ ^ 2) :
    Real.log (max 1 h) ≤ 2 * Λ + Real.log K := by
  have hE : 1 ≤ Real.exp Λ ^ 2 := one_le_pow₀ (Real.one_le_exp hΛ)
  have h1 : 1 ≤ K * Real.exp Λ ^ 2 := one_le_mul_of_one_le_of_one_le hK hE
  calc Real.log (max 1 h) ≤ Real.log (K * Real.exp Λ ^ 2) :=
        Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le h1 hh)
    _ = 2 * Λ + Real.log K := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
        push_cast
        ring

theorem hcoefExp : NumberFieldMvPolynomialCondition_99 := by
  intro a N F _ _ matrixSubmoduleZMod Λ hΛ hG hcoefImpl
  have hB : 1 ≤ Real.exp Λ := Real.one_le_exp hΛ
  have hK1 : (1 : ℝ) ≤ (arithmeticInProof_36 a N : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (by unfold arithmeticInProof_36; positivity)
  have hK : (arithmeticInProof_36 a N : ℝ) = 64 * ((N : ℝ) + 1) ^ 6 * (((a * N : ℕ) : ℝ) + 1) ^ 4 := by
    unfold arithmeticInProof_36
    push_cast
    ring
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ ((a * N : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnn : (N : ℝ) ≤ N + 1 := by linarith
  have prodMulDistribHprod : NatDegreeCoeffCondition_4 N (a * N) (mvPolynomialAeval_9 matrixSubmoduleZMod) := hG.polynomialNatDegreeMapLe
  have hG0Impl : HouseFilterRangeCondition (mvPolynomialAeval_9 matrixSubmoduleZMod) (Real.exp Λ) := hG.expInProof_120 hcoefImpl
  have hAntidiagonal := prodMulDistribHprod.derivPowerSeries
  have hg := hG0Impl.derivPowerSeries prodMulDistribHprod
  have hAntidiagonal_2 := prodMulDistribHprod.valueNonnegUnfold_3
  have ht := hG0Impl.valueNonnegUnfold_3 prodMulDistribHprod
  have hMonomialIdentity_5 : ∀ A k, A ≤ N → NatDegreeCoeffCondition_4 N (a * N) (monomialInProof_4 (finProdFinEquivInProof_4 A (a * N) k) : (𝓞 F)[X][X]) := fun A k hA =>
    (polynomialNatDegreeMonomialLe _).mono ((ltSuccIffFinProdFinEquivLe k).1.trans hA) (ltSuccIffFinProdFinEquivLe k).2
  have hlinImpl : (N + 1 : ℝ) * (((a * N : ℕ) : ℝ) + 1) * ((N + 1) * Real.exp Λ) ≤
      (arithmeticInProof_36 a N : ℝ) * Real.exp Λ ^ 2 := addLePow_124 hn hm hB hK
  have hstepImpl : ∀ c : ℝ, 0 ≤ c → c ≤ N + 1 →
      (N + 1 : ℝ) * (((a * N : ℕ) : ℝ) + 1) * (c * Real.exp Λ) ≤ (arithmeticInProof_36 a N : ℝ) * Real.exp Λ ^ 2 :=
    fun c hc0 hc => le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by linarith))
      (by positivity)) hlinImpl
  have hR : ∀ k, HouseFilterRangeCondition (derivativeInProof_4 (mvPolynomialAeval_9 matrixSubmoduleZMod) (monomialInProof_4 (finProdFinEquivInProof_4 (N - 1) (a * N) k)))
      ((arithmeticInProof_36 a N : ℝ) * Real.exp Λ ^ 2) := by
    intro k
    have hu := filterRangePolynomial (F := F) (finProdFinEquivInProof_4 (N - 1) (a * N) k)
    have hk := hMonomialIdentity_5 (N - 1) k (Nat.sub_le _ _)
    have h1 : HouseFilterRangeCondition (derivativeInProof_9 (mvPolynomialAeval_9 matrixSubmoduleZMod) (monomialInProof_4 (finProdFinEquivInProof_4 (N - 1) (a * N) k))) _ :=
      (HouseFilterRangeCondition.mul hAntidiagonal hg (hu.valueNonnegUnfold_3 hk)).intermediateFieldGt (HouseFilterRangeCondition.mul hAntidiagonal_2 ht (hu.derivPowerSeries hk))
    have h2 : HouseFilterRangeCondition (derivativeInProof_9 (mvPolynomialAeval_9 matrixSubmoduleZMod) (derivative (mvPolynomialAeval_9 matrixSubmoduleZMod))) _ :=
      (HouseFilterRangeCondition.mul hAntidiagonal hg (hg.valueNonnegUnfold_3 hAntidiagonal)).intermediateFieldGt (HouseFilterRangeCondition.mul hAntidiagonal_2 ht (hg.derivPowerSeries hAntidiagonal))
    exact ((HouseFilterRangeCondition.mul hAntidiagonal hg h1).intermediateFieldGt (HouseFilterRangeCondition.mul hk hu h2)).mono
      ((le_of_eq (by ring)).trans (powBoundInProof_1070 hn hm hK))
  refine ⟨fun o c => logBound_581 hK1 hΛ ?_, fun o c => logBound_581 hK1 hΛ ?_⟩
  · induction c using Fin.addCases with
    | left isUnitComap =>
      simp only [matrixInProof_257, Fin.addCases_left]
      exact hR isUnitComap _
    | right padicIntDistinct =>
      simp only [matrixInProof_257, Fin.addCases_right]
      exact (HouseFilterRangeCondition.mul prodMulDistribHprod hG0Impl (filterRangePolynomial _)).existsCharZeroIsAlgClosed.mono
        ((le_of_eq (by ring)).trans (hstepImpl 1 zero_le_one (by linarith))) _
  · induction c using Fin.addCases with
    | left ofRealIdentity =>
      simp only [matrixInProof_262, Fin.addCases_left]
      exact (HouseFilterRangeCondition.mul (hMonomialIdentity_5 (N - 1) ofRealIdentity (Nat.sub_le _ _)) (filterRangePolynomial _) hG0Impl).mono
        ((le_of_eq (by ring)).trans (hstepImpl 1 zero_le_one (by linarith))) _
    | right subIffAsIdeal =>
      simp only [matrixInProof_262, Fin.addCases_right]
      exact (HouseFilterRangeCondition.mul (hMonomialIdentity_5 (N - 1) subIffAsIdeal (Nat.sub_le _ _)) (filterRangePolynomial _) hg).mono
        ((le_of_eq (by ring)).trans (hstepImpl N hn hnn)) _

end Arithmetic.D
