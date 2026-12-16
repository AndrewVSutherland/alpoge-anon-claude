import P.NumberFieldHouses.BinaryFormHouses.ArithmeticCondition

noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial NumberField Arithmetic.modularFormCard

variable {F : Type} [Field F] [NumberField F]

private theorem houseEqZero_2 : house (((0 : 𝓞 F)) : F) = 0 := by
  have h := house_intCast (K := F) 0
  simp only [Int.cast_zero, abs_zero] at h
  simpa using h

private def supportHouse (P : MvPolynomial (Fin 2) (𝓞 F)) : ℝ :=
  ∑ m ∈ P.support, house ((P.coeff m : 𝓞 F) : F)

private theorem supportHouseNonneg (P : MvPolynomial (Fin 2) (𝓞 F)) : 0 ≤ supportHouse P :=
  Finset.sum_nonneg fun _ _ => house_nonneg _

private theorem supportHouseEqHouse_4 (P : MvPolynomial (Fin 2) (𝓞 F)) {s : Finset (Fin 2 →₀ ℕ)}
    (hs : P.support ⊆ s) : supportHouse P = ∑ m ∈ s, house ((P.coeff m : 𝓞 F) : F) := by
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [notMem_support_iff.mp hm]
  exact houseEqZero_2

private theorem houseLeSupportHouse (P : MvPolynomial (Fin 2) (𝓞 F)) (m : Fin 2 →₀ ℕ) :
    house ((P.coeff m : 𝓞 F) : F) ≤ supportHouse P := by
  by_cases hm : m ∈ P.support
  · exact Finset.single_le_sum (f := fun m => house ((P.coeff m : 𝓞 F) : F))
      (fun _ _ => house_nonneg _) hm
  · rw [notMem_support_iff.mp hm, houseEqZero_2]
    exact supportHouseNonneg P

private theorem supportHouseBound_2 (P Q : MvPolynomial (Fin 2) (𝓞 F)) :
    supportHouse (P + Q) ≤ supportHouse P + supportHouse Q := by
  classical
  rw [supportHouseEqHouse_4 (P + Q) (support_add (p := P) (q := Q)),
    supportHouseEqHouse_4 P Finset.subset_union_left, supportHouseEqHouse_4 Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [show (P + Q).coeff m = P.coeff m + Q.coeff m from rfl]
  push_cast
  exact house_add_le _ _

private theorem supportHouseBound_3 {ι : Type} (s : Finset ι) (P : ι → MvPolynomial (Fin 2) (𝓞 F)) :
    supportHouse (∑ i ∈ s, P i) ≤ ∑ i ∈ s, supportHouse (P i) :=
  Finset.le_sum_of_subadditive supportHouse (by simp [supportHouse]) supportHouseBound_2 s P

private theorem supportHouseLeHouse_4 (d : Fin 2 →₀ ℕ) (c : 𝓞 F) :
    supportHouse (monomial d c) ≤ house ((c : 𝓞 F) : F) := by
  classical
  rw [supportHouseEqHouse_4 _ support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

private theorem supportHouseBound (P Q : MvPolynomial (Fin 2) (𝓞 F)) :
    supportHouse (P * Q) ≤ supportHouse P * supportHouse Q := by
  classical
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [as_sum P, as_sum Q]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  have e : supportHouse P * supportHouse Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      house ((P.coeff a : 𝓞 F) : F) * house ((Q.coeff b : 𝓞 F) : F) := by
    unfold supportHouse
    exact Finset.sum_mul_sum _ _ _ _
  rw [h, e]
  refine (supportHouseBound_3 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (supportHouseBound_3 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (supportHouseLeHouse_4 _ _).trans ?_
  push_cast
  exact house_mul_le _ _

private theorem supportHouseLeOne : supportHouse (1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ 1 := by
  refine (supportHouseLeHouse_4 0 1).trans ?_
  have h : (((1 : 𝓞 F) : F)) = ((1 : ℤ) : F) := by push_cast; rfl
  rw [h, house_intCast]
  simp

private theorem supportHouseLeMax (P : MvPolynomial (Fin 2) (𝓞 F)) (n : ℕ) :
    supportHouse (P ^ n) ≤ supportHouse P ^ n := by
  induction n with
  | zero => simpa using supportHouseLeOne
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (supportHouseBound _ _).trans
      (mul_le_mul_of_nonneg_right ih (supportHouseNonneg P))

private theorem houseIdentity_5 (n : ℤ) : house ((n : 𝓞 F) : F) = |(n : ℝ)| := by
  have h : ((n : 𝓞 F) : F) = ((n : ℤ) : F) := by simp
  rw [h, house_intCast]
  push_cast
  rfl

private theorem supportHouseLeOne_5 : supportHouse (X 1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ 1 := by
  refine (supportHouseLeHouse_4 _ 1).trans ?_
  have := houseIdentity_5 (F := F) 1
  push_cast at this
  simp [this]

private theorem supportHouseLeAdd_5 (j : ℕ) :
    supportHouse (X 0 - C (j : 𝓞 F) * X 1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ j + 1 := by
  have h : (X 0 - C (j : 𝓞 F) * X 1 : MvPolynomial (Fin 2) (𝓞 F)) =
      monomial (Finsupp.single 0 1) ((1 : ℤ) : 𝓞 F) + monomial (Finsupp.single 1 1) ((-(j : ℤ) : ℤ) : 𝓞 F) := by
    rw [sub_eq_add_neg, C_mul_X_eq_monomial, ← map_neg]
    push_cast
    rfl
  rw [h]
  refine (supportHouseBound_2 _ _).trans ?_
  refine (add_le_add (supportHouseLeHouse_4 _ _) (supportHouseLeHouse_4 _ _)).trans ?_
  rw [houseIdentity_5, houseIdentity_5]
  push_cast
  rw [abs_neg, Nat.abs_cast]
  simp [add_comm]

omit [NumberField F] in
private theorem rangeIdentity_40 (j : 𝓞 F) (G : MvPolynomial (Fin 2) (𝓞 F)) :
    mvPolynomialDvdAeval j G = ∑ d ∈ G.support, C (G.coeff d) * ((X 0 - C j * X 1) ^ d 0 * X 1 ^ d 1) := by
  rw [mvPolynomialDvdAeval, aeval_def, eval₂_eq']
  simp [Fin.prod_univ_two, algebraMap_eq]

omit [NumberField F] in
private theorem addEqQ {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} (hG : G.IsHomogeneous q)
    {d : Fin 2 →₀ ℕ} (hd : d ∈ G.support) : d 0 + d 1 = q := by
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hG (mem_support_iff.mp hd)

omit [NumberField F] in
private theorem supportLeTotalDegree {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} (hG : G.IsHomogeneous q) :
    G.support.card ≤ q + 1 := by
  calc G.support.card ≤ (Finset.range (q + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun d => d 0) (fun d hd => ?_) (fun d hd e he hde => ?_)
        · have := addEqQ hG hd
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · have h1 := addEqQ hG hd
          have h2 := addEqQ hG he
          simp only at hde
          ext i
          fin_cases i
          · exact hde
          · simp only [Fin.mk_one, Fin.isValue]
            omega
    _ = q + 1 := Finset.card_range _

private theorem houseLeExp_2 (c : 𝓞 F) {B : ℝ} (h : varLocalHeight c ≤ B) : house ((c : 𝓞 F) : F) ≤ Real.exp B := by
  have e : max 1 (house ((c : 𝓞 F) : F)) = Real.exp (varLocalHeight c) := by
    unfold varLocalHeight
    rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  calc house ((c : 𝓞 F) : F) ≤ max 1 (house ((c : 𝓞 F) : F)) := le_max_right _ _
    _ = Real.exp (varLocalHeight c) := e
    _ ≤ Real.exp B := Real.exp_le_exp.mpr h

private theorem houseLeSupportHouse_3 {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} (j : ℕ)
    (hG : G.IsHomogeneous q) (hc : ∀ i, varLocalHeight (G.coeff i) ≤ B) :
    supportHouse (mvPolynomialDvdAeval (j : 𝓞 F) G) ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) := by
  rw [rangeIdentity_40]
  refine (supportHouseBound_3 _ _).trans ?_
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have htermImpl : ∀ d ∈ G.support, supportHouse (C (G.coeff d) * ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1)) ≤
      Real.exp B * ((j : ℝ) + 1) ^ q := by
    intro d hd
    have hq : d 0 ≤ q := by have := addEqQ hG hd; omega
    calc _ ≤ supportHouse (C (G.coeff d)) * supportHouse ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1) :=
          supportHouseBound _ _
      _ ≤ Real.exp B * (((j : ℝ) + 1) ^ d 0 * 1) := by
          apply mul_le_mul ?_ ?_ (supportHouseNonneg _) (Real.exp_pos _).le
          · rw [C_apply]
            exact (supportHouseLeHouse_4 0 _).trans (houseLeExp_2 _ (hc d))
          · refine (supportHouseBound _ _).trans (mul_le_mul ?_ ?_ (supportHouseNonneg _) (by positivity))
            · exact (supportHouseLeMax _ _).trans (pow_le_pow_left₀ (supportHouseNonneg _) (supportHouseLeAdd_5 j) _)
            · exact (supportHouseLeMax _ _).trans (pow_le_one₀ (supportHouseNonneg _) supportHouseLeOne_5)
      _ ≤ Real.exp B * ((j : ℝ) + 1) ^ q := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hj hq) (Real.exp_pos _).le
  calc ∑ d ∈ G.support, supportHouse (C (G.coeff d) * ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1))
        ≤ ∑ _d ∈ G.support, Real.exp B * ((j : ℝ) + 1) ^ q := Finset.sum_le_sum htermImpl
    _ = G.support.card * (Real.exp B * ((j : ℝ) + 1) ^ q) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast supportLeTotalDegree hG) (by positivity)

theorem castNonnegCoefficientNorm : NumberFieldMvPolynomialCondition_27 := by
  intro F _ _ q G B j hG hB hc i
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hq : (1 : ℝ) ≤ (q : ℝ) + 1 := by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have coefficientNormInProof : (1 : ℝ) ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
    one_le_mul_of_one_le_of_one_le hq (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hB) (one_le_pow₀ hj))
  have logMax_18 : house ((((mvPolynomialDvdAeval (j : 𝓞 F) G).coeff i : 𝓞 F)) : F) ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
    (houseLeSupportHouse _ _).trans (houseLeSupportHouse_3 j hG hc)
  have differentiableOnEqExp : varLocalHeight ((mvPolynomialDvdAeval (j : 𝓞 F) G).coeff i) ≤ Real.log ((q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q)) := by
    unfold varLocalHeight
    exact Real.log_le_log (by positivity) (max_le coefficientNormInProof logMax_18)
  have e : Real.log ((q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q)) =
      Real.log ((q : ℝ) + 1) + (B + q * Real.log ((j : ℝ) + 1)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_exp,
      Real.log_pow]
  have h2 : Real.log ((j : ℝ) + 1) ≤ Real.log (2 * ((j : ℝ) + 1)) := Real.log_le_log (by positivity) (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  linarith

end Arithmetic.BinaryForms
