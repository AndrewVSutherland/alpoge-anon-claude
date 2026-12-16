import P.AbcPolynomialMethod.SubspaceTheoremEstimates.Kappa
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem.OneLeExpHouseTheory
open Arithmetic
open _root_.NumberField Arithmetic MvPolynomial

variable {F : Type} [Field F] [NumberField F]

theorem houseNonneg_2 (x : 𝓞 F) : 0 ≤ house (x : F) := by
  unfold house
  exact norm_nonneg _

theorem houseEqZero_2 : house ((0 : 𝓞 F) : F) = 0 := by
  rw [show ((0 : 𝓞 F) : F) = 0 from map_zero (algebraMap (𝓞 F) F)]
  unfold house
  simp

theorem houseLeOne_2 : house ((1 : 𝓞 F) : F) ≤ 1 := by
  rw [show ((1 : 𝓞 F) : F) = 1 from map_one (algebraMap (𝓞 F) F)]
  unfold house
  rw [map_one]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => ?_)
  simp

theorem houseBound_10 (x y : 𝓞 F) : house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y :
    F) := by
  rw [show ((x + y : 𝓞 F) : F) = (x : F) + (y : F) from map_add (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_add]
  exact norm_add_le _ _

theorem houseBound_8 (x y : 𝓞 F) : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y :
    F) := by
  rw [show ((x * y : 𝓞 F) : F) = (x : F) * (y : F) from map_mul (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

theorem houseIdentity_2 (x : 𝓞 F) : house ((-x : 𝓞 F) : F) = house (x : F) := by
  rw [show ((-x : 𝓞 F) : F) = -(x : F) from map_neg (algebraMap (𝓞 F) F) x]
  unfold house
  rw [map_neg, norm_neg]

theorem houseBound_7 (M : ℤ) : house (((M : 𝓞 F) : F)) ≤ |(M : ℝ)| := by
  rw [show (((M : 𝓞 F)) : F) = (M : F) from map_intCast (algebraMap (𝓞 F) F) M]
  unfold house
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun φ => ?_
  simp [NumberField.canonicalEmbedding.apply_at]

theorem houseLeN (n : ℕ) : house (((n : 𝓞 F) : F)) ≤ n := by
  have h := houseBound_7 (F := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  simpa using h

section Poly
variable {σ : Type}

def supportHouse_4 (p : MvPolynomial σ (𝓞 F)) : ℝ :=
  ∑ m ∈ p.support, house ((p.coeff m : 𝓞 F) : F)

theorem supportHouseNonneg_2 (p : MvPolynomial σ (𝓞 F)) : 0 ≤ supportHouse_4 p :=
  Finset.sum_nonneg fun _ _ => houseNonneg_2 _

theorem supportHouseEqHouse_11 (p : MvPolynomial σ (𝓞 F)) {s : Finset (σ →₀ ℕ)} (hs : p.support ⊆
    s) :
    supportHouse_4 p = ∑ m ∈ s, house ((p.coeff m : 𝓞 F) : F) := by
  unfold supportHouse_4
  refine Finset.sum_subset hs (fun m _ hm => ?_)
  rw [MvPolynomial.mem_support_iff, not_not] at hm
  rw [hm, houseEqZero_2]

theorem houseLeSupportHouse_2 (p : MvPolynomial σ (𝓞 F)) (m : σ →₀ ℕ) :
    house ((p.coeff m : 𝓞 F) : F) ≤ supportHouse_4 p := by
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m => house ((p.coeff m : 𝓞 F) : F))
      (fun _ _ => houseNonneg_2 _) hm
  · rw [MvPolynomial.mem_support_iff, not_not] at hm
    rw [hm, houseEqZero_2]
    exact supportHouseNonneg_2 p

theorem supportHouseEqZero_7 : supportHouse_4 (0 : MvPolynomial σ (𝓞 F)) = 0 := by
  simp [supportHouse_4]

theorem supportHouseEqHouse_13 (m : σ →₀ ℕ) (c : 𝓞 F) : supportHouse_4 (MvPolynomial.monomial m
    c) = house (c : F) := by
  classical
  rw [supportHouseEqHouse_11 _ MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl]

theorem supportHouseEqHouse_2 (c : 𝓞 F) : supportHouse_4 (C c : MvPolynomial σ (𝓞 F)) = house (c : F) := by
  rw [MvPolynomial.C_apply, supportHouseEqHouse_13]

theorem supportHouseLeOne_2 : supportHouse_4 (1 : MvPolynomial σ (𝓞 F)) ≤ 1 := by
  rw [← MvPolynomial.C_1, supportHouseEqHouse_2]
  exact houseLeOne_2

theorem supportHouseLeOne_3 (v : σ) : supportHouse_4 (X v : MvPolynomial σ (𝓞 F)) ≤ 1 := by
  rw [MvPolynomial.X, supportHouseEqHouse_13]
  exact houseLeOne_2

theorem supportHouseBound_4 (p q : MvPolynomial σ (𝓞 F)) : supportHouse_4 (p +
    q) ≤ supportHouse_4 p + supportHouse_4 q := by
  classical
  rw [supportHouseEqHouse_11 (p + q) MvPolynomial.support_add,
    supportHouseEqHouse_11 p Finset.subset_union_left, supportHouseEqHouse_11 q
        Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact houseBound_10 _ _

theorem supportHouseIdentity_2 (p : MvPolynomial σ (𝓞 F)) : supportHouse_4 (-p) = supportHouse_4 p := by
  unfold supportHouse_4
  rw [MvPolynomial.support_neg]
  exact Finset.sum_congr rfl fun m _ => by rw [MvPolynomial.coeff_neg, houseIdentity_2]

theorem supportHouseBound_10 (p q : MvPolynomial σ (𝓞 F)) : supportHouse_4 (p -
    q) ≤ supportHouse_4 p + supportHouse_4 q := by
  rw [sub_eq_add_neg, ← supportHouseIdentity_2 q]
  exact supportHouseBound_4 _ _

theorem supportHouseBound_8 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ (𝓞 F)) :
    supportHouse_4 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportHouse_4 (f i) :=
  Finset.le_sum_of_subadditive supportHouse_4 supportHouseEqZero_7.le supportHouseBound_4 s f

theorem supportHouseBound_6 (p q : MvPolynomial σ (𝓞 F)) : supportHouse_4 (p *
    q) ≤ supportHouse_4 p * supportHouse_4 q := by
  have e : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support,
      MvPolynomial.monomial (a + b) (p.coeff a * q.coeff b) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul]
  rw [e]
  calc supportHouse_4 (∑ a ∈ p.support, ∑ b ∈ q.support, MvPolynomial.monomial (a + b) (p.coeff a *
         q.coeff b))
      ≤ ∑ a ∈ p.support, supportHouse_4 (∑ b ∈ q.support, MvPolynomial.monomial (a + b) (p.coeff a *
          q.coeff b)) :=
        supportHouseBound_8 _ _
    _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, house ((p.coeff a : 𝓞 F) : F) * house ((q.coeff b : 𝓞 F)
        : F) := by
        refine Finset.sum_le_sum fun a _ => (supportHouseBound_8 _ _).trans (Finset.sum_le_sum fun
            b _ => ?_)
        rw [supportHouseEqHouse_13]
        exact houseBound_8 _ _
    _ = supportHouse_4 p * supportHouse_4 q := by
        unfold supportHouse_4
        rw [Finset.sum_mul_sum]

theorem supportHouseBound_9 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ (𝓞 F)) :
    supportHouse_4 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, supportHouse_4 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using supportHouseLeOne_2
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (supportHouseBound_6 _ _).trans (mul_le_mul_of_nonneg_left ih (supportHouseNonneg_2 _))

theorem supportHouseBound_7 (p : MvPolynomial σ (𝓞 F)) (n : ℕ) : supportHouse_4 (p ^
    n) ≤ supportHouse_4 p ^ n := by
  induction n with
  | zero => simpa using supportHouseLeOne_2
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (supportHouseBound_6 _ _).trans (mul_le_mul_of_nonneg_right ih (supportHouseNonneg_2 _))

theorem supportHouseBound_21 (u : ℤˣ) (p : MvPolynomial σ (𝓞 F)) : supportHouse_4 (u •
    p) ≤ supportHouse_4 p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact le_of_eq (by rw [one_smul])
  · exact le_of_eq (by rw [Units.neg_smul, one_smul, supportHouseIdentity_2])

theorem supportHouseLeCard {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ (𝓞 F))) {B : ℝ} (hB : ∀ i j, supportHouse_4 (M i j) ≤ B) :
    supportHouse_4 M.det ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  rw [Matrix.det_apply]
  calc supportHouse_4 (∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm n, supportHouse_4 (Equiv.Perm.sign σ • ∏ i, M (σ i) i) := supportHouseBound_8 _ _
    _ ≤ ∑ _σ : Equiv.Perm n, B ^ Fintype.card n := by
        refine Finset.sum_le_sum fun σ _ => (supportHouseBound_21 _ _).trans ?_
        refine (supportHouseBound_9 _ _).trans ?_
        rw [← Finset.card_univ, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun i _ => supportHouseNonneg_2 _) (fun i _ => hB _ _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

end Poly

theorem houseLeCard {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n (𝓞 F)) {B : ℝ}
    (hB : ∀ i j, house ((A i j : 𝓞 F) : F) ≤ B) :
    house ((A.det : 𝓞 F) : F) ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  have h := supportHouseLeCard (σ := Empty) ((MvPolynomial.C : 𝓞 F →+* MvPolynomial Empty (𝓞
      F)).mapMatrix A)
    (B := B) (fun i j => by
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, supportHouseEqHouse_2]; exact hB i j)
  rwa [← RingHom.map_det, supportHouseEqHouse_2] at h

theorem valueNonneg_7 (x : 𝓞 F) : 0 ≤ modularFormCard.varLocalHeight x := Real.log_nonneg (le_max_left _ _)

theorem maxEqExp_2 (x : 𝓞 F) : max 1 (house (x : F)) = Real.exp (modularFormCard.varLocalHeight x) :=
  (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm

theorem houseLeExp (x : 𝓞 F) : house (x : F) ≤ Real.exp (modularFormCard.varLocalHeight x) :=
  (maxEqExp_2 x) ▸ le_max_right _ _

theorem logBound_21 (x : 𝓞 F) {L : ℝ} (hL : 0 ≤ L) (h : house (x : F) ≤ Real.exp
    L) : modularFormCard.varLocalHeight x ≤ L := by
  unfold modularFormCard.varLocalHeight
  rw [← Real.log_exp L]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
    (max_le (Real.one_le_exp hL) h)

theorem valueEqZero_33 : modularFormCard.varLocalHeight (0 : 𝓞 F) = 0 := by
  unfold modularFormCard.varLocalHeight
  rw [houseEqZero_2, max_eq_left zero_le_one, Real.log_one]

theorem mulLeAdd_3 (x y : 𝓞 F) : modularFormCard.varLocalHeight (x * y) ≤ modularFormCard.varLocalHeight x + modularFormCard.varLocalHeight y := by
  refine logBound_21 _ (add_nonneg (valueNonneg_7 x) (valueNonneg_7 y)) ?_
  rw [Real.exp_add]
  exact (houseBound_8 x y).trans (mul_le_mul (houseLeExp x) (houseLeExp y)
    (houseNonneg_2 y) (Real.exp_pos _).le)

theorem powLeMul (x : 𝓞 F) (n : ℕ) : modularFormCard.varLocalHeight (x ^ n) ≤ n * modularFormCard.varLocalHeight x := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact logBound_21 _ le_rfl (by rw [Real.exp_zero]; exact houseLeOne_2)
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mulLeAdd_3 _ _).trans (by linarith)

theorem prodLeCard {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) : modularFormCard.varLocalHeight (∏ i ∈ s, f
    i) ≤ ∑ i ∈ s, modularFormCard.varLocalHeight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact logBound_21 _ le_rfl (by rw [Real.exp_zero]; exact houseLeOne_2)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (mulLeAdd_3 _ _).trans (by linarith)

theorem valueNonneg_15 (M : ℤ) : 0 ≤ Arithmetic.intLogHeight M := Real.log_nonneg (le_max_left _ _)

theorem maxEqExp (M : ℤ) : max 1 |(M : ℝ)| = Real.exp (Arithmetic.intLogHeight M) :=
  (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm

theorem logBound_61 (M : ℤ) : Real.log |(M : ℝ)| ≤ Arithmetic.intLogHeight M := by
  rcases eq_or_ne M 0 with rfl | hM
  · simpa using valueNonneg_15 0
  · exact Real.log_le_log (abs_pos.2 (by exact_mod_cast hM)) (le_max_right _ _)

theorem arithmeticBound (M M' : ℤ) : Arithmetic.intLogHeight (M * M') ≤ Arithmetic.intLogHeight M + Arithmetic.intLogHeight M' := by
  unfold Arithmetic.intLogHeight
  rw [← Real.log_mul (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
    (lt_of_lt_of_le one_pos (le_max_left _ _)).ne']
  refine Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _)
      (le_trans zero_le_one (le_max_left _ _))

theorem prodLeSum_2 {ι : Type} (s : Finset ι) (f : ι → ℤ) : Arithmetic.intLogHeight (∏ i ∈ s, f
    i) ≤ ∑ i ∈ s, Arithmetic.intLogHeight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Arithmetic.intLogHeight]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (arithmeticBound _ _).trans (by linarith)

theorem houseLeExp_4 (M : ℤ) : house (((M : 𝓞 F) : F)) ≤ Real.exp (Arithmetic.intLogHeight M) :=
  (houseBound_7 M).trans ((le_max_right _ _).trans (maxEqExp M).le)

end ExplicitBounds.SubspaceTheorem.OneLeExpHouseTheory
