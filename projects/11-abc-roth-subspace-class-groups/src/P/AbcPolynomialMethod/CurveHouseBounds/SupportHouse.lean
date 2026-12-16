import Mathlib

noncomputable section

namespace ExplicitBounds

open NumberField

section
variable {F : Type} [Field F] [NumberField F]

private theorem numberFieldIdentity_2 (x : F) : house (-x) = house x := by
  simp only [house, map_neg, norm_neg]

theorem houseNonneg_2 (x : 𝓞 F) : 0 ≤ house (x : F) :=
  house_nonneg _

theorem houseBound_10 (x y : 𝓞 F) :
    house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
  push_cast
  exact house_add_le _ _

theorem houseBound_8 (x y : 𝓞 F) :
    house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
  push_cast
  exact house_mul_le _ _

theorem houseIdentity_2 (x : 𝓞 F) : house ((-x : 𝓞 F) : F) = house (x : F) := by
  push_cast
  exact numberFieldIdentity_2 _

theorem houseEqZero : house (0 : F) = 0 := by
  simp [house]

theorem houseEqOne : house (1 : F) = 1 := by
  simpa using house_intCast (K := F) 1

end

section

theorem houseBound_4 {F : Type} [Field F] [NumberField F] (u v : F) :
    house (u - v) ≤ house u + house v := by
  simpa only [sub_eq_add_neg, numberFieldIdentity_2] using house_add_le u (-v)

theorem houseLeCard_2 {F : Type} [Field F] [NumberField F] {ι : Type} (s : Finset ι)
    (f : ι → 𝓞 F) {B : ℝ} (h : ∀ i ∈ s, house ((f i : 𝓞 F) : F) ≤ B) :
    house (((∑ i ∈ s, f i : 𝓞 F)) : F) ≤ s.card * B := by
  push_cast
  refine (house_sum_le_sum_house _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul s _ B h

end

section
variable {F : Type} [Field F] [NumberField F]

theorem houseEqN (n : ℕ) : house (n : F) = n := by
  simpa using house_intCast (K := F) n

theorem logEqZero_4 {x : F} (h : house x ≤ 1) : Real.log (max 1 (house x)) = 0 := by
  rw [max_eq_left h, Real.log_one]

theorem xLeExp_3 {x L : ℝ} (h : Real.log (max 1 x) ≤ L) : x ≤ Real.exp L :=
  (le_max_right 1 x).trans ((Real.log_le_iff_le_exp (by positivity)).1 h)

theorem logLeB_2 {x : F} {B : ℝ} (hB : 0 ≤ B) (h : house x ≤ Real.exp B) :
    Real.log (max 1 (house x)) ≤ B :=
  (Real.log_le_iff_le_exp (by positivity)).2 (max_le (Real.one_le_exp hB) h)

theorem logBound_139 (x y : F) :
    Real.log (max 1 (house (x * y))) ≤ Real.log (max 1 (house x)) + Real.log (max 1 (house y)) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact (house_mul_le x y).trans
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

theorem logLeCard_4 {ι : Type} (s : Finset ι) (f : ι → F) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, Real.log (max 1 (house (f i))) ≤ b) :
    Real.log (max 1 (house (∑ i ∈ s, f i))) ≤ b + s.card := by
  refine (Real.log_le_iff_le_exp (by positivity)).2 (max_le (Real.one_le_exp (by positivity)) ?_)
  calc house (∑ i ∈ s, f i) ≤ s.card * Real.exp b := by
        refine (house_sum_le_sum_house s f).trans ?_
        simpa using Finset.sum_le_card_nsmul s _ _ fun i hi ↦ xLeExp_3 (h i hi)
    _ ≤ Real.exp s.card * Real.exp b := by
        gcongr
        linarith [Real.add_one_le_exp (s.card : ℝ)]
    _ = Real.exp (b + s.card) := by rw [← Real.exp_add, add_comm]

theorem logLeAdd_11 {x y : F} {b : ℝ} (hb : 0 ≤ b) (hx : Real.log (max 1 (house x)) ≤ b)
    (hy : Real.log (max 1 (house y)) ≤ b) : Real.log (max 1 (house (x + y))) ≤ b + 2 := by
  simpa [Fin.sum_univ_two] using
    logLeCard_4 Finset.univ ![x, y] hb (by simp [Fin.forall_fin_two, hx, hy])

theorem logLeN_4 (n : ℕ) : Real.log (max 1 (house (n : F))) ≤ n := by
  rw [houseEqN, Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp n.cast_nonneg) (by linarith [Real.add_one_le_exp (n : ℝ)])

theorem logEqZero_3 : Real.log (max 1 (house ((0 : 𝓞 F) : F))) = 0 := by
  simp [houseEqZero]

theorem logLeAdd_6 (n : ℕ) :
    Real.log (max 1 (house (((n : 𝓞 F) + 1 : 𝓞 F) : F))) ≤ n + 1 := by
  simpa using logLeN_4 (F := F) (n + 1)

def supportHouse_5 (p : MvPolynomial (Fin 2) (𝓞 F)) : ℝ :=
  ∑ m ∈ p.support, house ((p.coeff m : 𝓞 F) : F)

theorem supportHouseNonneg_5 (p : MvPolynomial (Fin 2) (𝓞 F)) : 0 ≤ supportHouse_5 p :=
  Finset.sum_nonneg fun _ _ ↦ house_nonneg _

theorem supportHouseEqHouse_17 (p : MvPolynomial (Fin 2) (𝓞 F)) {s : Finset (Fin 2 →₀ ℕ)}
    (hs : p.support ⊆ s) :
    supportHouse_5 p = ∑ m ∈ s, house ((p.coeff m : 𝓞 F) : F) := by
  refine Finset.sum_subset hs fun m _ hm ↦ ?_
  rw [MvPolynomial.notMem_support_iff.1 hm]
  simp [houseEqZero]

theorem houseLeSupportHouse_4 (p : MvPolynomial (Fin 2) (𝓞 F)) (m : Fin 2 →₀ ℕ) :
    house ((p.coeff m : 𝓞 F) : F) ≤ supportHouse_5 p := by
  rw [supportHouseEqHouse_17 p (Finset.subset_insert m p.support)]
  exact Finset.single_le_sum (f := fun m ↦ house ((p.coeff m : 𝓞 F) : F))
    (fun _ _ ↦ house_nonneg _) (Finset.mem_insert_self m _)

theorem supportHouseEqZero_5 : supportHouse_5 (0 : MvPolynomial (Fin 2) (𝓞 F)) = 0 := by
  simp [supportHouse_5]

theorem supportHouseEqHouse_15 (m : Fin 2 →₀ ℕ) (c : 𝓞 F) :
    supportHouse_5 (MvPolynomial.monomial m c) = house (c : F) := by
  rw [supportHouseEqHouse_17 _ MvPolynomial.support_monomial_subset, Finset.sum_singleton]
  simp

theorem supportHouseLeOne_6 : supportHouse_5 (1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ 1 := by
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply, supportHouseEqHouse_15]
  simp [houseEqOne]

theorem supportHouseBound_22 (p q : MvPolynomial (Fin 2) (𝓞 F)) :
    supportHouse_5 (p + q) ≤ supportHouse_5 p + supportHouse_5 q := by
  classical
  rw [supportHouseEqHouse_17 (p + q) MvPolynomial.support_add,
    supportHouseEqHouse_17 p Finset.subset_union_left,
    supportHouseEqHouse_17 q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ ↦ by simpa using houseBound_10 (p.coeff m) (q.coeff m)

theorem supportHouseIdentity_3 (p : MvPolynomial (Fin 2) (𝓞 F)) :
    supportHouse_5 (-p) = supportHouse_5 p := by
  simp only [supportHouse_5, MvPolynomial.support_neg, MvPolynomial.coeff_neg, houseIdentity_2]

theorem supportHouseBound_25 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) (𝓞 F)) :
    supportHouse_5 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportHouse_5 (f i) :=
  Finset.le_sum_of_subadditive _ supportHouseEqZero_5.le supportHouseBound_22 s f

theorem supportHouseBound_33 (p q : MvPolynomial (Fin 2) (𝓞 F)) :
    supportHouse_5 (p * q) ≤ supportHouse_5 p * supportHouse_5 q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
  simp only [MvPolynomial.monomial_mul_monomial]
  refine (supportHouseBound_25 _ _).trans ?_
  rw [supportHouse_5, supportHouse_5, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ (supportHouseBound_25 _ _).trans ?_
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [supportHouseEqHouse_15]
  exact houseBound_8 _ _

theorem supportHouseBound_38 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) (𝓞 F)) :
    supportHouse_5 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, supportHouse_5 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using supportHouseLeOne_6
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (supportHouseBound_33 _ _).trans
      (mul_le_mul_of_nonneg_left ih (supportHouseNonneg_5 _))

theorem supportHouseBound_23 (u : ℤˣ) (p : MvPolynomial (Fin 2) (𝓞 F)) :
    supportHouse_5 (u • p) ≤ supportHouse_5 p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, supportHouseIdentity_3]

omit [NumberField F] in
theorem supportLePow_9 (p : MvPolynomial (Fin 2) (𝓞 F)) {D : ℕ}
    (hp : p.totalDegree ≤ D) :
    p.support.card ≤ (D + 1) ^ 2 := by
  calc p.support.card ≤ (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m ↦ (m 0, m 1)) (fun m hm ↦ ?_) fun m _ m' _ h ↦ ?_
        · have h1 := (MvPolynomial.le_totalDegree hm).trans hp
          rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, Fin.sum_univ_two] at h1
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
          omega
        · ext i
          fin_cases i
          exacts [congrArg Prod.fst h, congrArg Prod.snd h]
    _ = (D + 1) ^ 2 := by rw [Finset.card_product, Finset.card_range, sq]

theorem supportHouseLeExp_9 (p : MvPolynomial (Fin 2) (𝓞 F)) {D : ℕ} {L : ℝ}
    (hp : p.totalDegree ≤ D)
    (hL : ∀ m, Real.log (max 1 (house ((p.coeff m : 𝓞 F) : F))) ≤ L) :
    supportHouse_5 p ≤ ((D + 1) ^ 2 : ℕ) * Real.exp L := by
  calc supportHouse_5 p ≤ p.support.card • Real.exp L :=
        Finset.sum_le_card_nsmul _ _ _ fun m _ ↦ xLeExp_3 (hL m)
    _ ≤ _ := by
        rw [nsmul_eq_mul]
        gcongr
        exact_mod_cast supportLePow_9 p hp

def supportHouse (p : MvPolynomial (Fin 2) F) : ℝ := ∑ e ∈ p.support, house (p.coeff e)

theorem supportHouseNonneg (p : MvPolynomial (Fin 2) F) : 0 ≤ supportHouse p :=
  Finset.sum_nonneg fun _ _ ↦ house_nonneg _

theorem supportHouseEqHouse_4 (p : MvPolynomial (Fin 2) F) {s : Finset (Fin 2 →₀ ℕ)}
    (hs : p.support ⊆ s) :
    supportHouse p = ∑ e ∈ s, house (p.coeff e) := by
  refine Finset.sum_subset hs fun e _ he ↦ ?_
  rw [MvPolynomial.notMem_support_iff.1 he, houseEqZero]

theorem houseLeSupportHouse (p : MvPolynomial (Fin 2) F) (e : Fin 2 →₀ ℕ) :
    house (p.coeff e) ≤ supportHouse p := by
  rw [supportHouseEqHouse_4 p (Finset.subset_insert e p.support)]
  exact Finset.single_le_sum (f := fun e ↦ house (p.coeff e)) (fun _ _ ↦ house_nonneg _)
    (Finset.mem_insert_self e _)

theorem supportHouseEqHouse_5 (e : Fin 2 →₀ ℕ) (c : F) :
    supportHouse (MvPolynomial.monomial e c) = house c := by
  rw [supportHouseEqHouse_4 _ MvPolynomial.support_monomial_subset, Finset.sum_singleton]
  simp

theorem supportHouseBound_2 (p q : MvPolynomial (Fin 2) F) :
    supportHouse (p + q) ≤ supportHouse p + supportHouse q := by
  classical
  rw [supportHouseEqHouse_4 (p + q) MvPolynomial.support_add,
    supportHouseEqHouse_4 p Finset.subset_union_left,
    supportHouseEqHouse_4 q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ ↦ by simpa using house_add_le (p.coeff e) (q.coeff e)

theorem supportHouseEqZero_2 : supportHouse (0 : MvPolynomial (Fin 2) F) = 0 := by
  simp [supportHouse]

theorem supportHouseBound_3 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) F) :
    supportHouse (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportHouse (f i) :=
  Finset.le_sum_of_subadditive _ supportHouseEqZero_2.le supportHouseBound_2 s f

theorem supportHouseBound (p q : MvPolynomial (Fin 2) F) :
    supportHouse (p * q) ≤ supportHouse p * supportHouse q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
  simp only [MvPolynomial.monomial_mul_monomial]
  refine (supportHouseBound_3 _ _).trans ?_
  rw [supportHouse, supportHouse, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ (supportHouseBound_3 _ _).trans ?_
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [supportHouseEqHouse_5]
  exact house_mul_le _ _

theorem supportHouseLeOne : supportHouse (1 : MvPolynomial (Fin 2) F) ≤ 1 := by
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply, supportHouseEqHouse_5, houseEqOne]

theorem supportHouseLeMax (p : MvPolynomial (Fin 2) F) (k : ℕ) :
    supportHouse (p ^ k) ≤ supportHouse p ^ k := by
  induction k with
  | zero => simpa using supportHouseLeOne
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (supportHouseBound _ _).trans (mul_le_mul_of_nonneg_right ih (supportHouseNonneg _))

theorem supportHouseEqHouse_16 (c : F) (i : Fin 2) :
    supportHouse (MvPolynomial.C c * MvPolynomial.X i) = house c := by
  rw [MvPolynomial.C_mul_X_eq_monomial, supportHouseEqHouse_5]

theorem supportHouseEqOne_4 (i : Fin 2) : supportHouse (MvPolynomial.X i : MvPolynomial (Fin 2) F) = 1 := by
  rw [MvPolynomial.X, supportHouseEqHouse_5, houseEqOne]

theorem supportHouseLeAdd_6 (j : ℕ) :
    supportHouse (MvPolynomial.X 0 - MvPolynomial.C (j : F) * MvPolynomial.X 1) ≤ 1 + j := by
  rw [sub_eq_add_neg, ← neg_mul, ← map_neg]
  refine (supportHouseBound_2 _ _).trans ?_
  rw [supportHouseEqOne_4, supportHouseEqHouse_16, numberFieldIdentity_2, houseEqN]

theorem houseLeCard {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ (𝓞 F)) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ i j, house ((M i j : 𝓞 F) : F) ≤ c) :
    house ((M.det : 𝓞 F) : F) ≤ (Fintype.card κ).factorial * c ^ Fintype.card κ := by
  have hdetImpl : ((M.det : 𝓞 F) : F) = (M.map (algebraMap (𝓞 F) F)).det := RingHom.map_det _ M
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun φ ↦ ?_
  rw [canonicalEmbedding.apply_at, hdetImpl, ← place_apply]
  have := Matrix.det_le (abv := place φ) fun i j ↦ (norm_embedding_le_house _ φ).trans (h i j)
  rwa [nsmul_eq_mul] at this

theorem xDvdNorm (x : 𝓞 F) : x ∣ ((Algebra.norm ℤ x : ℤ) : 𝓞 F) := by
  have h := Ideal.absNorm_mem (Ideal.span {x})
  rw [Ideal.absNorm_span_singleton, Ideal.mem_span_singleton, ← Int.cast_natCast,
    Int.natCast_natAbs] at h
  rcases abs_choice (Algebra.norm ℤ x) with e | e <;> rw [e] at h
  · exact h
  · simpa using h.neg_right

end

end ExplicitBounds
