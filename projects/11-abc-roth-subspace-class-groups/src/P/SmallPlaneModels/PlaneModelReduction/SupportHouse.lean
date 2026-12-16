import P.SmallPlaneModels.PlaneModelReduction.OverModel

noncomputable section
namespace ExplicitBounds.PlaneModelReduction
open Arithmetic Arithmetic.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic.D

variable {K : Type} [Field K] [NumberField K]

def supportHouse (P : (𝓞 K)[X][X]) : ℝ :=
  ∑ i ∈ P.support, ∑ j ∈ (P.coeff i).support, house (((P.coeff i).coeff j : 𝓞 K) : K)

section isWeightedHomogeneous_55
variable {R : Type*} [Semiring R] (f : R → ℝ)

private def l1InProof (p : R[X]) : ℝ := ∑ j ∈ p.support, f (p.coeff j)

variable {f}

private theorem coeffIdentity_7 (h0 : f 0 = 0) {p : R[X]} {s : Finset ℕ}
    (hs : p.support ⊆ s) :
    l1InProof f p = ∑ j ∈ s, f (p.coeff j) :=
  Finset.sum_subset hs fun _ _ hj => by rw [notMem_support_iff.mp hj, h0]

private theorem valueNonneg_74 (hnn : ∀ a, 0 ≤ f a) (p : R[X]) : 0 ≤ l1InProof f p :=
  Finset.sum_nonneg fun _ _ => hnn _

private theorem coeffBound_6 (h0 : f 0 = 0) (hnn : ∀ a, 0 ≤ f a) (p : R[X]) (j : ℕ) :
    f (p.coeff j) ≤ l1InProof f p := by
  by_cases hj : j ∈ p.support
  · exact Finset.single_le_sum (f := fun i => f (p.coeff i)) (fun i _ => hnn _) hj
  · rw [notMem_support_iff.mp hj, h0]
    exact valueNonneg_74 hnn p

private theorem mvPolynomialEqZero_34 : l1InProof f (0 : R[X]) = 0 := by
  simp [l1InProof]

private theorem monomialEqNatAbs (h0 : f 0 = 0) (n : ℕ) (c : R) : l1InProof f (monomial n c) =
    f c := by
  rw [coeffIdentity_7 h0 (support_monomial_subset n c), Finset.sum_singleton,
      coeff_monomial_same]

private theorem supportBound (h0 : f 0 = 0) (haddImpl : ∀ a b, f (a + b) ≤ f a + f b) (p q : R[X]) :
    l1InProof f (p + q) ≤ l1InProof f p + l1InProof f q := by
  rw [coeffIdentity_7 h0 (support_add (p := p) (q := q)),
    coeffIdentity_7 h0 (Finset.subset_union_left (s₂ := q.support)),
    coeffIdentity_7 h0 (Finset.subset_union_right (s₁ := p.support)),
        ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by rw [coeff_add]; exact haddImpl _ _

private theorem supportBound_2 (h0 : f 0 = 0) (haddImpl : ∀ a b, f (a + b) ≤ f a + f b) {ι : Type*}
    (s : Finset ι) (g : ι → R[X]) : l1InProof f (∑ i ∈ s, g i) ≤ ∑ i ∈ s, l1InProof f (g i) :=
  Finset.le_sum_of_subadditive (l1InProof f) mvPolynomialEqZero_34.le (supportBound h0 haddImpl) s g

private theorem mulBoundInProof_41 (h0 : f 0 = 0) (haddImpl : ∀ a b, f (a + b) ≤ f a + f b)
    (hmul : ∀ a b, f (a * b) ≤ f a * f b) (p q : R[X]) :
    l1InProof f (p * q) ≤ l1InProof f p * l1InProof f q := by
  calc l1InProof f (p * q)
      = l1InProof f (∑ i ∈ p.support, ∑ j ∈ q.support,
          monomial (i + j) (p.coeff i * q.coeff j)) := by
        rw [mul_eq_sum_sum]; rfl
    _ ≤ ∑ i ∈ p.support, l1InProof f (∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j)) :=
        supportBound_2 h0 haddImpl _ _
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, l1InProof f (monomial (i + j) (p.coeff i * q.coeff j)) :=
        Finset.sum_le_sum fun i _ => supportBound_2 h0 haddImpl _ _
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, f (p.coeff i) * f (q.coeff j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          rw [monomialEqNatAbs h0]; exact hmul _ _
    _ = l1InProof f p * l1InProof f q := by rw [l1InProof, l1InProof, Finset.sum_mul_sum]

private theorem mulBoundInProof_176 (h0 : f 0 = 0) (haddImpl : ∀ a b, f (a + b) ≤ f a + f b) (m : ℕ) (a : R) :
    f (m • a) ≤ m * f a := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    rw [succ_nsmul]
    push_cast
    linarith [haddImpl (m • a) a]

private theorem derivativeLeNatDegree_2 (h0 : f 0 = 0) (haddImpl : ∀ a b, f (a + b) ≤ f a + f b)
    (hnn : ∀ a, 0 ≤ f a) (p : R[X]) : l1InProof f (derivative p) ≤ p.natDegree * l1InProof f p := by
  calc l1InProof f (derivative p)
      = l1InProof f (∑ n ∈ p.support, C (p.coeff n * n) * X ^ (n - 1)) := by
        rw [derivative_apply]; rfl
    _ ≤ ∑ n ∈ p.support, l1InProof f (C (p.coeff n * n) * X ^ (n - 1)) := supportBound_2 h0 haddImpl _ _
    _ ≤ ∑ n ∈ p.support, (p.natDegree : ℝ) * f (p.coeff n) := Finset.sum_le_sum fun n hn => by
        rw [C_mul_X_pow_eq_monomial, monomialEqNatAbs h0, ← nsmul_eq_mul']
        exact (mulBoundInProof_176 h0 haddImpl n _).trans <| mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (le_natDegree_of_mem_supp n hn)) (hnn _)
    _ = p.natDegree * l1InProof f p := by rw [l1InProof, Finset.mul_sum]

end isWeightedHomogeneous_55

private def houseInProof_4 (a : 𝓞 K) : ℝ := house (a : K)

private theorem houseEqZero_7 : houseInProof_4 (0 : 𝓞 K) = 0 := by
  simp [houseInProof_4, house]

private theorem houseNonneg_4 (a : 𝓞 K) : 0 ≤ houseInProof_4 a := house_nonneg _

private theorem houseBound_28 (a b : 𝓞 K) : houseInProof_4 (a + b) ≤ houseInProof_4 a + houseInProof_4 b := by
  simpa [houseInProof_4] using house_add_le (a : K) b

private theorem houseBound_23 (a b : 𝓞 K) : houseInProof_4 (a * b) ≤ houseInProof_4 a * houseInProof_4 b := by
  simpa [houseInProof_4] using house_mul_le (a : K) b

private def houseInProof_5 (p : (𝓞 K)[X]) : ℝ := l1InProof houseInProof_4 p

private theorem houseEqZero_6 : houseInProof_5 (0 : (𝓞 K)[X]) = 0 := mvPolynomialEqZero_34

private theorem houseNonneg_3 (p : (𝓞 K)[X]) : 0 ≤ houseInProof_5 p :=
  valueNonneg_74 houseNonneg_4 p

private theorem houseBound_36 (p q : (𝓞 K)[X]) :
    houseInProof_5 (p + q) ≤ houseInProof_5 p + houseInProof_5 q :=
  supportBound houseEqZero_7 houseBound_28 p q

private theorem houseBound_27 (p q : (𝓞 K)[X]) :
    houseInProof_5 (p * q) ≤ houseInProof_5 p * houseInProof_5 q :=
  mulBoundInProof_41 houseEqZero_7 houseBound_28 houseBound_23 p q

private theorem supportHouseEqHouse_7 (P : (𝓞 K)[X][X]) : supportHouse P = l1InProof houseInProof_5 P := rfl

theorem supportHouseNonneg (P : (𝓞 K)[X][X]) : 0 ≤ supportHouse P :=
  valueNonneg_74 houseNonneg_3 P

theorem houseLeSupportHouse (P : (𝓞 K)[X][X]) (i j : ℕ) :
    house (((P.coeff i).coeff j : 𝓞 K) : K) ≤ supportHouse P :=
  (coeffBound_6 houseEqZero_7 houseNonneg_4 (P.coeff i) j).trans
    ((coeffBound_6 houseEqZero_6 houseNonneg_3 P i).trans_eq (supportHouseEqHouse_7 P).symm)

theorem supportHouseEqSupport (p : (𝓞 K)[X]) :
    supportHouse (C p) = ∑ j ∈ p.support, house ((p.coeff j : 𝓞 K) : K) := by
  rw [supportHouseEqHouse_7, ← monomial_zero_left, monomialEqNatAbs houseEqZero_6]
  rfl

theorem supportHouseBound_2 (P Q : (𝓞 K)[X][X]) : supportHouse (P + Q) ≤ supportHouse P + supportHouse Q :=
  supportBound houseEqZero_6 houseBound_36 P Q

theorem supportHouseBound (P Q : (𝓞 K)[X][X]) : supportHouse (P * Q) ≤ supportHouse P * supportHouse Q :=
  mulBoundInProof_41 houseEqZero_6 houseBound_36 houseBound_27 P Q

theorem supportHouseLeMax (P : (𝓞 K)[X][X]) (n : ℕ) : supportHouse (P ^ n) ≤ max 1 (supportHouse P) ^ n := by
  induction n with
  | zero =>
    have h1 : house (1 : K) = 1 := by simpa using house_pow (1 : K) 0
    rw [pow_zero, pow_zero, supportHouseEqHouse_7, ← C_1, ← monomial_zero_left,
      monomialEqNatAbs houseEqZero_6, houseInProof_5, ← C_1, ← monomial_zero_left,
      monomialEqNatAbs houseEqZero_7, houseInProof_4]
    simp [h1]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (supportHouseBound _ _).trans <| mul_le_mul ih (le_max_right _ _) (supportHouseNonneg P)
      (pow_nonneg (zero_le_one.trans (le_max_left _ _)) n)

theorem supportHouseLeNatDegree (P : (𝓞 K)[X][X]) :
    supportHouse (derivative P) ≤ P.natDegree * supportHouse P :=
  derivativeLeNatDegree_2 houseEqZero_6 houseBound_36 houseNonneg_3 P

theorem supportHouseBound_16 (P : (𝓞 K)[X][X]) (n : ℕ) (hn : ∀ i, (P.coeff i).natDegree ≤ n) :
    supportHouse (P.sum fun i p => monomial i (derivative p)) ≤ n * supportHouse P := by
  rw [supportHouseEqHouse_7, supportHouseEqHouse_7, Polynomial.sum_def]
  calc l1InProof houseInProof_5 (∑ i ∈ P.support, monomial i (derivative (P.coeff i)))
      ≤ ∑ i ∈ P.support, l1InProof houseInProof_5 (monomial i (derivative (P.coeff i))) :=
        supportBound_2 houseEqZero_6 houseBound_36 _ _
    _ ≤ ∑ i ∈ P.support, (n : ℝ) * houseInProof_5 (P.coeff i) := Finset.sum_le_sum fun i _ => by
        rw [monomialEqNatAbs houseEqZero_6]
        exact (derivativeLeNatDegree_2 houseEqZero_7 houseBound_28 houseNonneg_4 _).trans <|
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hn i)) (houseNonneg_3 _)
    _ = n * l1InProof houseInProof_5 P := by rw [l1InProof, Finset.mul_sum]

private theorem houseLeExp_8 {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ} (h : SizedImpl P n Λ)
    (i j : ℕ) :
    house (((P.coeff i).coeff j : 𝓞 K) : K) ≤ Real.exp Λ := by
  have hl := (h.2 i).2 j
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))] at hl
  exact (le_max_right _ _).trans hl

theorem supportHouseLeExp {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ} (h : SizedImpl P n Λ) :
    supportHouse P ≤ (n + 1) ^ 2 * Real.exp Λ := by
  rw [supportHouseEqHouse_7, coeffIdentity_7 houseEqZero_6
      (supp_subset_range (Nat.lt_succ_of_le h.1))]
  calc ∑ i ∈ Finset.range (n + 1), houseInProof_5 (P.coeff i)
      ≤ ∑ i ∈ Finset.range (n + 1), ((n + 1) * Real.exp Λ : ℝ) := Finset.sum_le_sum fun i _ => by
        rw [houseInProof_5, coeffIdentity_7 houseEqZero_7
          (supp_subset_range (Nat.lt_succ_of_le (h.2 i).1))]
        calc ∑ j ∈ Finset.range (n + 1), houseInProof_4 ((P.coeff i).coeff j)
            ≤ ∑ j ∈ Finset.range (n + 1), Real.exp Λ :=
              Finset.sum_le_sum fun j _ => houseLeExp_8 h i j
          _ = (n + 1) * Real.exp Λ := by simp
    _ = (n + 1) ^ 2 * Real.exp Λ := by simp; ring

theorem sizedInProof_9 {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hdegImpl : P.natDegree ≤ n)
    (coeffInProof_54 : ∀ i, (P.coeff i).natDegree ≤ n) (h : supportHouse P ≤ Real.exp Λ) : SizedImpl P n Λ := by
  refine ⟨hdegImpl, fun i => ⟨coeffInProof_54 i, fun j => ?_⟩⟩
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  exact max_le (Real.one_le_exp hΛ) ((houseLeSupportHouse P i j).trans h)

end ExplicitBounds.PlaneModelReduction
