module
public import P.EllipticGaloisImages.WeilRepresentationForms.DerivEval

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

private noncomputable def laurentSeries_5 (f : LaurentSeries ℂ) : LaurentSeries ℂ where
  coeff n := n * f.coeff n
  isPWO_support' := f.isPWO_support.mono fun n hn => by
    simp only [Function.mem_support, ne_eq, HahnSeries.mem_support] at hn ⊢
    exact right_ne_zero_of_mul hn

private theorem laurentSeriesEqCoeff_2 (f : LaurentSeries ℂ) (n : ℤ) : (laurentSeries_5 f).coeff n = n * f.coeff n :=
  rfl

private theorem laurentSeriesSubsetSupport (f : LaurentSeries ℂ) : (laurentSeries_5 f).support ⊆ f.support :=
  fun n hn => by
    rw [HahnSeries.mem_support, laurentSeriesEqCoeff_2] at hn
    exact (HahnSeries.mem_support _ _).2 (right_ne_zero_of_mul hn)

private theorem laurentSeriesIdentity_8 (f g : LaurentSeries ℂ) : laurentSeries_5 (f + g) = laurentSeries_5 f + laurentSeries_5 g := by
  ext n
  simp only [laurentSeriesEqCoeff_2, HahnSeries.coeff_add, mul_add]

private theorem algebraMapEqCoeff_3 (c : ℂ) (f : LaurentSeries ℂ) (n : ℤ) :
    (algebraMap ℂ (LaurentSeries ℂ) c * f).coeff n = c * f.coeff n := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

private theorem laurentSeriesEqAlgebraMap_2 (c : ℂ) (f : LaurentSeries ℂ) :
    laurentSeries_5 (algebraMap ℂ (LaurentSeries ℂ) c * f) = algebraMap ℂ (LaurentSeries ℂ) c * laurentSeries_5 f := by
  ext n
  rw [laurentSeriesEqCoeff_2, algebraMapEqCoeff_3, algebraMapEqCoeff_3, laurentSeriesEqCoeff_2]
  ring

private theorem laurentSeriesEqZero_4 : laurentSeries_5 1 = 0 := by
  ext n
  rw [laurentSeriesEqCoeff_2, HahnSeries.coeff_one, HahnSeries.coeff_zero]
  split_ifs with h <;> simp [h]

private theorem laurentSeriesIdentity_11 (f g : LaurentSeries ℂ) :
    laurentSeries_5 (f * g) = laurentSeries_5 f * g + f * laurentSeries_5 g := by
  ext n
  rw [HahnSeries.coeff_add, HahnSeries.coeff_mul_left' f.isPWO_support (laurentSeriesSubsetSupport f),
    HahnSeries.coeff_mul_right' g.isPWO_support (laurentSeriesSubsetSupport g), laurentSeriesEqCoeff_2,
    HahnSeries.coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ijImpl hij => ?_
  obtain ⟨-, -, hsum⟩ := Finset.mem_antidiagonal.1 hij
  rw [laurentSeriesEqCoeff_2, laurentSeriesEqCoeff_2, ← hsum]
  push_cast
  ring

private theorem laurentSeriesEqZero_3 (f : LaurentSeries ℂ) : (laurentSeries_5 f).coeff 0 = 0 := by
  simp [laurentSeriesEqCoeff_2]

private theorem laurentSeriesIdentity_7 (J : LaurentSeries ℂ) (n : ℕ) :
    J * laurentSeries_5 (J ^ n) = (n : LaurentSeries ℂ) * (J ^ n * laurentSeries_5 J) := by
  induction n with
  | zero => simp [laurentSeriesEqZero_4]
  | succ n ih =>
    rw [pow_succ, laurentSeriesIdentity_11]
    push_cast
    linear_combination J * ih

private theorem laurentSeriesEqCoeff_5 (k : ℕ) (x : LaurentSeries ℂ) (n : ℤ) :
    ((k : LaurentSeries ℂ) * x).coeff n = k * x.coeff n := by
  rw [← nsmul_eq_mul, HahnSeries.coeff_smul, nsmul_eq_mul]

private theorem laurentSeriesEqZero_5 {J : LaurentSeries ℂ} (hJImpl : J ≠ 0) (k a : ℕ) :
    (J ^ k * laurentSeries_5 (J ^ a)).coeff 0 = 0 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [laurentSeriesEqZero_4]
  have key : ((k + a : ℕ) : LaurentSeries ℂ) * (J ^ k * laurentSeries_5 (J ^ a)) =
      (a : LaurentSeries ℂ) * laurentSeries_5 (J ^ (k + a)) := by
    refine mul_left_cancel₀ hJImpl ?_
    linear_combination ((k + a : ℕ) : LaurentSeries ℂ) * J ^ k * laurentSeriesIdentity_7 J a -
      (a : LaurentSeries ℂ) * laurentSeriesIdentity_7 J (k + a)
  have := congrArg (fun x : LaurentSeries ℂ => x.coeff 0) key
  simp only [laurentSeriesEqCoeff_5, laurentSeriesEqZero_3, mul_zero] at this
  exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast (by omega : k + a ≠ 0))

private theorem laurentSeriesEqZero_6 {J : LaurentSeries ℂ} (hJImpl : J ≠ 0)
    (P : Polynomial ℂ) (k : ℕ) : (J ^ k * laurentSeries_5 (Polynomial.aeval J P)).coeff 0 = 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, laurentSeriesIdentity_8, mul_add, HahnSeries.coeff_add, hP, hQ, add_zero]
  | monomial a c =>
    rw [Polynomial.aeval_monomial, laurentSeriesEqAlgebraMap_2, mul_left_comm, algebraMapEqCoeff_3,
      laurentSeriesEqZero_5 hJImpl, mul_zero]

private theorem addLeTotalDegree {x : LaurentSeries ℂ} {a n : ℤ} (hx : ∀ m < a, x.coeff m = 0)
    (hn : n ∈ x.support) : a ≤ n := by
  by_contra h
  exact (HahnSeries.mem_support _ _).1 hn (hx n (not_le.1 h))

private theorem coeffEqZero_120 {x y : LaurentSeries ℂ} {a b : ℤ} (hx : ∀ m < a, x.coeff m = 0)
    (hy : ∀ m < b, y.coeff m = 0) {n : ℤ} (hn : n < a + b) : (x * y).coeff n = 0 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ijImpl hij => ?_
  obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hij
  have := addLeTotalDegree hx h1
  have := addLeTotalDegree hy h2
  omega

private theorem coeffIdentity_277 {x y : LaurentSeries ℂ} {a b : ℤ} (hx : ∀ m < a, x.coeff m = 0)
    (hy : ∀ m < b, y.coeff m = 0) : (x * y).coeff (a + b) = x.coeff a * y.coeff b := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_single (a, b) (fun ijImpl hij hNeInProof => ?_) (fun hab => ?_)
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hij
    have := addLeTotalDegree hx h1
    have := addLeTotalDegree hy h2
    exact absurd (Prod.ext (by omega) (by omega)) hNeInProof
  · by_cases ha : x.coeff a = 0
    · rw [ha, zero_mul]
    by_cases hb : y.coeff b = 0
    · rw [hb, mul_zero]
    exact absurd (Finset.mem_antidiagonal.2 ⟨(HahnSeries.mem_support _ _).2 ha,
      (HahnSeries.mem_support _ _).2 hb, rfl⟩) hab

private theorem coeffIdentity_40 {J : LaurentSeries ℂ} (hJImpl : J.coeff (-1) = 1)
    (hJ' : ∀ n < -1, J.coeff n = 0) (a : ℕ) :
    (J ^ a).coeff (-(a : ℤ)) = 1 ∧ ∀ n < -(a : ℤ), (J ^ a).coeff n = 0 := by
  induction a with
  | zero =>
    refine ⟨by simp, fun n hn => ?_⟩
    rw [pow_zero, HahnSeries.coeff_one]
    split_ifs with h0
    · exact absurd h0 (by omega)
    · rfl
  | succ a ih =>
    rw [pow_succ]
    refine ⟨?_, fun n hn => coeffEqZero_120 ih.2 hJ' (by omega)⟩
    have e : -((a + 1 : ℕ) : ℤ) = -(a : ℤ) + -1 := by push_cast; ring
    rw [e, coeffIdentity_277 ih.2 hJ', ih.1, hJImpl, one_mul]

private theorem laurentSeriesEqCoeff_3 (J : LaurentSeries ℂ) (a : ℕ) (c : ℂ) (n : ℤ) :
    (laurentSeries_5 (Polynomial.aeval J (Polynomial.monomial a c))).coeff n = c * (n * (J ^ a).coeff n) := by
  rw [Polynomial.aeval_monomial, laurentSeriesEqCoeff_2, algebraMapEqCoeff_3]
  ring

private theorem coeffEqH {J : LaurentSeries ℂ} (hJImpl : J.coeff (-1) = 1)
    (hJ' : ∀ n < -1, J.coeff n = 0) (N : ℕ) :
    ∀ h : LaurentSeries ℂ, (∀ k : ℕ, (J ^ k * h).coeff 0 = 0) → (∀ n < -(N : ℤ), h.coeff n = 0) →
      ∃ P : Polynomial ℂ, laurentSeries_5 (Polynomial.aeval J P) = h := by
  have hJ0Impl : J ≠ 0 := fun h0 => by simp [h0] at hJImpl
  induction N with
  | zero =>
    intro h hh hlowImpl
    refine ⟨0, ?_⟩
    rw [map_zero]
    by_contra hNeInProof
    have hne' : h ≠ 0 := fun h0 => hNeInProof (by
      rw [h0]; ext n; rw [laurentSeriesEqCoeff_2, HahnSeries.coeff_zero, mul_zero])
    have hm : h.coeff h.order ≠ 0 :=
      HahnSeries.leadingCoeff_eq (x := h) ▸ HahnSeries.leadingCoeff_ne_zero.2 hne'
    have h0 : h.coeff 0 = 0 := by simpa using hh 0
    have hpos : 0 < h.order := by
      rcases lt_trichotomy h.order 0 with h1 | h1 | h1
      · exact absurd (hlowImpl _ (by simpa using h1)) hm
      · exact absurd (h1 ▸ h0) hm
      · exact h1
    have key := coeffIdentity_277 (y := h) (b := h.order) (coeffIdentity_40 hJImpl hJ' h.order.toNat).2
      (fun m hm' => HahnSeries.coeff_eq_zero_of_lt_order hm')
    rw [(coeffIdentity_40 hJImpl hJ' h.order.toNat).1, one_mul, Int.toNat_of_nonneg hpos.le,
      neg_add_cancel] at key
    exact hm (key ▸ hh h.order.toNat)
  | succ N ih =>
    intro h hh hlowImpl
    obtain ⟨c, hc⟩ : ∃ c, h.coeff (-((N + 1 : ℕ) : ℤ)) = c := ⟨_, rfl⟩
    set Q : Polynomial ℂ := Polynomial.monomial (N + 1) (-(c / (N + 1)))
    obtain ⟨P, hP⟩ := ih (h - laurentSeries_5 (Polynomial.aeval J Q))
      (fun k => by
        rw [mul_sub, HahnSeries.coeff_sub, hh, laurentSeriesEqZero_6 hJ0Impl, sub_zero])
      (fun n hn => by
        rw [HahnSeries.coeff_sub, laurentSeriesEqCoeff_3]
        rcases lt_or_eq_of_le (show n ≤ -((N + 1 : ℕ) : ℤ) by omega) with h1 | h1
        · rw [hlowImpl n h1, (coeffIdentity_40 hJImpl hJ' (N + 1)).2 n h1]
          ring
        · rw [h1, hc, (coeffIdentity_40 hJImpl hJ' (N + 1)).1]
          have : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
          push_cast
          field_simp
          ring)
    exact ⟨P + Q, by rw [map_add, laurentSeriesIdentity_8, hP, sub_add_cancel]⟩

theorem coeffEqPolynomial {J h : LaurentSeries ℂ} (hJImpl : J.coeff (-1) = 1)
    (hJ' : ∀ n < -1, J.coeff n = 0) (hh : ∀ k : ℕ, (J ^ k * h).coeff 0 = 0) :
    ∃ P : Polynomial ℂ, ∀ n : ℤ, h.coeff n = n * (Polynomial.aeval J P).coeff n := by
  obtain ⟨P, hP⟩ := coeffEqH hJImpl hJ' (-h.order).toNat h hh
    (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by omega))
  exact ⟨P, fun n => by rw [← hP, laurentSeriesEqCoeff_2]⟩

end Corollaries
