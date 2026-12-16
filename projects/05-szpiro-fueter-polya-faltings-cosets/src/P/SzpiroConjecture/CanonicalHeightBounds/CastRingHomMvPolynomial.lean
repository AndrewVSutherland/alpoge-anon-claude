module
public import P.SzpiroConjecture.CanonicalHeightBounds.NegCubicDiscr

public section

namespace Corollaries

open MvPolynomial

private noncomputable def mvPolynomialInProof_565 (A B : ℤ) (i : ℕ) : MvPolynomial (Fin 2) ℚ :=
  map (Int.castRingHom ℚ) (mvPolynomialInProof_137 A B i 0)

private noncomputable def mvPolynomialInProof_460 (A B : ℤ) (i : ℕ) : MvPolynomial (Fin 2) ℚ :=
  map (Int.castRingHom ℚ) (mvPolynomialInProof_137 A B i 1)

private noncomputable def mvPolynomialInProof_457 (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) :
    MvPolynomial (Fin 2) ℚ :=
  ∏ i : Fin j, mvPolynomialInProof_565 A B i ^ (a i : ℕ) * mvPolynomialInProof_460 A B i ^ (3 - (a i : ℕ))

private lemma mvPolynomialIdentity_316 (A B : ℤ) : mvPolynomialInProof_565 A B 0 = X 0 := by
  simp [mvPolynomialInProof_565, mvPolynomialInProof_137]

private lemma mvPolynomialIdentity_189 (A B : ℤ) : mvPolynomialInProof_460 A B 0 = X 1 := by
  simp [mvPolynomialInProof_460, mvPolynomialInProof_137]

private lemma mvPolynomialIdentity_249 (A B : ℤ) (i : ℕ) :
    mvPolynomialInProof_565 A B (i + 1) =
      ((1 : ℤ) : MvPolynomial (Fin 2) ℚ) * (mvPolynomialInProof_565 A B i ^ 4 * mvPolynomialInProof_460 A B i ^ 0) +
      ((-2 * A : ℤ) : MvPolynomial (Fin 2) ℚ) * (mvPolynomialInProof_565 A B i ^ 2 * mvPolynomialInProof_460 A B i ^ 2) +
      ((-8 * B : ℤ) : MvPolynomial (Fin 2) ℚ) * (mvPolynomialInProof_565 A B i ^ 1 * mvPolynomialInProof_460 A B i ^ 3) +
      ((A ^ 2 : ℤ) : MvPolynomial (Fin 2) ℚ) * (mvPolynomialInProof_565 A B i ^ 0 * mvPolynomialInProof_460 A B i ^ 4) := by
  simp only [mvPolynomialInProof_565, mvPolynomialInProof_460, mvPolynomialInProof_137, corollariesInProof_6]
  simp
  ring

private lemma mvPolynomialIdentity_201 (A B : ℤ) (i : ℕ) :
    mvPolynomialInProof_460 A B (i + 1) =
      ((4 : ℤ) : MvPolynomial (Fin 2) ℚ) * (mvPolynomialInProof_565 A B i ^ 3 * mvPolynomialInProof_460 A B i ^ 1) +
      ((4 * A : ℤ) : MvPolynomial (Fin 2) ℚ) * (mvPolynomialInProof_565 A B i ^ 1 * mvPolynomialInProof_460 A B i ^ 3) +
      ((4 * B : ℤ) : MvPolynomial (Fin 2) ℚ) * (mvPolynomialInProof_565 A B i ^ 0 * mvPolynomialInProof_460 A B i ^ 4) := by
  simp only [mvPolynomialInProof_565, mvPolynomialInProof_460, mvPolynomialInProof_137, corollariesInProof_6]
  simp
  ring

private lemma mvPolynomialIsHomogeneous_10 (n : ℤ) :
    (n : MvPolynomial (Fin 2) ℚ).IsHomogeneous 0 := by
  simpa using isHomogeneous_C (Fin 2) (n : ℚ)

private lemma mvPolynomialIsHomogeneous_21 {u v : MvPolynomial (Fin 2) ℚ} {d : ℕ} (hu : u.IsHomogeneous d)
    (hvImpl : v.IsHomogeneous d) (c : ℤ) {k l : ℕ} (existsDenCast : k + l = 4) :
    ((c : MvPolynomial (Fin 2) ℚ) * (u ^ k * v ^ l)).IsHomogeneous (4 * d) := by
  have h := (mvPolynomialIsHomogeneous_10 c).mul ((hu.pow k).mul (hvImpl.pow l))
  convert h using 1
  rw [← existsDenCast]
  ring

private lemma mvPolynomialIsHomogeneous_25 (A B : ℤ) (i : ℕ) :
    (mvPolynomialInProof_565 A B i).IsHomogeneous (4 ^ i) ∧ (mvPolynomialInProof_460 A B i).IsHomogeneous (4 ^ i) := by
  induction i with
  | zero =>
    rw [mvPolynomialIdentity_316, mvPolynomialIdentity_189, pow_zero]
    exact ⟨isHomogeneous_X ℚ 0, isHomogeneous_X ℚ 1⟩
  | succ i ih =>
    obtain ⟨hu, hvImpl⟩ := ih
    rw [mvPolynomialIdentity_249, mvPolynomialIdentity_201, pow_succ' (4 : ℕ) i]
    refine ⟨?_, ?_⟩
    · exact (((mvPolynomialIsHomogeneous_21 hu hvImpl _ (k := 4) (l := 0) rfl).add
        (mvPolynomialIsHomogeneous_21 hu hvImpl _ (k := 2) (l := 2) rfl)).add
        (mvPolynomialIsHomogeneous_21 hu hvImpl _ (k := 1) (l := 3) rfl)).add
        (mvPolynomialIsHomogeneous_21 hu hvImpl _ (k := 0) (l := 4) rfl)
    · exact ((mvPolynomialIsHomogeneous_21 hu hvImpl _ (k := 3) (l := 1) rfl).add
        (mvPolynomialIsHomogeneous_21 hu hvImpl _ (k := 1) (l := 3) rfl)).add
        (mvPolynomialIsHomogeneous_21 hu hvImpl _ (k := 0) (l := 4) rfl)

private lemma isRelPrimeInProof_6 {x y : MvPolynomial (Fin 2) ℚ} (h : IsRelPrime x y) (m : ℕ) :
    IsRelPrime (x ^ m) y := by
  induction m with
  | zero => simpa using isRelPrime_one_left
  | succ m ih => rw [pow_succ]; exact ih.mul_left h

private lemma isRelPrimeInProof_3 {x y : MvPolynomial (Fin 2) ℚ} (h : IsRelPrime x y) (m n : ℕ) :
    IsRelPrime (x ^ m) (y ^ n) :=
  isRelPrimeInProof_6 (isRelPrimeInProof_6 h.symm n).symm m

private lemma isUnitMvPolynomial_3 {A B : ℤ} (hΔ : negCubicDiscr A B ≠ 0) :
    IsUnit ((4 * negCubicDiscr A B : ℤ) : MvPolynomial (Fin 2) ℚ) := by
  rw [← map_intCast (C : ℚ →+* MvPolynomial (Fin 2) ℚ)]
  refine (isUnit_iff_ne_zero.mpr ?_).map C
  exact_mod_cast mul_ne_zero four_ne_zero hΔ

private lemma isRelPrimeMvPolynomial {A B : ℤ} (hΔ : negCubicDiscr A B ≠ 0) (i : ℕ) :
    IsRelPrime (mvPolynomialInProof_565 A B i) (mvPolynomialInProof_460 A B i) := by
  induction i with
  | zero =>
    rw [mvPolynomialIdentity_316, mvPolynomialIdentity_189]
    exact (X_prime (i := (0 : Fin 2))).irreducible.isRelPrime_iff_not_dvd.mpr
      (by rw [X_dvd_X]; decide)
  | succ i ih =>
    intro d hU hV
    set u := mvPolynomialInProof_565 A B i
    set v := mvPolynomialInProof_460 A B i
    have hMvPolynomialIdentity_29 : ((4 * negCubicDiscr A B : ℤ) : MvPolynomial (Fin 2) ℚ) * v ^ 7 =
        (12 * u ^ 2 * v + 16 * (A : MvPolynomial (Fin 2) ℚ) * v ^ 3) * mvPolynomialInProof_565 A B (i + 1) -
        (3 * u ^ 3 - 5 * (A : MvPolynomial (Fin 2) ℚ) * u * v ^ 2 -
          27 * (B : MvPolynomial (Fin 2) ℚ) * v ^ 3) * mvPolynomialInProof_460 A B (i + 1) := by
      rw [mvPolynomialIdentity_249, mvPolynomialIdentity_201, negCubicDiscr]
      push_cast
      ring
    have hMvPolynomialIdentity_58 : ((4 * negCubicDiscr A B : ℤ) : MvPolynomial (Fin 2) ℚ) * u ^ 7 =
        (4 * ((negCubicDiscr A B : ℤ) : MvPolynomial (Fin 2) ℚ) * u ^ 3 -
          4 * (A : MvPolynomial (Fin 2) ℚ) ^ 2 * (B : MvPolynomial (Fin 2) ℚ) * u ^ 2 * v +
          4 * (A : MvPolynomial (Fin 2) ℚ) * (3 * (A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            22 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * u * v ^ 2 +
          12 * (B : MvPolynomial (Fin 2) ℚ) * ((A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            8 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * v ^ 3) * mvPolynomialInProof_565 A B (i + 1) +
        ((A : MvPolynomial (Fin 2) ℚ) ^ 2 * (B : MvPolynomial (Fin 2) ℚ) * u ^ 3 +
          (A : MvPolynomial (Fin 2) ℚ) * (5 * (A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            32 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * u ^ 2 * v +
          2 * (B : MvPolynomial (Fin 2) ℚ) * (13 * (A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            96 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * u * v ^ 2 -
          3 * (A : MvPolynomial (Fin 2) ℚ) ^ 2 * ((A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            8 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * v ^ 3) * mvPolynomialInProof_460 A B (i + 1) := by
      rw [mvPolynomialIdentity_249, mvPolynomialIdentity_201, negCubicDiscr]
      push_cast
      ring
    have hRangeNotMem : d ∣ v ^ 7 := (isUnitMvPolynomial_3 hΔ).dvd_mul_left.mp
      (hMvPolynomialIdentity_29 ▸ dvd_sub (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _))
    have hdu : d ∣ u ^ 7 := (isUnitMvPolynomial_3 hΔ).dvd_mul_left.mp
      (hMvPolynomialIdentity_58 ▸ dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _))
    exact isRelPrimeInProof_3 ih 7 7 hdu hRangeNotMem

private lemma mvPolynomialNeZero_23 {A B : ℤ} (hΔ : negCubicDiscr A B ≠ 0) (i : ℕ) :
    mvPolynomialInProof_460 A B i ≠ 0 := by
  intro h0
  have hunit : IsUnit (mvPolynomialInProof_565 A B i) :=
    isRelPrimeMvPolynomial hΔ i dvd_rfl (h0 ▸ dvd_zero _)
  have hle := totalDegree_le_of_dvd_of_isDomain hunit.dvd one_ne_zero
  rw [totalDegree_one, (mvPolynomialIsHomogeneous_25 A B i).1.totalDegree hunit.ne_zero] at hle
  have hpos : 1 ≤ 4 ^ i := Nat.one_le_pow _ _ (by norm_num)
  omega

private lemma cEqZero_4 {u v a : MvPolynomial (Fin 2) ℚ} {d m k : ℕ} (huv : IsRelPrime u v)
    (hvImpl : v.IsHomogeneous d) (hv0Impl : v ≠ 0) (ha : a.IsHomogeneous m) (hm : m < d)
    (hdvd : v ∣ a * u ^ k) : a = 0 := by
  have hrel : IsRelPrime v (u ^ k) := by simpa using isRelPrimeInProof_3 huv.symm 1 k
  have h1 : v ∣ a := hrel.dvd_of_dvd_mul_right hdvd
  by_contra ha0
  have hle := totalDegree_le_of_dvd_of_isDomain h1 ha0
  rw [hvImpl.totalDegree hv0Impl, ha.totalDegree ha0] at hle
  omega

private lemma valueEqZero_610 {u v : MvPolynomial (Fin 2) ℚ} {d m : ℕ}
    (huv : IsRelPrime u v) (hvImpl : v.IsHomogeneous d) (hv0Impl : v ≠ 0) (hm : m < d)
    {a : Fin 4 → MvPolynomial (Fin 2) ℚ} (ha : ∀ e, (a e).IsHomogeneous m)
    (h : ∑ e : Fin 4, a e * (u ^ (e : ℕ) * v ^ (3 - (e : ℕ))) = 0) : ∀ e, a e = 0 := by
  have h' : a 0 * v ^ 3 + a 1 * (u * v ^ 2) + a 2 * (u ^ 2 * v) + a 3 * u ^ 3 = 0 := by
    simp [Fin.sum_univ_four] at h
    linear_combination h
  have h3 : a 3 = 0 := cEqZero_4 (k := 3) huv hvImpl hv0Impl (ha 3) hm
    ⟨-(a 0 * v ^ 2 + a 1 * (u * v) + a 2 * u ^ 2), by linear_combination h'⟩
  have g2 : a 0 * v ^ 2 + a 1 * (u * v) + a 2 * u ^ 2 = 0 := by
    have : v * (a 0 * v ^ 2 + a 1 * (u * v) + a 2 * u ^ 2) = 0 := by
      linear_combination h' - u ^ 3 * h3
    exact (mul_eq_zero.mp this).resolve_left hv0Impl
  have h2 : a 2 = 0 := cEqZero_4 (k := 2) huv hvImpl hv0Impl (ha 2) hm
    ⟨-(a 0 * v + a 1 * u), by linear_combination g2⟩
  have g1 : a 0 * v + a 1 * u = 0 := by
    have : v * (a 0 * v + a 1 * u) = 0 := by linear_combination g2 - u ^ 2 * h2
    exact (mul_eq_zero.mp this).resolve_left hv0Impl
  have h1 : a 1 = 0 := cEqZero_4 (k := 1) huv hvImpl hv0Impl (ha 1) hm
    ⟨-a 0, by linear_combination g1⟩
  have h0 : a 0 = 0 := by
    have : v * a 0 = 0 := by linear_combination g1 - u * h1
    exact (mul_eq_zero.mp this).resolve_left hv0Impl
  intro e
  fin_cases e
  exacts [h0, h1, h2, h3]

private lemma mvPolynomialIdentity_294 (A B : ℤ) (j : ℕ) (a : Fin (j + 1) → Fin 4) :
    mvPolynomialInProof_457 A B (j + 1) a = mvPolynomialInProof_457 A B j (Fin.init a) *
      (mvPolynomialInProof_565 A B j ^ (a (Fin.last j) : ℕ) * mvPolynomialInProof_460 A B j ^ (3 - (a (Fin.last j) : ℕ))) := by
  rw [mvPolynomialInProof_457, Fin.prod_univ_castSucc]
  simp [mvPolynomialInProof_457, Fin.init]

private lemma mvPolynomialIsHomogeneous_38 (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) :
    (mvPolynomialInProof_457 A B j a).IsHomogeneous (4 ^ j - 1) := by
  induction j with
  | zero => simpa [mvPolynomialInProof_457] using isHomogeneous_one (σ := Fin 2) (R := ℚ)
  | succ j ih =>
    rw [mvPolynomialIdentity_294]
    obtain ⟨hu, hvImpl⟩ := mvPolynomialIsHomogeneous_25 A B j
    have h := (ih (Fin.init a)).mul ((hu.pow (a (Fin.last j) : ℕ)).mul
      (hvImpl.pow (3 - (a (Fin.last j) : ℕ))))
    convert h using 1
    have he : (a (Fin.last j) : ℕ) < 4 := (a (Fin.last j)).isLt
    have hpos : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
    rw [← mul_add, Nat.add_sub_cancel' (by omega), pow_succ]
    omega

private lemma linearIndependentMvPolynomial_2 {A B : ℤ} (hΔ : negCubicDiscr A B ≠ 0) (j : ℕ) :
    LinearIndependent ℚ (mvPolynomialInProof_457 A B j) := by
  induction j with
  | zero =>
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    rw [Fintype.sum_unique, mvPolynomialInProof_457, Fin.prod_univ_zero, smul_eq_zero] at hg
    convert hg.resolve_right one_ne_zero using 2
  | succ j ih =>
    rw [Fintype.linearIndependent_iff] at ih ⊢
    intro g hg
    have hsum : ∑ e : Fin 4, (∑ b : Fin j → Fin 4, g (Fin.snoc b e) • mvPolynomialInProof_457 A B j b) *
        (mvPolynomialInProof_565 A B j ^ (e : ℕ) * mvPolynomialInProof_460 A B j ^ (3 - (e : ℕ))) = 0 := by
      rw [← hg, ← (Fin.snocEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [Fin.snocEquiv, mvPolynomialIdentity_294, Fin.init_snoc, Fin.snoc_last]
    have hpos : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have hzeroImpl := valueEqZero_610 (isRelPrimeMvPolynomial hΔ j) (mvPolynomialIsHomogeneous_25 A B j).2
      (mvPolynomialNeZero_23 hΔ j) (m := 4 ^ j - 1) (by omega)
      (fun e => IsHomogeneous.sum _ _ _ fun b _ => by
        rw [smul_eq_C_mul]
        exact (mvPolynomialIsHomogeneous_38 A B j b).C_mul _) hsum
    intro a
    rw [← Fin.snoc_init_self a]
    exact ih (fun b => g (Fin.snoc b (a (Fin.last j)))) (hzeroImpl _) (Fin.init a)

private lemma castRingHomEqMvPolynomial_2 (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) :
    map (Int.castRingHom ℚ) (mvPolynomialInProof_126 A B j a) = mvPolynomialInProof_457 A B j a := by
  simp [mvPolynomialInProof_126, mvPolynomialInProof_457, mvPolynomialInProof_565, mvPolynomialInProof_460, map_prod]

theorem castRingHomMvPolynomial_2 : LinearIndependentMvPolynomial_2 := by
  intro A B hΔ j
  have h : (fun a : Fin j → Fin 4 => map (Int.castRingHom ℚ) (mvPolynomialInProof_126 A B j a)) =
      mvPolynomialInProof_457 A B j := funext (castRingHomEqMvPolynomial_2 A B j)
  rw [h]
  exact linearIndependentMvPolynomial_2 hΔ j

end Corollaries
