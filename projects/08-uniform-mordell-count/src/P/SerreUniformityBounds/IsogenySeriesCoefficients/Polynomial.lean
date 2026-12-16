module
public import P.SerreUniformityBounds.IsogenySeriesCoefficients.CoeffEqZero

@[expose] public section

namespace Corollaries

open PowerSeries

section nonunitsInProof

variable {R : Type*} [CommRing R] (s r₁ r₀ c : R) (naturalInProof_94 : ℕ → R)

private noncomputable def coeffInProof_49 : ℕ → R⟦X⟧
  | 0 => X
  | k + 1 => coeffInProof_49 k + C (-(naturalInProof_94 (k + 2) *
      coeff (k + 3) (corollariesInProof_134 s r₁ r₀ c (coeffInProof_49 k)))) * X ^ (k + 2)

private lemma coeffIdentity_282 (k : ℕ) :
    coeffInProof_49 s r₁ r₀ c naturalInProof_94 (k + 1) - coeffInProof_49 s r₁ r₀ c naturalInProof_94 k =
      C (-(naturalInProof_94 (k + 2) * coeff (k + 3) (corollariesInProof_134 s r₁ r₀ c (coeffInProof_49 s r₁ r₀ c naturalInProof_94 k)))) *
        X ^ (k + 2) := by
  rw [coeffInProof_49]; ring

private lemma powDvdCoeff_3 {k l : ℕ} (h : k ≤ l) :
    X ^ (k + 2) ∣ coeffInProof_49 s r₁ r₀ c naturalInProof_94 l - coeffInProof_49 s r₁ r₀ c naturalInProof_94 k := by
  induction l, h using Nat.le_induction with
  | base => simp
  | succ l existsDenCast ih =>
    have e : coeffInProof_49 s r₁ r₀ c naturalInProof_94 (l + 1) - coeffInProof_49 s r₁ r₀ c naturalInProof_94 k =
        (coeffInProof_49 s r₁ r₀ c naturalInProof_94 (l + 1) - coeffInProof_49 s r₁ r₀ c naturalInProof_94 l) +
          (coeffInProof_49 s r₁ r₀ c naturalInProof_94 l - coeffInProof_49 s r₁ r₀ c naturalInProof_94 k) := by ring
    rw [e, coeffIdentity_282]
    exact dvd_add (Dvd.dvd.mul_left (pow_dvd_pow X (by omega)) _) ih

private lemma powDvdCoeff_4 (k : ℕ) : X ^ 2 ∣ coeffInProof_49 s r₁ r₀ c naturalInProof_94 k - X := by
  have := powDvdCoeff_3 s r₁ r₀ c naturalInProof_94 (Nat.zero_le k)
  simpa [coeffInProof_49] using this

private lemma xDivisibility_3 {ψ : R⟦X⟧} (h : X ^ 2 ∣ ψ - X) : X ∣ ψ := by
  have : ψ = (ψ - X) + X := by ring
  rw [this]
  exact dvd_add ((dvd_pow_self X two_ne_zero).trans h) (dvd_refl X)

private lemma constantCoeffEqCoeff_7 {ψ : R⟦X⟧} (h : X ^ 2 ∣ ψ - X) :
    constantCoeff ψ = 0 ∧ coeff 1 ψ = 1 := by
  rw [X_pow_dvd_iff] at h
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  simp only [map_sub, coeff_zero_eq_constantCoeff_apply, constantCoeff_X, sub_zero,
    coeff_one_X] at h0 h1
  exact ⟨h0, sub_eq_zero.1 h1⟩

variable (hL : ∀ n, 2 ≤ n → corollariesInProof_296 s r₀ n * naturalInProof_94 n = 1)
include hL

private lemma powDvdCoeff (k : ℕ) :
    X ^ (k + 3) ∣ corollariesInProof_134 s r₁ r₀ c (coeffInProof_49 s r₁ r₀ c naturalInProof_94 k) := by
  induction k with
  | zero => simpa [coeffInProof_49] using powDivisibility_10 s r₁ r₀ c
  | succ k ih =>
    obtain ⟨h0, h1⟩ := constantCoeffEqCoeff_7 (powDvdCoeff_4 s r₁ r₀ c naturalInProof_94 k)
    set A := coeffInProof_49 s r₁ r₀ c naturalInProof_94 k
    set δ := -(naturalInProof_94 (k + 2) * coeff (k + 3) (corollariesInProof_134 s r₁ r₀ c A))
    have hA : coeffInProof_49 s r₁ r₀ c naturalInProof_94 (k + 1) = A + C δ * X ^ (k + 2) := by
      rw [coeffInProof_49]
    have hd := powDvdSub_5 s r₁ r₀ c
      (xDivisibility_3 (powDvdCoeff_4 s r₁ r₀ c naturalInProof_94 (k + 1)))
      (xDivisibility_3 (powDvdCoeff_4 s r₁ r₀ c naturalInProof_94 k)) (k + 2)
      (by rw [coeffIdentity_282]; exact Dvd.intro_left _ rfl)
    rw [X_pow_dvd_iff] at ih hd ⊢
    intro m hm
    rcases Nat.lt_or_ge m (k + 3) with hm' | hm'
    · have := hd m hm'
      rw [map_sub, ih m hm', sub_zero] at this
      exact this
    · have hmkImpl : m = k + 3 := by omega
      subst hmkImpl
      rw [hA, show k + 1 + 2 = k +    2 + 1 by ring,
        coeffIdentity_127 s r₁ r₀               c h0 h1 (by omega) δ]
      simp only [δ]
      have := hL (k + 2) (by omega)
      linear_combination (-(coeff     (k + 2 + 1) (corollariesInProof_134 s r₁ r₀ c A))) * this


private noncomputable def powerSeriesCoeff_12 : R⟦X⟧ :=
  PowerSeries.mk fun n => coeff n (coeffInProof_49 s r₁ r₀ c naturalInProof_94 n)

omit hL in
private lemma powDvdCoeff_5 (k : ℕ) :
    X ^ (k + 2) ∣ powerSeriesCoeff_12 s r₁ r₀ c naturalInProof_94 - coeffInProof_49 s r₁ r₀ c naturalInProof_94 k := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, powerSeriesCoeff_12, coeff_mk, sub_eq_zero]
  rcases le_total m k with h | h
  · have := powDvdCoeff_3 s r₁ r₀ c naturalInProof_94 h
    rw [X_pow_dvd_iff] at this
    exact (sub_eq_zero.1 (by simpa using this m (by omega))).symm
  · have := powDvdCoeff_3 s r₁ r₀ c naturalInProof_94 h
    rw [X_pow_dvd_iff] at this
    exact sub_eq_zero.1 (by simpa using this m (by omega))

omit hL in
private lemma powDvdSub_17 : X ^ 2 ∣ powerSeriesCoeff_12 s r₁ r₀ c naturalInProof_94 - X := by
  have h := dvd_add (powDvdCoeff_5 s r₁ r₀ c naturalInProof_94 0) (powDvdCoeff_4 s r₁ r₀ c naturalInProof_94 0)
  simpa using h

private lemma valueEqZero_863 : corollariesInProof_134 s r₁ r₀ c (powerSeriesCoeff_12 s r₁ r₀ c naturalInProof_94) = 0 := by
  ext m
  have hd := powDvdSub_5 s r₁ r₀ c (xDivisibility_3 (powDvdSub_17 s r₁ r₀ c naturalInProof_94))
    (xDivisibility_3 (powDvdCoeff_4 s r₁ r₀ c naturalInProof_94 m)) (m + 2) (powDvdCoeff_5 s r₁ r₀ c naturalInProof_94 m)
  have ha := powDvdCoeff s r₁ r₀ c naturalInProof_94 hL m
  rw [X_pow_dvd_iff] at hd ha
  have := hd m (by omega)
  rw [map_sub, ha m (by omega), sub_zero] at this
  rw [map_zero]; exact this

private lemma keyDvdSubEq {ψ φ : R⟦X⟧} (hψ : X ^ 2 ∣ ψ - X) (hφ : X ^ 2 ∣ φ - X)
    (hValueEqZero_31 : corollariesInProof_134 s r₁ r₀ c ψ = 0) (piTensorProductInProof : corollariesInProof_134 s r₁ r₀ c φ = 0) : ψ = φ := by
  have key : ∀ n, X ^ (n + 2) ∣ ψ - φ := by
    intro n
    induction n with
    | zero =>
      have : ψ - φ = (ψ - X) - (φ - X) := by ring
      rw [this]; exact dvd_sub hψ hφ
    | succ n ih =>
      set δ := coeff (n + 2) (ψ - φ)
      obtain ⟨h0, h1⟩ := constantCoeffEqCoeff_7 hφ
      have hφ' : X ^ 2 ∣ (φ + C δ * X ^ (n + 2)) - X := by
        have : (φ + C δ * X ^ (n + 2)) - X = (φ - X) + C δ * X ^ 2 * X ^ n := by ring
        rw [this]; exact dvd_add hφ (Dvd.dvd.mul_right (Dvd.intro_left _ rfl) _)
      have aevalInProof_80 : X ^ (n + 2 + 1) ∣ ψ - (φ + C δ * X ^ (n + 2)) := by
        rw [X_pow_dvd_iff] at ih ⊢
        intro m hm
        rcases Nat.lt_or_ge m (n + 2) with h | h
        · have := ih m h
          simp only [map_sub, map_add, coeff_C_mul_X_pow] at this ⊢
          rw [ite_eq_right (by omega)]; simpa using this
        · have hm' : m = n + 2 := by omega
          rw [hm', map_sub, map_add, coeff_C_mul_X_pow, ite_eq_left rfl]
          simp only [δ, map_sub]
          ring
      have hd := powDvdSub_5 s r₁ r₀ c (xDivisibility_3 hψ) (xDivisibility_3 hφ') _ aevalInProof_80
      rw [X_pow_dvd_iff] at hd
      have h3 := hd (n + 2 + 1) (by omega)
      rw [map_sub, hValueEqZero_31, coeffIdentity_127 s r₁ r₀ c h0 h1 (by omega) δ, piTensorProductInProof] at h3
      simp only [map_zero, zero_sub, zero_add, neg_eq_zero] at h3
      have hδ : δ = 0 := by
        have := hL (n + 2) (by omega)
        linear_combination (naturalInProof_94 (n + 2)) * h3 - δ * this
      rw [X_pow_dvd_iff] at ih ⊢
      intro m hm
      rcases Nat.lt_or_ge m (n + 2) with h | h
      · exact ih m h
      · have hm' : m = n + 2 := by omega
        subst hm'; exact hδ
  ext m
  have := key m
  rw [X_pow_dvd_iff] at this
  exact sub_eq_zero.1 (by simpa using this m (by omega))

end nonunitsInProof


section Map

variable {R S : Type*} [CommRing R] [CommRing S]

private lemma coeffDerivativeCoeffMapEq (f : R →+* S) (ψ : R⟦X⟧) :
    d⁄dX (map f ψ) = map f (d⁄dX ψ) := by
  ext n; simp [coeff_derivative, coeff_map]

private lemma mapMulMapAddEq (f : R →+* S) (s r₁ r₀ c : R) (ψ : R⟦X⟧) :
    map f (corollariesInProof_134 s r₁ r₀ c ψ) = corollariesInProof_134 (f s) (f r₁) (f r₀) (f c) (map f ψ) := by
  simp only [corollariesInProof_134, map_mul, map_add, map_sub, map_pow, coeffDerivativeCoeffMapEq, map_X, map_C,
    map_ofNat]

private lemma powDivisibility_36 (f : R →+* S) {k : ℕ} {ψ : R⟦X⟧} (h : X ^ k ∣ ψ) :
    X ^ k ∣ map f ψ := by
  simpa [map_pow, map_X] using map_dvd (map f) h

end Map

private lemma mulIdentity_1369 {K : Type*} [CommRing K] (u : K) (f : K⟦X⟧) :
    d⁄dX (C u * f) = C u * d⁄dX f := by
  rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul]

private lemma powIdentity_927 (K : Type) [Field K] {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728) (u : K)
    (ψ x y φ : K⟦X⟧) (hφ : φ = C u * ψ) (hx : x = C (j₀ : K) + X) (hy : y = C (j₀ : K) + φ) :
    (2 * d⁄dX φ * d⁄dX (d⁄dX (d⁄dX φ)) - 3 * d⁄dX (d⁄dX φ) ^ 2) *
        (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
      d⁄dX φ ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) -
      d⁄dX φ ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2) =
    C (u ^ 4) * corollariesInProof_134 (2 * (j₀ : K) - 1728) (2 * (j₀ : K) - 1968)
      ((j₀ : K) ^ 2 - 1968 * (j₀ : K) + 2654208) u ψ := by
  subst hφ hx hy
  simp only [mulIdentity_1369, corollariesInProof_134]
  rcases hj with rfl | rfl <;>
    simp only [Int.cast_zero, Int.cast_ofNat, map_zero, map_sub, map_mul, map_pow, map_add,
      map_ofNat] <;> ring

private lemma coeffEqZero_113 {s r₁ r₀ : ℚ} (q : ℕ → ℚ) (k : ℕ) :
    ∀ m i, m ≤ i → (coeff m (coeffInProof_49 (Polynomial.C s) (Polynomial.C r₁) (Polynomial.C r₀)
      Polynomial.X (fun n => Polynomial.C (q n)) k)).coeff i = 0 := by
  induction k with
  | zero =>
    intro m i hmi
    rw [coeffInProof_49, coeff_X]
    split_ifs with h
    · subst h; rw [Polynomial.coeff_one, ite_eq_right (by omega)]
    · simp
  | succ k ih =>
    intro m i hmi
    rw [coeffInProof_49, map_add, coeff_C_mul_X_pow, Polynomial.coeff_add, ih m i hmi, zero_add]
    split_ifs with h
    · subst h
      rw [Polynomial.coeff_neg, Polynomial.coeff_C_mul,
        coeffEqZero_43 (hψ := ih) (k + 3) i (by omega), mul_zero, neg_zero]
    · simp

private lemma valuePos_277 {s r₀ : ℚ} (hs : s ≠ 0) (hr : 0 < r₀) {n : ℕ} (hn : 2 ≤ n) :
    0 < corollariesInProof_296 s r₀ n := by
  have h2 : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have h1 : (0 : ℚ) < (n : ℚ) - 1 := by linarith
  have h0 : (0 : ℚ) ≤ (n : ℚ) * ((n : ℚ) - 2) := mul_nonneg (by linarith) (by linarith)
  have h3 := mul_nonneg h0 (sq_nonneg s)
  unfold corollariesInProof_296
  exact mul_pos (mul_pos (by positivity) h1) (by linarith)

private lemma powNeZero_32 {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728) {n : ℕ} (hn : 2 ≤ n) :
    corollariesInProof_296 (2 * (j₀ : ℚ) - 1728) ((j₀ : ℚ) ^ 2 - 1968 * j₀ + 2654208) n ≠ 0 := by
  refine (valuePos_277 ?_ ?_ hn).ne'
  · rcases hj with rfl | rfl <;> norm_num
  · rcases hj with rfl | rfl <;> norm_num

theorem polynomialInProof_42 : PolynomialNatDegreeCondition_14 := by
  intro j₀ hj
  set sq : ℚ := 2 * (j₀ : ℚ) - 1728 with hsq
  set hKsubInProof_5 : ℚ := 2 * (j₀ : ℚ) - 1968 with hKsubInProof_3
  set hKsubInProof : ℚ := (j₀ : ℚ) ^ 2 - 1968 * j₀ + 2654208 with hLam_42
  set q : ℕ → ℚ := fun n => (corollariesInProof_296 sq hKsubInProof n)⁻¹ with hq
  have hPolynomialIdentity_25 : ∀ n, corollariesInProof_296 (Polynomial.C sq) (Polynomial.C hKsubInProof) n =
      Polynomial.C (corollariesInProof_296 sq hKsubInProof n) := by
    intro n
    simp only [corollariesInProof_296, map_mul, map_sub, map_pow, map_add, map_natCast, map_ofNat, map_one]
  have hL : ∀ n, 2 ≤ n → corollariesInProof_296 (Polynomial.C sq) (Polynomial.C hKsubInProof) n *
      Polynomial.C (q n) = 1 := by
    intro n hn
    rw [hPolynomialIdentity_25, ← map_mul, hq, mul_inv_cancel₀ (powNeZero_32 hj hn), map_one]
  set S := powerSeriesCoeff_12 (Polynomial.C sq) (Polynomial.C hKsubInProof_5) (Polynomial.C hKsubInProof) Polynomial.X
    (fun n => Polynomial.C (q n)) with hS
  refine ⟨fun n => Polynomial.X * coeff n S, fun n => ?_, ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [Polynomial.coeff_X_mul, hS, powerSeriesCoeff_12, coeff_mk]
    exact coeffEqZero_113 q n n N (by omega)
  · intro K _ _ u φ hu
    set f : Polynomial ℚ →+* K := (Polynomial.aeval u).toRingHom with hf
    set commutesRingHom := map f S with hAlgebraicIndependentEqMap
    have hfC : ∀ a : ℚ, f (Polynomial.C a) = (a : K) := by
      intro a; simp [hf, Polynomial.aeval_C]
    have hfX : f Polynomial.X = u := by simp [hf]
    have hKsub : X ^ 2 ∣ commutesRingHom - X := by
      have := powDivisibility_36 f (powDvdSub_17 (Polynomial.C sq) (Polynomial.C hKsubInProof_5)
        (Polynomial.C hKsubInProof) Polynomial.X (fun n => Polynomial.C (q n)))
      simpa [map_sub, map_X] using this
    set submoduleMatrix_6 : K := 2 * (j₀ : K) - 1728 with hsK
    set hKsubInProof_2 : K := 2 * (j₀ : K) - 1968 with hAdicCompletion
    set hKsubInProof_6 : K := (j₀ : K) ^ 2 - 1968 * (j₀ : K) + 2654208 with hKsubInProof_4
    have hsfImpl : f (Polynomial.C sq) = submoduleMatrix_6 := by rw [hfC]; push_cast [hsq, hsK]; ring
    have hPolynomialIdentity_59 : f (Polynomial.C hKsubInProof_5) = hKsubInProof_2 := by rw [hfC]; push_cast [hKsubInProof_3, hAdicCompletion]; ring
    have hPolynomialIdentity_58 : f (Polynomial.C hKsubInProof) = hKsubInProof_6 := by rw [hfC]; push_cast [hLam_42, hKsubInProof_4]; ring
    have hLogIdentity_4 : corollariesInProof_134 submoduleMatrix_6 hKsubInProof_2 hKsubInProof_6 u commutesRingHom = 0 := by
      have := congrArg (map f) (valueEqZero_863 (Polynomial.C sq) (Polynomial.C hKsubInProof_5)
        (Polynomial.C hKsubInProof) Polynomial.X (fun n => Polynomial.C (q n)) hL)
      rw [mapMulMapAddEq, map_zero, hsfImpl, hPolynomialIdentity_59, hPolynomialIdentity_58, hfX] at this
      exact this
    have hLK : ∀ n, 2 ≤ n → corollariesInProof_296 submoduleMatrix_6 hKsubInProof_6 n * (q n : K) = 1 := by
      intro n hn
      have e : corollariesInProof_296 submoduleMatrix_6 hKsubInProof_6 n = ((corollariesInProof_296 sq hKsubInProof n : ℚ) : K) := by
        rw [← hsfImpl, ← hPolynomialIdentity_58, hfC, hfC]; simp [corollariesInProof_296]
      rw [e, hq]
      simp only [Rat.cast_inv]
      exact mul_inv_cancel₀ (Rat.cast_ne_zero.2 (powNeZero_32 hj hn))
    have huniq := fun {ψ} (h1 : X ^ 2 ∣ ψ - X) (h2 : corollariesInProof_134 submoduleMatrix_6 hKsubInProof_2 hKsubInProof_6 u ψ = 0) =>
      keyDvdSubEq submoduleMatrix_6 hKsubInProof_2 hKsubInProof_6 u (fun n => (q n : K)) hLK h1 hKsub h2 hLogIdentity_4
    have hcoeff : ∀ n, Polynomial.aeval u (Polynomial.X * coeff n S) = coeff n (C u * commutesRingHom) := by
      intro n; simp [coeff_C_mul, hAlgebraicIndependentEqMap, coeff_map, hf]
    simp only [hcoeff]
    have submoduleMatrix_21 : (C (u ^ 4) : K⟦X⟧) ≠ 0 := by
      intro h; apply hu
      have := congrArg (coeff 0) h
      simpa using this
    constructor
    · rintro ⟨h0, h1, heq⟩
      set ψ := C u⁻¹ * φ with hψ
      have hφ : φ = C u * ψ := by
        rw [hψ, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hu, map_one, one_mul]
      have hdefImpl : corollariesInProof_134 submoduleMatrix_6 hKsubInProof_2 hKsubInProof_6 u ψ = 0 := by
        have e := powIdentity_927 K hj u ψ _ _ φ hφ rfl rfl
        rw [heq _ _ rfl rfl, sub_self] at e
        exact (mul_eq_zero.1 e.symm).resolve_left submoduleMatrix_21
      have hsub : X ^ 2 ∣ ψ - X := by
        rw [X_pow_dvd_iff]
        intro m hm
        interval_cases m
        · simp [hψ, h0]
        · simp [hψ, coeff_C_mul, h1, hu]
      rw [hφ, huniq hsub hdefImpl]
      intro n; rfl
    · intro h
      have hφ : φ = C u * commutesRingHom := by ext n; exact h n
      obtain ⟨h0, h1⟩ := constantCoeffEqCoeff_7 hKsub
      refine ⟨by rw [hφ, map_mul, h0, mul_zero], by rw [hφ, coeff_C_mul, h1, mul_one], ?_⟩
      intro x y hx hy
      have e := powIdentity_927 K hj u commutesRingHom x y φ hφ hx hy
      rw [hLogIdentity_4, mul_zero] at e
      exact sub_eq_zero.1 e

end Corollaries
