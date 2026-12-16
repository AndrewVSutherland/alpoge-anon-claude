import Mathlib
import P.IntegralShimuraModels.IntegralLieConnections.RowMat

set_option autoImplicit false
noncomputable section

namespace PureShimura.IntegralLieConnections
open Matrix

section yInProof_7
variable {M : Type} [AddCommGroup M]

theorem xEqZero_47 (sep : ∀ x : M, (∀ k : ℕ, ∃ y : M, x = ((3 : ℤ) ^ k) • y) → x = 0)
    (P : M → Prop) (h : ∀ x, P x → ∃ x', x = (3 : ℤ) • x' ∧ P x') : ∀ x, P x → x = 0 := by
  intro x hx
  apply sep
  intro k
  induction k generalizing x with
  | zero => exact ⟨x, by simp⟩
  | succ k ih =>
    obtain ⟨x', rfl, hx'⟩ := h x hx
    obtain ⟨y, rfl⟩ := ih x' hx'
    exact ⟨y, by rw [smul_smul, ← pow_succ']⟩

variable (T : Module.End ℤ M) (hT : ∀ x, ∃ y, T x = x + (3 : ℤ) • y)
include hT

theorem powEqAdd_28 (i : ℕ) : ∀ x, ∃ y, (T ^ i) x = x + (3 : ℤ) • y := by
  induction i with
  | zero => intro x; exact ⟨0, by simp⟩
  | succ i ih =>
    intro x
    obtain ⟨y, hy⟩ := hT x
    obtain ⟨z, hz⟩ := ih x
    refine ⟨z + (T ^ i) y, ?_⟩
    rw [pow_succ, Module.End.mul_apply, hy, map_add, map_zsmul, hz]
    module
omit hT

def endInProof_22 (m : ℕ) : Module.End ℤ M := ∑ i ∈ Finset.range m, T ^ i

theorem subEqPow_12 (m : ℕ) (x : M) : endInProof_22 T m (T x - x) = (T ^ m) x - x := by
  induction m with
  | zero => simp [endInProof_22]
  | succ m ih =>
    rw [endInProof_22, Finset.sum_range_succ, LinearMap.add_apply, ← endInProof_22, ih, map_sub, pow_succ,
      Module.End.mul_apply]
    abel
include hT

theorem xEqZero_52 (aevalMemSubmodule_2 : ∀ x : M, (3 : ℤ) • x = 0 → x = 0)
    (sep : ∀ x : M, (∀ k : ℕ, ∃ y : M, x = ((3 : ℤ) ^ k) • y) → x = 0)
    (m : ℕ) (hm : ¬ 3 ∣ m) : ∀ x, endInProof_22 T m x = 0 → x = 0 := by
  apply xEqZero_47 sep
  intro x hx
  choose y hy using powEqAdd_28 T hT
  have e : endInProof_22 T m x = (m : ℤ) • x + (3 : ℤ) • ∑ i ∈ Finset.range m, y i x := by
    rw [endInProof_22, LinearMap.sum_apply]
    simp only [hy, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.smul_sum,
      natCast_zsmul]
  rw [hx] at e
  have isRelPrimeBind : Nat.Coprime 3 m := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hm
  have g : Int.gcd (m : ℤ) 3 = 1 := by
    have := Int.gcd_natCast_natCast m 3
    rw [Nat.Coprime.gcd_eq_one isRelPrimeBind.symm] at this
    exact_mod_cast this
  have cardMemIdeal := Int.gcd_eq_gcd_ab (m : ℤ) 3
  rw [g] at cardMemIdeal
  set z := ∑ i ∈ Finset.range m, y i x
  have hx' : x = (3 : ℤ) • (Int.gcdB (m : ℤ) 3 • x - Int.gcdA (m : ℤ) 3 • z) := by
    have h2 : (m : ℤ) • x = -((3 : ℤ) • z) := by rw [eq_neg_iff_add_eq_zero]; exact e.symm
    calc x = ((m : ℤ) * Int.gcdA (m : ℤ) 3 + 3 * Int.gcdB (m : ℤ) 3 : ℤ) • x := by rw [← cardMemIdeal]; simp
      _ = Int.gcdA (m : ℤ) 3 • ((m : ℤ) • x) + (3 * Int.gcdB (m : ℤ) 3) • x := by
        rw [add_smul, mul_comm (m : ℤ), mul_smul]
      _ = _ := by rw [h2]; module
  refine ⟨_, hx', ?_⟩
  apply aevalMemSubmodule_2
  rw [← map_zsmul, ← hx', hx]

theorem xEqZero_66 (aevalMemSubmodule_2 : ∀ x : M, (3 : ℤ) • x = 0 → x = 0)
    (sep : ∀ x : M, (∀ k : ℕ, ∃ y : M, x = ((3 : ℤ) ^ k) • y) → x = 0) :
    ∀ x, endInProof_22 T 3 x = 0 → x = 0 := by
  apply xEqZero_47 sep
  intro x hx
  obtain ⟨y, hy⟩ := hT x
  obtain ⟨w, hw⟩ := hT y
  have e : endInProof_22 T 3 x = (3 : ℤ) • (x + (3 : ℤ) • y + (3 : ℤ) • w) := by
    simp only [endInProof_22, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, LinearMap.add_apply,
      pow_zero, pow_one, pow_two, Module.End.mul_apply, Module.End.one_apply]
    rw [hy, map_add, map_zsmul, hy, hw]
    module
  rw [hx] at e
  have h0 := aevalMemSubmodule_2 _ e.symm
  refine ⟨-(y + w), ?_, ?_⟩
  · rw [← sub_eq_zero]; rw [← h0]; module
  · apply aevalMemSubmodule_2
    rw [← map_zsmul]
    have : (3 : ℤ) • -(y + w) = x := by rw [← sub_eq_zero, ← neg_eq_zero, ← h0]; module
    rw [this, hx]
omit hT

theorem xIdentity_180 (aevalMemSubmodule_2 : ∀ x : M, (3 : ℤ) • x = 0 → x = 0)
    (sep : ∀ x : M, (∀ k : ℕ, ∃ y : M, x = ((3 : ℤ) ^ k) • y) → x = 0)
    (j : ℕ) (hj : 0 < j) (T : Module.End ℤ M) (hT : ∀ x, ∃ y, T x = x + (3 : ℤ) • y)
    (x : M) (hx : (T ^ j) x = x) : T x = x := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hj.ne' 3 (by norm_num)
  clear hj
  induction e generalizing T with
  | zero =>
    rw [pow_zero, one_mul] at hx
    have := xEqZero_52 T hT aevalMemSubmodule_2 sep m hm (T x - x) (by rw [subEqPow_12, hx, sub_self])
    exact sub_eq_zero.mp this
  | succ e ih =>
    have h3 : ((T ^ 3) ^ (3 ^ e * m)) x = x := by
      rw [← pow_mul]; convert hx using 3; ring
    have coefficientNormMvPolynomial := ih (T ^ 3) (powEqAdd_28 T hT 3) h3
    have := xEqZero_66 T hT aevalMemSubmodule_2 sep (T x - x) (by rw [subEqPow_12, coefficientNormMvPolynomial, sub_self])
    exact sub_eq_zero.mp this

end yInProof_7

section yInProof_10
open MvPolynomial
variable {n : ℕ}

def mvPolynomialInProof_929 (R : Type) [CommRing R] (g : Matrix (Fin n) (Fin n) ℤ) :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
  aeval fun i => ∑ j, C ((g i j : ℤ) : R) * X j

theorem mvPolynomialIdentity_522 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : Matrix (Fin n) (Fin n) ℤ)
    (p : MvPolynomial (Fin n) R) : map f (mvPolynomialInProof_929 R g p) = mvPolynomialInProof_929 S g (map f p) := by
  have : (map f).comp (mvPolynomialInProof_929 R g).toRingHom = (mvPolynomialInProof_929 S g).toRingHom.comp (map f) := by
    apply ringHom_ext
    · intro r; simp [mvPolynomialInProof_929]
    · intro i; simp [mvPolynomialInProof_929, map_sum]
  exact RingHom.congr_fun this p

theorem mvPolynomialIdentity_322 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : Matrix (Fin n) (Fin n) ℤ)
    (k : ℕ) (p : MvPolynomial (Fin n) R) : map f ((mvPolynomialInProof_929 R g)^[k] p) = (mvPolynomialInProof_929 S g)^[k] (map f p) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, mvPolynomialIdentity_522]

theorem mvPolynomialIdentity_387 {R : Type} [CommRing R] (g : Matrix (Fin n) (Fin n) ℤ) (a : R) :
    mvPolynomialInProof_929 R g (C a) = C a := by simp [mvPolynomialInProof_929]

theorem mvPolynomialEqP_6 (γ : Matrix (Fin n) (Fin n) ℤ) (h3 : ∀ i j, (3 : ℤ) ∣ (γ - 1) i j) (j : ℕ) (hj : 0 < j)
    (p : MvPolynomial (Fin n) ℤ) (hp : (mvPolynomialInProof_929 ℤ γ)^[j] p = p) : mvPolynomialInProof_929 ℤ γ p = p := by
  choose c hc using h3
  have e : ∀ i k, γ i k = (if i = k then 1 else 0) + 3 * c i k := by
    intro i k; have := hc i k; rw [Matrix.sub_apply, Matrix.one_apply] at this; linarith
  have hX : ∀ i, mvPolynomialInProof_929 ℤ γ (X i) = X i + (3 : ℤ) • ∑ k, C (c i k) * X k := by
    intro i
    simp only [mvPolynomialInProof_929, aeval_X, e, Int.cast_id, map_add, map_mul, add_mul, Finset.sum_add_distrib,
      apply_ite C, map_one, map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, zsmul_eq_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_assoc]
  have hT : ∀ p : MvPolynomial (Fin n) ℤ, ∃ q, mvPolynomialInProof_929 ℤ γ p = p + (3 : ℤ) • q := by
    intro p
    refine MvPolynomial.induction_on (motive := fun p => ∃ q, mvPolynomialInProof_929 ℤ γ p = p + (3 : ℤ) • q) p ?_ ?_ ?_
    · intro a; exact ⟨0, by simp [mvPolynomialIdentity_387]⟩
    · intro p q hp hq
      obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq
      exact ⟨a + b, by rw [map_add, ha, hb]; module⟩
    · intro p i hp
      obtain ⟨a, ha⟩ := hp
      refine ⟨a * X i + p * ∑ k, C (c i k) * X k + (3 : ℤ) • (a * ∑ k, C (c i k) * X k), ?_⟩
      rw [map_mul, ha, hX]
      simp only [zsmul_eq_mul]
      push_cast
      ring
  have aevalMemSubmodule_2 : ∀ x : MvPolynomial (Fin n) ℤ, (3 : ℤ) • x = 0 → x = 0 := by
    intro x hx; ext m
    have h := congrArg (fun p => p.coeff m) hx
    simp only [coeff_smul, smul_eq_mul, MvPolynomial.coeff_zero] at h
    rw [MvPolynomial.coeff_zero]
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have sep : ∀ x : MvPolynomial (Fin n) ℤ, (∀ k : ℕ, ∃ y, x = ((3 : ℤ) ^ k) • y) → x = 0 := by
    intro x hx; ext m
    rw [MvPolynomial.coeff_zero]
    by_contra hNeInProof
    have key : ∀ k : ℕ, (3 : ℤ) ^ k ∣ x.coeff m := fun k => by
      obtain ⟨y, hy⟩ := hx k
      exact ⟨y.coeff m, by rw [hy, coeff_smul, smul_eq_mul]⟩
    have h1 := Int.natAbs_dvd_natAbs.mpr (key (x.coeff m).natAbs)
    rw [Int.natAbs_pow] at h1
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.mpr hNeInProof) h1
    have h4 : (x.coeff m).natAbs < 3 ^ (x.coeff m).natAbs := Nat.lt_pow_self (by norm_num)
    exact absurd h2 (not_le.mpr (by simpa using h4))
  have := xIdentity_180 aevalMemSubmodule_2 sep j hj (mvPolynomialInProof_929 ℤ γ).toLinearMap
    (fun x => by obtain ⟨q, hq⟩ := hT x; exact ⟨q, by simpa using hq⟩) p
    (by rw [Module.End.pow_apply]; simpa using hp)
  simpa using this

theorem mvPolynomialEqMul_21 (p : MvPolynomial (Fin n) ℚ) : ∃ N : ℕ, 0 < N ∧ ∃ q : MvPolynomial (Fin n) ℤ,
    map (Int.castRingHom ℚ) q = C (N : ℚ) * p := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    exact ⟨a.den, a.den_pos, monomial u a.num, by
      rw [map_monomial, C_mul_monomial, eq_intCast, mul_comm, Rat.mul_den_eq_num]⟩
  | add p q hp hq =>
    obtain ⟨submoduleMatrix, h1, q1Impl, e1⟩ := hp
    obtain ⟨N2, h2, q2Impl, e2⟩ := hq
    refine ⟨submoduleMatrix * N2, Nat.mul_pos h1 h2, C (N2 : ℤ) * q1Impl + C (submoduleMatrix : ℤ) * q2Impl, ?_⟩
    rw [map_add, map_mul, map_mul, e1, e2]
    simp only [map_C, map_mul, map_natCast, Nat.cast_mul]
    ring

theorem mvPolynomialEqP_11 (γ : Matrix (Fin n) (Fin n) ℤ) (h3 : ∀ i j, (3 : ℤ) ∣ (γ - 1) i j) (j : ℕ) (hj : 0 < j)
    (p : MvPolynomial (Fin n) ℚ) (hp : (mvPolynomialInProof_929 ℚ γ)^[j] p = p) : mvPolynomialInProof_929 ℚ γ p = p := by
  obtain ⟨N, hN, q, hq⟩ := mvPolynomialEqMul_21 p
  have hC : ∀ k (r : MvPolynomial (Fin n) ℚ),
      (mvPolynomialInProof_929 ℚ γ)^[k] (C (N : ℚ) * r) = C (N : ℚ) * (mvPolynomialInProof_929 ℚ γ)^[k] r := by
    intro k; induction k with
    | zero => intro r; rfl
    | succ k ih =>
      intro r
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, map_mul, mvPolynomialIdentity_387, ih]
  have hq' : (mvPolynomialInProof_929 ℤ γ)^[j] q = q := by
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [mvPolynomialIdentity_322, hq, hC, hp]
  have e2 := congrArg (map (Int.castRingHom ℚ)) (mvPolynomialEqP_6 γ h3 j hj q hq')
  rw [mvPolynomialIdentity_522, hq, map_mul, mvPolynomialIdentity_387] at e2
  exact mul_left_cancel₀ (by simp [hN.ne'] : (C (N : ℚ) : MvPolynomial (Fin n) ℚ) ≠ 0) e2

noncomputable def mvPolynomialInProof_721 (analyticAtInProof : Module.Dual ℚ ℂ) (P : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℚ :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange analyticAtInProof (map_zero analyticAtInProof) P.coeff)

theorem mvPolynomialEqAnalyticAt (analyticAtInProof : Module.Dual ℚ ℂ) (P : MvPolynomial (Fin n) ℂ) (m : Fin n →₀ ℕ) :
    (mvPolynomialInProof_721 analyticAtInProof P).coeff m = analyticAtInProof (P.coeff m) := rfl

theorem mvPolynomialIdentity_431 (analyticAtInProof : Module.Dual ℚ ℂ) (P Q : MvPolynomial (Fin n) ℂ) :
    mvPolynomialInProof_721 analyticAtInProof (P + Q) = mvPolynomialInProof_721 analyticAtInProof P + mvPolynomialInProof_721 analyticAtInProof Q := by
  ext m; rw [mvPolynomialEqAnalyticAt, MvPolynomial.coeff_add, MvPolynomial.coeff_add, mvPolynomialEqAnalyticAt, mvPolynomialEqAnalyticAt, map_add]

theorem mvPolynomialIdentity_342 (analyticAtInProof : Module.Dual ℚ ℂ) (γ : Matrix (Fin n) (Fin n) ℤ) (P : MvPolynomial (Fin n) ℂ) :
    mvPolynomialInProof_721 analyticAtInProof (mvPolynomialInProof_929 ℂ γ P) = mvPolynomialInProof_929 ℚ γ (mvPolynomialInProof_721 analyticAtInProof P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    have key : ∀ (R : Type) [CommRing R] (b : R), mvPolynomialInProof_929 R γ (monomial u b) =
        C b * map (Int.castRingHom R) (mvPolynomialInProof_929 ℤ γ (monomial u 1)) := by
      intro R _ b
      rw [mvPolynomialIdentity_522, map_monomial, map_one, ← mvPolynomialIdentity_387 γ b, ← map_mul, C_mul_monomial, mul_one]
    have hm : mvPolynomialInProof_721 analyticAtInProof (monomial u a) = monomial u (analyticAtInProof a) := by
      ext m; rw [mvPolynomialEqAnalyticAt, coeff_monomial, coeff_monomial]; split_ifs <;> simp
    rw [hm, key ℂ, key ℚ]
    ext m
    rw [mvPolynomialEqAnalyticAt, coeff_C_mul, coeff_C_mul, coeff_map, coeff_map]
    simp only [eq_intCast]
    rw [mul_comm, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]
  | add p q hp hq => rw [map_add, mvPolynomialIdentity_431, mvPolynomialIdentity_431, hp, hq, map_add]

theorem mvPolynomialEqP_20 (γ : Matrix (Fin n) (Fin n) ℤ) (h3 : ∀ i j, (3 : ℤ) ∣ (γ - 1) i j) (j : ℕ) (hj : 0 < j)
    (P : MvPolynomial (Fin n) ℂ) (hP : (mvPolynomialInProof_929 ℂ γ)^[j] P = P) : mvPolynomialInProof_929 ℂ γ P = P := by
  have hi : ∀ (analyticAtInProof : Module.Dual ℚ ℂ) (k : ℕ) (P : MvPolynomial (Fin n) ℂ),
      mvPolynomialInProof_721 analyticAtInProof ((mvPolynomialInProof_929 ℂ γ)^[k] P) = (mvPolynomialInProof_929 ℚ γ)^[k] (mvPolynomialInProof_721 analyticAtInProof P) := by
    intro analyticAtInProof k; induction k with
    | zero => intro P; rfl
    | succ k ih => intro P; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, mvPolynomialIdentity_342]
  ext m
  rw [← sub_eq_zero]
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro analyticAtInProof
  have h1 := mvPolynomialEqP_11 γ h3 j hj (mvPolynomialInProof_721 analyticAtInProof P) (by rw [← hi, hP])
  rw [← mvPolynomialIdentity_342] at h1
  have h2 := congrArg (fun p => p.coeff m) h1
  simp only [mvPolynomialEqAnalyticAt] at h2
  rw [map_sub, h2, sub_self]

end yInProof_10

section yInProof_8
open MvPolynomial
variable {n : ℕ}

def mvPolynomialInProof_916 {a b : ℕ} (g : Matrix (Fin a) (Fin b) ℂ) :
    MvPolynomial (Fin a) ℂ →ₐ[ℂ] MvPolynomial (Fin b) ℂ :=
  aeval fun i => ∑ j, C (g i j) * X j

theorem castRingHomEqMvPolynomial_7 {a b : ℕ} (g : Matrix (Fin a) (Fin b) ℂ) (Q : MvPolynomial (Fin a) ℤ) :
    constantCoeffEqAdd (Int.castRingHom ℂ) g Q = mvPolynomialInProof_916 g (map (Int.castRingHom ℂ) Q) := by
  unfold constantCoeffEqAdd
  rw [mvPolynomialInProof_916, aeval_def, eval₂_map, algebraMap_eq]
  congr 1

theorem mvPolynomialIdentity_593 {a b c : ℕ} (g : Matrix (Fin a) (Fin b) ℂ) (h : Matrix (Fin b) (Fin c) ℂ)
    (p : MvPolynomial (Fin a) ℂ) : mvPolynomialInProof_916 (g * h) p = mvPolynomialInProof_916 h (mvPolynomialInProof_916 g p) := by
  have : mvPolynomialInProof_916 (g * h) = (mvPolynomialInProof_916 h).comp (mvPolynomialInProof_916 g) := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [mvPolynomialInProof_916, aeval_X, AlgHom.comp_apply, map_sum, map_mul, aeval_C, algebraMap_eq,
      Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [this, AlgHom.comp_apply]

theorem mvPolynomialEqP_5 {a : ℕ} (p : MvPolynomial (Fin a) ℂ) : mvPolynomialInProof_916 (1 : Matrix (Fin a) (Fin a) ℂ) p = p := by
  have : mvPolynomialInProof_916 (1 : Matrix (Fin a) (Fin a) ℂ) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext; intro i
    simp [mvPolynomialInProof_916, Matrix.one_apply]
  rw [this, AlgHom.id_apply]

theorem mvPolynomialIdentity_536 {a : ℕ} (A : Matrix (Fin a) (Fin a) ℂ) (j : ℕ) (p : MvPolynomial (Fin a) ℂ) :
    (mvPolynomialInProof_916 A)^[j] p = mvPolynomialInProof_916 (A ^ j) p := by
  induction j with
  | zero => rw [pow_zero, mvPolynomialEqP_5]; rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, pow_succ, mvPolynomialIdentity_593]

theorem pIdentity_60 {a : ℕ} (M : Matrix (Fin a) (Fin a) ℂ) (hM : IsUnit M) {p p' : MvPolynomial (Fin a) ℂ}
    (h : mvPolynomialInProof_916 M p = mvPolynomialInProof_916 M p') : p = p' := by
  have e : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have := congrArg (mvPolynomialInProof_916 M⁻¹) h
  rwa [← mvPolynomialIdentity_593, ← mvPolynomialIdentity_593, e, mvPolynomialEqP_5, mvPolynomialEqP_5] at this

theorem mulEqOne_99 {N m : ℕ} {E : Matrix (Fin N) (Fin m) ℂ} (h : E.rank = N) :
    ∃ F : Matrix (Fin m) (Fin N) ℂ, E * F = 1 := by
  have hs : LinearMap.range E.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank, h, Module.finrank_fin_fun]
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective E.mulVecLin hs
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one, Matrix.toLin'_apply', hg]

theorem castInProof_86 {m : ℕ} (L : LieLattice m) (v : MatrixMvPolynomialCondition m ℤ) :
    ad L ℂ (fun k => (v k : ℂ)) = (ad L ℤ v).map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp only [PureShimura.ad, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum,
    Int.cast_mul, Int.cast_id]

def toFunMapAdd_43 {m : ℕ} (L : LieLattice m) : MatrixMvPolynomialCondition m ℂ →ₗ[ℂ] FlipCondition m ℂ where
  toFun := ad L ℂ
  map_add' x y := by simp [PureShimura.ad, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [PureShimura.ad, Finset.smul_sum, smul_smul]

theorem castInProof_82 {m : ℕ} (L : LieLattice m) (γ : Matrix (Fin m) (Fin m) ℤ)
    (h : ∀ x, γ * ad L ℤ x = ad L ℤ (γ *ᵥ x) * γ) (x : MatrixMvPolynomialCondition m ℂ) :
    γ.map (Int.cast : ℤ → ℂ) * ad L ℂ x = ad L ℂ (γ.map (Int.cast : ℤ → ℂ) *ᵥ x) * γ.map (Int.cast : ℤ → ℂ) := by
  set A := γ.map (Int.cast : ℤ → ℂ)
  have key : (LinearMap.mulLeft ℂ A).comp (toFunMapAdd_43 L) =
      (LinearMap.mulRight ℂ A).comp ((toFunMapAdd_43 L).comp A.mulVecLin) := by
    apply (Pi.basisFun ℂ (Fin m)).ext
    intro i
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Matrix.mulVecLin_apply, Pi.basisFun_apply]
    have e1 : (Pi.single i (1 : ℂ) : MatrixMvPolynomialCondition m ℂ) = fun k => ((Pi.single i (1 : ℤ) : MatrixMvPolynomialCondition m ℤ) k : ℂ) := by
      funext k; by_cases hk : k = i <;> simp [Pi.single_apply, hk]
    have e2 : A *ᵥ (fun k => ((Pi.single i (1 : ℤ) : MatrixMvPolynomialCondition m ℤ) k : ℂ)) =
        fun k => ((γ *ᵥ (Pi.single i (1 : ℤ))) k : ℂ) := by
      funext k; simp [A, Matrix.mulVec, dotProduct]
    show A * ad L ℂ _ = ad L ℂ (A *ᵥ _) * A
    rw [e1, e2, castInProof_86, castInProof_86]
    have e3Impl : ∀ M N : Matrix (Fin m) (Fin m) ℤ, (M * N).map (Int.cast : ℤ → ℂ) = M.map Int.cast * N.map Int.cast :=
      fun M N => Matrix.map_mul (f := Int.castRingHom ℂ)
    show γ.map (Int.cast : ℤ → ℂ) * _ = _ * γ.map (Int.cast : ℤ → ℂ)
    rw [← e3Impl, ← e3Impl, h]
  exact LinearMap.congr_fun key x

end yInProof_8

section yInProof_9
open MvPolynomial
open matrixInProof_3 (DepTauCardDepData Frame)

theorem subringIdentity_37 (D : Dt) (g h : memPts D.n) : AutomorphicForms.adjoinEqA D (g * h) = AutomorphicForms.adjoinEqA D g * AutomorphicForms.adjoinEqA D h := by
  ext i j; simp [AutomorphicForms.adjoinEqA, Matrix.mul_apply]

theorem subringEqOne_3 (D : Dt) : AutomorphicForms.adjoinEqA D 1 = 1 := by
  ext i j; by_cases h : i = j <;> simp [AutomorphicForms.adjoinEqA, Matrix.one_apply, h]

theorem comapIdentityEqSubring (D : Dt) (γ : memPts D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : comapIdentity (arithmeticAction γ y) = AutomorphicForms.adjoinEqA D γ *ᵥ comapIdentity y := by
  funext i; simp [comapIdentity, arithmeticAction, AutomorphicForms.adjoinEqA, Matrix.mulVec, dotProduct]

theorem mvPolynomialIdentity_406 {D : Dt} {s : DepTauCardDepData} {l : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l} {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)}
    {E₀ : Matrix (Fin s.N) (Fin D.n) ℂ} (hL : s.L = H.L) (hInv : IsAlgebraicInlIdentityCondition H 𝒬) (hLinearIndependentGt : Frame s D.y₀ E₀)
    {Q : MvPolynomial (Fin s.N) ℤ} (hQ : Q ∈ 𝒬) (γ : memPts D.n) (hA : ArithmeticActionCondition_2 D.L D.y₀ γ) (h3 : expSym 3 γ.1 1) :
    mvPolynomialInProof_916 (AutomorphicForms.adjoinEqA D γ) (mvPolynomialInProof_916 E₀ (map (Int.castRingHom ℂ) Q)) = mvPolynomialInProof_916 E₀ (map (Int.castRingHom ℂ) Q) := by
  obtain ⟨hrk, hMulIdentity_16, hkerImpl, -⟩ := hLinearIndependentGt
  obtain ⟨⟨c, hc⟩, ⟨S, hS⟩, -⟩ := hInv
  obtain ⟨F, hEF⟩ := mulEqOne_99 hrk
  set q := map (Int.castRingHom ℂ) Q
  set A := AutomorphicForms.adjoinEqA D γ with hAEqAdd
  set A' := AutomorphicForms.adjoinEqA D γ⁻¹
  have hABound_3 : A * A' = 1 := by rw [← subringIdentity_37, mul_inv_cancel, subringEqOne_3]
  have gam_3 : ∀ x, A * ad D.L ℂ x = ad D.L ℂ (A *ᵥ x) * A := castInProof_82 D.L γ.1 hA.1
  have hYInProof_5 : ∀ y, E₀ *ᵥ (F *ᵥ y) = y := fun y => by
    rw [Matrix.mulVec_mulVec, hEF, Matrix.one_mulVec]
  have hRingHomKer : ∀ x, E₀ *ᵥ x = 0 → E₀ *ᵥ (A *ᵥ x) = 0 := by
    intro x hx
    rw [hkerImpl] at hx ⊢
    intro y' hy'
    have hm : y' ∈ arithmeticAction γ '' hermitianDomain D.L D.y₀ := by rw [hA.2]; exact hy'
    obtain ⟨y'', hBaseChangeEqAdd, rfl⟩ := hm
    have e : ad D.L ℂ (comapIdentity (arithmeticAction γ y'')) * A = A * ad D.L ℂ (comapIdentity y'') := by
      rw [comapIdentityEqSubring]; exact (gam_3 _).symm
    show ad D.L ℂ (comapIdentity (arithmeticAction γ y'')) *ᵥ (A *ᵥ x) = 0
    rw [Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec]
    have := hx y'' hBaseChangeEqAdd
    show A *ᵥ (ad D.L ℂ (comapIdentity y'') *ᵥ x) = 0
    rw [show ad D.L ℂ (comapIdentity y'') *ᵥ x = 0 from this, Matrix.mulVec_zero]
  set G := E₀ * A * F with hG
  have hGE : G * E₀ = E₀ * A := by
    apply Matrix.toLin'.injective; apply LinearMap.ext; intro x
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
    have h0 : E₀ *ᵥ (F *ᵥ (E₀ *ᵥ x) - x) = 0 := by rw [Matrix.mulVec_sub, hYInProof_5, sub_self]
    have h1 := hRingHomKer _ h0
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, sub_eq_zero] at h1
    rw [hG]; simp only [← Matrix.mulVec_mulVec]; exact h1
  have hpowImpl : ∀ i : ℕ, G ^ i * E₀ = E₀ * A ^ i := by
    intro i; induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, Matrix.mul_assoc, hGE, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
  have hMulIdentity_364 : ∀ y, G * ad s.L ℂ y = ad s.L ℂ (G *ᵥ y) * G := by
    intro y
    have hy := hYInProof_5 y
    have hvImpl : E₀ *ᵥ (A *ᵥ (F *ᵥ y)) = G *ᵥ y := by
      rw [Matrix.mulVec_mulVec, ← hGE, ← Matrix.mulVec_mulVec, hy]
    have e : (G * ad s.L ℂ y) * E₀ = (ad s.L ℂ (G *ᵥ y) * G) * E₀ := by
      calc (G * ad s.L ℂ y) * E₀ = G * (ad s.L ℂ (E₀ *ᵥ (F *ᵥ y)) * E₀) := by rw [hy, Matrix.mul_assoc]
        _ = G * E₀ * ad D.L ℂ (F *ᵥ y) := by rw [← hMulIdentity_16, ← Matrix.mul_assoc]
        _ = E₀ * (ad D.L ℂ (A *ᵥ (F *ᵥ y)) * A) := by rw [hGE, Matrix.mul_assoc, gam_3]
        _ = ad s.L ℂ (E₀ *ᵥ (A *ᵥ (F *ᵥ y))) * (E₀ * A) := by
          rw [← Matrix.mul_assoc, hMulIdentity_16, Matrix.mul_assoc]
        _ = (ad s.L ℂ (G *ᵥ y) * G) * E₀ := by rw [hvImpl, ← hGE]; exact (Matrix.mul_assoc _ _ _).symm
    have := congrArg (fun M => M * F) e
    simp only [Matrix.mul_assoc, hEF, Matrix.mul_one] at this
    exact this
  have hIdealIdentityNotMem : IsUnit G := by
    have h1 : G * (E₀ * A' * F) = 1 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hGE, Matrix.mul_assoc E₀ A A', hABound_3, Matrix.mul_one, hEF]
    exact (Matrix.isUnit_iff_isUnit_det G).mpr (Matrix.isUnit_det_of_right_inverse h1)
  have hCardIdentity_46 : ∀ i : ℕ, Lie.IsUnitCondition H.L (G ^ i) := by
    intro i
    refine ⟨hIdealIdentityNotMem.pow i, ?_⟩
    rw [← hL]
    induction i with
    | zero => intro x; simp
    | succ i ih =>
      intro x
      rw [pow_succ, Matrix.mul_assoc, hMulIdentity_364, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  have epInProof_3 : ChevalleyGroups.SubringLamCondition c (⊤ : Subring ℂ) :=
    ⟨(c.factorial : ℂ)⁻¹, trivial, inv_mul_cancel₀ (by exact_mod_cast c.factorial_ne_zero)⟩
  have hMvPolynomialIdentity_83 : ∀ k ∈ ChevalleyGroups.G H ⊤ (⊤ : Subring ℂ), mvPolynomialInProof_916 k q = q := by
    intro k hk
    have := (((hc ℂ epInProof_3 k).1).mp hk).2 Q hQ
    rwa [castRingHomEqMvPolynomial_7] at this
  choose δ hSBound_5 k hKMembership_2 hLeAntisymmIdentity_3 using fun i : ℕ => hS (G ^ i) (hCardIdentity_46 i)
  have pairInProof_27 : ∀ a b : ℕ, a < b → mvPolynomialInProof_916 (G ^ a) q = mvPolynomialInProof_916 (G ^ b) q → ∃ j, 0 < j ∧ mvPolynomialInProof_916 (G ^ j) q = q := by
    intro a b hlt e
    refine ⟨b - a, by omega, ?_⟩
    have hb : G ^ b = G ^ (b - a) * G ^ a := by rw [← pow_add, Nat.sub_add_cancel hlt.le]
    rw [hb, mvPolynomialIdentity_593] at e
    exact (pIdentity_60 _ (hIdealIdentityNotMem.pow a) e).symm
  obtain ⟨a, b, hNeInProof, hf⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => (⟨δ i, hSBound_5 i⟩ : S))
  have hδ : δ a = δ b := congrArg Subtype.val hf
  have hPowIdentity_97 : mvPolynomialInProof_916 (G ^ a) q = mvPolynomialInProof_916 (G ^ b) q := by
    rw [hLeAntisymmIdentity_3 a, hLeAntisymmIdentity_3 b, mvPolynomialIdentity_593, mvPolynomialIdentity_593, hMvPolynomialIdentity_83 _ (hKMembership_2 a), hMvPolynomialIdentity_83 _ (hKMembership_2 b), hδ]
  obtain ⟨j, hj, hjqImpl⟩ : ∃ j, 0 < j ∧ mvPolynomialInProof_916 (G ^ j) q = q := by
    rcases lt_or_gt_of_ne hNeInProof with h | h
    · exact pairInProof_27 a b h hPowIdentity_97
    · exact pairInProof_27 b a h hPowIdentity_97.symm
  have h3Impl : ∀ i j, (3 : ℤ) ∣ (γ.1 - 1) i j := fun i j => by exact_mod_cast h3 i j
  have hsub : mvPolynomialInProof_929 ℂ γ.1 = mvPolynomialInProof_916 A := rfl
  have hitImpl : (mvPolynomialInProof_929 ℂ γ.1)^[j] (mvPolynomialInProof_916 E₀ q) = mvPolynomialInProof_916 E₀ q := by
    rw [hsub, mvPolynomialIdentity_536, ← mvPolynomialIdentity_593, ← hpowImpl, mvPolynomialIdentity_593, hjqImpl]
  have := mvPolynomialEqP_20 γ.1 h3Impl j hj _ hitImpl
  rwa [hsub] at this

theorem mvPolynomialCastRingHom_3 : SubsemiringDepCoprimeCondition := by
  intro D s l H ν 𝒬 E₀ depInProof_133 hBf γ hγ Q hQ
  rw [castRingHomEqMvPolynomial_7, castRingHomEqMvPolynomial_7, mvPolynomialIdentity_593]
  set P := mvPolynomialInProof_916 E₀ (map (Int.castRingHom ℂ) Q)
  let subgroupRingAut : Subgroup (memPts D.n) :=
    { carrier := {g | mvPolynomialInProof_916 (AutomorphicForms.adjoinEqA D g) P = P}
      mul_mem' := fun {g h} hg hh => by
        have hg' : mvPolynomialInProof_916 (AutomorphicForms.adjoinEqA D g) P = P := hg
        have hh' : mvPolynomialInProof_916 (AutomorphicForms.adjoinEqA D h) P = P := hh
        show mvPolynomialInProof_916 (AutomorphicForms.adjoinEqA D (g * h)) P = P
        rw [subringIdentity_37, mvPolynomialIdentity_593, hg', hh']
      one_mem' := by
        show mvPolynomialInProof_916 (AutomorphicForms.adjoinEqA D 1) P = P
        rw [subringEqOne_3, mvPolynomialEqP_5]
      inv_mem' := fun {g} hg => by
        have hg' : mvPolynomialInProof_916 (AutomorphicForms.adjoinEqA D g) P = P := hg
        show mvPolynomialInProof_916 (AutomorphicForms.adjoinEqA D g⁻¹) P = P
        calc mvPolynomialInProof_916 (AutomorphicForms.adjoinEqA D g⁻¹) P = mvPolynomialInProof_916 (AutomorphicForms.adjoinEqA D g⁻¹) (mvPolynomialInProof_916 (AutomorphicForms.adjoinEqA D g) P) := by rw [hg']
          _ = P := by rw [← mvPolynomialIdentity_593, ← subringIdentity_37, mul_inv_cancel, subringEqOne_3, mvPolynomialEqP_5]                                         }
  have hle : D.subMembership 3 ≤ subgroupRingAut := by
    show Subgroup.closure _ ≤ subgroupRingAut
    rw [Subgroup.closure_le]
    rintro g ⟨hA, h3⟩
    exact mvPolynomialIdentity_406 depInProof_133.hasFDerivAtIdentity.1 depInProof_133.inv hBf.2.1 hQ g hA h3
  exact hle hγ

end yInProof_9

end PureShimura.IntegralLieConnections
