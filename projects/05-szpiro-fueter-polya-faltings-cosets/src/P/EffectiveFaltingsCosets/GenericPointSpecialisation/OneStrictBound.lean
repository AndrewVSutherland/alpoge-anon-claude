module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CoeffConditionMemSubmodule

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CharZeroMvPolynomialCondition_18
open scoped WithZero

variable {E K : Type} [Field E] [Field K] [Algebra E K]

private theorem xLeWithZero {a : ℤᵐ⁰} (ha : a < 1) : a ≤ WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact zero_le'
  rw [← WithZero.exp_log h0] at ha ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at ha
  exact WithZero.exp_le_exp.mpr (by omega)

private theorem aEqWithZero {a : ℤᵐ⁰} (h0 : a ≠ 0) (h : a ≤ 1) : ∃ n : ℕ, a = WithZero.exp (-(n : ℤ)) := by
  have : WithZero.log a ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log h0, WithZero.exp_zero]
    exact h
  refine ⟨(-WithZero.log a).toNat, ?_⟩
  rw [Int.toNat_of_nonneg (by omega), neg_neg, WithZero.exp_log h0]

private theorem withZeroIdentity_13 {a : ℤᵐ⁰} (h : 1 < a) : ∃ n : ℕ, 0 < n ∧ a = WithZero.exp (n : ℤ) := by
  have h0 : a ≠ 0 := (lt_trans zero_lt_one h).ne'
  have : 0 < WithZero.log a := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log h0, WithZero.exp_zero]
    exact h
  exact ⟨(WithZero.log a).toNat, by omega, by rw [Int.toNat_of_nonneg this.le, WithZero.exp_log h0]⟩

private theorem bEqOne {a b : ℤᵐ⁰} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : b = 1 := by
  refine le_antisymm hb (not_lt.mp fun hlt => ?_)
  have : a * b < 1 := lt_of_le_of_lt (mul_le_of_le_one_left' ha) hlt
  exact (ne_of_lt this) h

private theorem wEqOne (v : Valuation K ℤᵐ⁰) (hE : ∀ e : E, v (algebraMap E K e) ≤ 1) {e : E}
    (he : e ≠ 0) : v (algebraMap E K e) = 1 := by
  refine le_antisymm (hE e) ?_
  have h := hE e⁻¹
  rw [map_inv₀, map_inv₀] at h
  exact (inv_le_one₀ (v.pos_iff.mpr ((map_ne_zero _).mpr he))).mp h

private theorem valuationLeOne_5 (v : Valuation K ℤᵐ⁰) (hE : ∀ e : E, v (algebraMap E K e) ≤ 1) {x : K}
    (hx : v x ≤ 1) (p : Polynomial E) : v (Polynomial.aeval x p) ≤ 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact (v.map_add _ _).trans (max_le hp hq)
  | monomial n a =>
    rw [Polynomial.aeval_monomial, map_mul, map_pow]
    exact mul_le_one' (hE a) (pow_le_one' hx n)

private theorem mulEqAdd_10 (δ : Derivation E K K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    δ (x * y) / (x * y) = δ x / x + δ y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

private theorem powEqMul_27 (δ : Derivation E K K) {π : K} (hπ : π ≠ 0) (n : ℕ) :
    δ (π ^ n) / π ^ n = n * (δ π / π) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mulEqAdd_10 δ (pow_ne_zero _ hπ) hπ, ih]
    push_cast
    ring

theorem oneStrictBound_18 [CharZero E] (v : Valuation K ℤᵐ⁰)
    {π : K} (hπ : v π = WithZero.exp (-1 : ℤ)) (hE : ∀ e : E, v (algebraMap E K e) ≤ 1)
    (hres : ∀ x, v x ≤ 1 → ∃ f : Polynomial E, f ≠ 0 ∧ v (Polynomial.aeval x f) < 1) {D : Derivation E K K}
    {c : K} (hD : D ≠ 0) (hc : c ≠ 0) (hDrestrict : ∀ x, v x ≤ 1 → v (c * D x) ≤ 1) :
    ∃ δ : Derivation E K K, (∀ x, v x ≤ 1 → v (δ x) ≤ 1) ∧ (∀ x, v x ≤ 1 → x ≠ 0 → v (δ x / x) ≤ 1) ∧
      ∀ s, 1 < v s → 1 < v (δ s) := by
  classical
  have hValueNeZero : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hIdealIdentity_23 : v π ≤ 1 := by rw [hπ]; exact WithZero.exp_le_one_iff.mpr (by norm_num)
  have hWithZeroIdentity_3 : v π < 1 := by rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  obtain ⟨y, hy⟩ : ∃ y, D y ≠ 0 := by
    by_contra h
    push_neg at h
    exact hD (Derivation.ext h)
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hy (map_zero D)
  obtain ⟨x₁, hx₁, hWithZero_4⟩ : ∃ x, v x ≤ 1 ∧ D x ≠ 0 := by
    by_cases hy1 : v y ≤ 1
    · exact ⟨y, hy1, hy⟩
    · refine ⟨y⁻¹, ?_, ?_⟩
      · rw [map_inv₀]
        exact (inv_le_one₀ (v.pos_iff.mpr hy0)).mpr (le_of_lt (not_le.mp hy1))
      · rw [Derivation.leibniz_inv, smul_eq_mul]
        simp [hy0, hy]
  have hc0 : v c ≠ 0 := (map_ne_zero v).mpr hc
  obtain ⟨J, ⟨x₀, hx₀, hExistsGreatestOfBdd, hJ₀⟩, hJImpl⟩ := Int.exists_greatest_of_bdd
    (P := fun n => ∃ x, v x ≤ 1 ∧ D x ≠ 0 ∧ WithZero.log (v (D x)) = n)
    ⟨-WithZero.log (v c), by
      rintro _ ⟨x, hx, hDx, rfl⟩
      have h := hDrestrict x hx
      rw [map_mul, ← WithZero.exp_log hc0, ← WithZero.exp_log ((map_ne_zero v).mpr hDx), ← WithZero.exp_add,
        WithZero.exp_le_one_iff] at h
      omega⟩
    ⟨_, x₁, hx₁, hWithZero_4, rfl⟩
  have hPowEqWithZero_2 : v (π ^ J) = WithZero.exp (-J) := by
    rw [map_zpow₀, hπ, ← WithZero.exp_zsmul]
    simp
  set pa : Derivation E K K := (π ^ J) • D with derivationInProof_144
  have hpa : ∀ x, pa x = π ^ J * D x := fun x => rfl
  have hP1 : ∀ x, v x ≤ 1 → v (pa x) ≤ 1 := by
    intro x hx
    rw [hpa, map_mul]
    by_cases hDx : D x = 0
    · rw [hDx, map_zero, mul_zero]
      exact zero_le'
    rw [hPowEqWithZero_2, ← WithZero.exp_log ((map_ne_zero v).mpr hDx), ← WithZero.exp_add, WithZero.exp_le_one_iff]
    have := hJImpl _ ⟨x, hx, hDx, rfl⟩
    omega
  have hP2 : v (pa x₀) = 1 := by
    rw [hpa, map_mul, hPowEqWithZero_2, ← WithZero.exp_log ((map_ne_zero v).mpr hExistsGreatestOfBdd), ← WithZero.exp_add, hJ₀]
    simp
  have hex : ∃ d, ∃ f : Polynomial E, f ≠ 0 ∧ f.natDegree = d ∧ v (Polynomial.aeval x₀ f) < 1 := by
    obtain ⟨f, hf, hfv⟩ := hres x₀ hx₀
    exact ⟨_, f, hf, rfl, hfv⟩
  obtain ⟨f, rEqZero, hfd, hfv⟩ := Nat.find_spec hex
  have hminImpl : ∀ g : Polynomial E, g ≠ 0 → g.natDegree < f.natDegree → 1 ≤ v (Polynomial.aeval x₀ g) := by
    intro g hg hlt
    rw [hfd] at hlt
    by_contra h
    exact Nat.find_min hex hlt ⟨g, hg, rfl, not_le.mp h⟩
  have hdegImpl : f.natDegree ≠ 0 := by
    intro h
    rw [Polynomial.eq_C_of_natDegree_eq_zero h] at hfv rEqZero
    rw [Polynomial.aeval_C, wEqOne v hE (fun h' => rEqZero (by simp [h']))] at hfv
    exact lt_irrefl _ hfv
  have hf' : Polynomial.derivative f ≠ 0 := fun h => hdegImpl (Polynomial.natDegree_eq_zero_of_derivative_eq_zero h)
  have hPolynomialIdentity_37 : v (Polynomial.aeval x₀ (Polynomial.derivative f)) = 1 :=
    le_antisymm (valuationLeOne_5 v hE hx₀ _) (hminImpl _ hf' (Polynomial.natDegree_derivative_lt hdegImpl))
  set z := Polynomial.aeval x₀ f / π with algebraMapInProof_189
  have hz : Polynomial.aeval x₀ f = π * z := by rw [algebraMapInProof_189, mul_div_cancel₀ _ hValueNeZero]
  have hzvImpl : v z ≤ 1 := by
    rw [algebraMapInProof_189, map_div₀, hπ, div_le_one₀ WithZero.exp_pos]
    exact xLeWithZero hfv
  have hMulIdentity_286 : v (pa (π * z)) = 1 := by
    rw [← hz, Derivation.map_aeval, smul_eq_mul, map_mul, hPolynomialIdentity_37, hP2, mul_one]
  have finsuppSingle_53 : v (π * pa z) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (hP1 z hzvImpl)) hWithZeroIdentity_3
  have hbig : v (z * pa π) = 1 := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hMulIdentity_286
    by_contra hNeInProof
    have hlt : v (z * pa π) < 1 :=
      lt_of_le_of_ne (by rw [map_mul]; exact mul_le_one' hzvImpl (hP1 π hIdealIdentity_23)) hNeInProof
    have := (v.map_add _ _).trans_lt (max_lt finsuppSingle_53 hlt)
    rw [hMulIdentity_286] at this
    exact lt_irrefl _ this
  have hWithZero_3 : v (pa π) = 1 := by
    rw [map_mul] at hbig
    exact bEqOne hzvImpl (hP1 π hIdealIdentity_23) hbig
  set δ : Derivation E K K := π • pa with mvPolynomialEval_50
  have hδ : ∀ x, δ x = π * pa x := fun x => rfl
  have hQ1Impl : ∀ x, v x ≤ 1 → v (δ x) ≤ WithZero.exp (-1 : ℤ) := by
    intro x hx
    rw [hδ, map_mul, hπ]
    exact mul_le_of_le_one_right' (hP1 x hx)
  have hWithZeroIdentity : WithZero.exp (-1 : ℤ) ≤ 1 := WithZero.exp_le_one_iff.mpr (by norm_num)
  have hWithZeroIdentity_6 : WithZero.exp (-1 : ℤ) < 1 := by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have tableInProof_19 : v (δ π / π) = 1 := by
    rw [hδ, mul_div_cancel_left₀ _ hValueNeZero, hWithZero_3]
  have hPowEqWithZero_3 : ∀ n : ℕ, v (π ^ n) = WithZero.exp (-(n : ℤ)) := by
    intro n
    rw [map_pow, hπ, ← WithZero.exp_nsmul]
    simp
  have hnatImpl : ∀ n : ℕ, v (n : K) ≤ 1 := fun n => by
    rw [← map_natCast (algebraMap E K)]
    exact hE _
  refine ⟨δ, fun x hx => (hQ1Impl x hx).trans hWithZeroIdentity, fun x hx hx0 => ?_, fun s hs => ?_⟩
  · obtain ⟨n, hn⟩ := aEqWithZero ((map_ne_zero v).mpr hx0) hx
    set w := x / π ^ n with algebraMapInProof_188
    have hw0 : w ≠ 0 := div_ne_zero hx0 (pow_ne_zero _ hValueNeZero)
    have hwv : v w = 1 := by
      rw [algebraMapInProof_188, map_div₀, hn, hPowEqWithZero_3, div_self WithZero.exp_ne_zero]
    have hxw : x = π ^ n * w := by rw [algebraMapInProof_188, mul_div_cancel₀ _ (pow_ne_zero _ hValueNeZero)]
    rw [hxw, mulEqAdd_10 δ (pow_ne_zero _ hValueNeZero) hw0, powEqMul_27 δ hValueNeZero]
    refine (v.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul, tableInProof_19, mul_one]
      exact hnatImpl n
    · rw [map_div₀, hwv, div_one]
      exact (hQ1Impl w (le_of_eq hwv)).trans hWithZeroIdentity
  · obtain ⟨n, hn0Impl, hn⟩ := withZeroIdentity_13 hs
    have hs0 : s ≠ 0 := (map_ne_zero v).mp (lt_trans zero_lt_one hs).ne'
    set w := s * π ^ n with algebraMapInProof_188
    have hw0 : w ≠ 0 := mul_ne_zero hs0 (pow_ne_zero _ hValueNeZero)
    have hwv : v w = 1 := by
      rw [algebraMapInProof_188, map_mul, hn, hPowEqWithZero_3, ← WithZero.exp_add]
      simp
    have hL : δ s / s = δ w / w - n * (δ π / π) := by
      rw [algebraMapInProof_188, mulEqAdd_10 δ hs0 (pow_ne_zero _ hValueNeZero), powEqMul_27 δ hValueNeZero]
      ring
    have hValuationLeOne : v ((n : K) * (δ π / π)) = 1 := by
      rw [map_mul, tableInProof_19, mul_one, ← map_natCast (algebraMap E K)]
      exact wEqOne v hE (Nat.cast_ne_zero.mpr hn0Impl.ne')
    have hSmallEqHcomp : v (δ w / w) < 1 := by
      rw [map_div₀, hwv, div_one]
      exact lt_of_le_of_lt (hQ1Impl w (le_of_eq hwv)) hWithZeroIdentity_6
    have hBaseChangeIdentity_2 : v (δ s / s) = 1 := by
      rw [hL, Valuation.map_sub_eq_of_lt_right _ (hValuationLeOne ▸ hSmallEqHcomp), hValuationLeOne]
    have : δ s = δ s / s * s := by rw [div_mul_cancel₀ _ hs0]
    rw [this, map_mul, hBaseChangeIdentity_2, one_mul]
    exact hs

end Corollaries.LogCotangent.CharZeroMvPolynomialCondition_18
