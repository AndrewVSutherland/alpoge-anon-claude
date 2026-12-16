module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Arithmetic2

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open MvPolynomial
open Arithmetic.V.DerivationCharZeroTheory

section Helpers
variable {K : Type} [Field K] [CharZero K]

private theorem valuationEqOne_65 (v : Valuation K (WithZero (Multiplicative ℤ)))
    (B : Subalgebra ℚ K) (hB : ∀ b ∈ B, v b ≤ 1) {m : ℤ} (hm : m ≠ 0) : v (m : K) = 1 := by
  have h := oneIdentity_95 v B hB (m : ℚ) (by exact_mod_cast hm)
  rwa [Rat.cast_intCast] at h

private theorem mNeMul_2
    (v : Valuation K (WithZero (Multiplicative ℤ))) (B : Subalgebra ℚ K)
    (hunit : ∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) (d : Derivation ℚ K K)
    {q : K} (hq0Impl : q ≠ 0) (hq : v q < 1) {x : K} (hx : x ≠ 0) :
    ∃ a ∈ B, ∃ b ∈ B, v a = 1 ∧ v b = 1 ∧ ∃ e m : ℤ, e ≠ 0 ∧ (v x < 1 → m ≠ 0) ∧
      (e : K) * (d x / x) = d a / a - d b / b - (m : K) * (d q / q) := by
  obtain ⟨α, hα⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff v).mpr hx)
  obtain ⟨β, hβ⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff v).mpr hq0Impl)
  have hLtOfMulLtMulLeftIdentity : Multiplicative.toAdd β < 0 := by
    have h : (β : WithZero (Multiplicative ℤ)) <
        ((1 : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
      rw [WithZero.coe_one, hβ]
      exact hq
    exact WithZero.coe_lt_coe.mp h
  have hw : v (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) = 1 := by
    rw [map_mul, map_zpow₀, map_zpow₀, ← hα, ← hβ, ← WithZero.coe_zpow, ← WithZero.coe_zpow,
      ← WithZero.coe_mul, ← WithZero.coe_one, WithZero.coe_inj]
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_zpow, toAdd_one, smul_eq_mul]
    ring
  obtain ⟨a, ha, b, hb, hvb, hab⟩ := hunit _ hw
  have hb0Impl : b ≠ 0 := (Valuation.ne_zero_iff v).mp (by rw [hvb]; exact one_ne_zero)
  have hva : v a = 1 := by rw [← hab, map_mul, hw, hvb, one_mul]
  have ha0 : a ≠ 0 := (Valuation.ne_zero_iff v).mp (by rw [hva]; exact one_ne_zero)
  have hxe : x ^ (-Multiplicative.toAdd β) ≠ 0 := zpow_ne_zero _ hx
  have hqe : q ^ Multiplicative.toAdd α ≠ 0 := zpow_ne_zero _ hq0Impl
  have hkeyImpl : d (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) /
      (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) =
      ((-Multiplicative.toAdd β : ℤ) : K) * (d x / x) +
        ((Multiplicative.toAdd α : ℤ) : K) * (d q / q) := by
    rw [mulEqAdd_38 d hxe hqe, powEqMul_23 d hx,
      powEqMul_23 d hq0Impl]
  have hquot : x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α = a * b⁻¹ := by
    rw [← hab, mul_assoc, mul_inv_cancel₀ hb0Impl, mul_one]
  have hunits : d (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) /
      (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) = d a / a - d b / b := by
    rw [hquot, mulEqAdd_38 d ha0 (inv_ne_zero hb0Impl), invNeZeroMulInvCancelEq d hb0Impl,
      sub_eq_add_neg]
  refine ⟨a, ha, b, hb, hva, hvb, -Multiplicative.toAdd β, Multiplicative.toAdd α, by omega,
    fun hlt => ?_, ?_⟩
  · have h : (α : WithZero (Multiplicative ℤ)) <
        ((1 : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
      rw [WithZero.coe_one, hα]
      exact hlt
    have h' : Multiplicative.toAdd α < 0 := WithZero.coe_lt_coe.mp h
    omega
  · linear_combination hunits - hkeyImpl

private theorem zDistinct
    (v : Valuation K (WithZero (Multiplicative ℤ))) (R B : Subalgebra ℚ K) (hAlgebraMapMemO : R ≤ B)
    (hB : ∀ b ∈ B, v b ≤ 1) (hint : ∀ b ∈ B, IsIntegral R b) (d : Derivation ℚ K K)
    (hR : ∀ r ∈ R, v (d r) ≤ 1) {u : K} (hu : u ∈ B) (hvu : v u = 1) (hdu : 1 < v (d u)) :
    ∃ z : K, z ≠ 0 ∧ v (d u) < v (d z / z) := by
  classical
  have hex : ∃ n, ∃ f : Polynomial R, f.natDegree ≤ n ∧ v (f.coeff n : K) = 1 ∧
      v (Polynomial.aeval u f) < 1 := by
    obtain ⟨p, hpmImpl, hp⟩ := hint u hu
    refine ⟨p.natDegree, p, le_rfl, ?_, ?_⟩
    · rw [Polynomial.coeff_natDegree, hpmImpl.leadingCoeff]
      simp
    · rw [Polynomial.aeval_def, hp, map_zero]
      exact zero_lt_one
  have hspec := Nat.find_spec hex
  have hminImpl : ∀ m < Nat.find hex, ¬ ∃ f : Polynomial R, f.natDegree ≤ m ∧
      v (f.coeff m : K) = 1 ∧ v (Polynomial.aeval u f) < 1 := fun m hm => Nat.find_min hex hm
  generalize Nat.find hex = n at hspec hminImpl
  obtain ⟨f, hfnImpl, hfc, hfu⟩ := hspec
  cases n with
  | zero =>
    exfalso
    rw [Polynomial.eq_C_of_natDegree_le_zero hfnImpl, Polynomial.aeval_C] at hfu
    exact (ne_of_lt hfu) hfc
  | succ k =>
    have hdegImpl : (Polynomial.derivative f).natDegree ≤ k :=
      (Polynomial.natDegree_derivative_le f).trans (by omega)
    have hlead : v ((Polynomial.derivative f).coeff k : K) = 1 := by
      rw [Polynomial.coeff_derivative]
      have e : ((f.coeff (k + 1) * ((k : R) + 1) : R) : K) =
          (f.coeff (k + 1) : K) * (((k + 1 : ℕ) : ℚ) : K) := by
        push_cast
        ring
      rw [e, map_mul, hfc, oneIdentity_95 v B hB _ (by positivity), one_mul]
    have hPolynomialIdentity_13 : v (Polynomial.aeval u (Polynomial.derivative f)) = 1 :=
      le_antisymm (hB _ (polynomialMemL R B hAlgebraMapMemO hu _))
        (not_lt.mp fun h => hminImpl k (Nat.lt_succ_self k) ⟨_, hdegImpl, hlead, h⟩)
    have hsub := polynomialLeOne v R d hR (le_of_eq hvu) f
    have hprodImpl : v (Polynomial.aeval u (Polynomial.derivative f) * d u) = v (d u) := by
      rw [map_mul, hPolynomialIdentity_13, one_mul]
    have hlt : v (d (Polynomial.aeval u f) -
        Polynomial.aeval u (Polynomial.derivative f) * d u) <
        v (Polynomial.aeval u (Polynomial.derivative f) * d u) :=
      hsub.trans_lt (by rw [hprodImpl]; exact hdu)
    have hDistStrictBound : v (d (Polynomial.aeval u f)) = v (d u) := by
      calc v (d (Polynomial.aeval u f))
          = v ((d (Polynomial.aeval u f) - Polynomial.aeval u (Polynomial.derivative f) * d u) +
              Polynomial.aeval u (Polynomial.derivative f) * d u) := by rw [sub_add_cancel]
        _ = v (Polynomial.aeval u (Polynomial.derivative f) * d u) :=
          Valuation.map_add_eq_of_lt_right v hlt
        _ = v (d u) := hprodImpl
    have hZeroLtOneDistinct_2 : v (d u) ≠ 0 := (zero_lt_one.trans hdu).ne'
    have hz0Impl : Polynomial.aeval u f ≠ 0 := by
      intro h
      rw [h, map_zero, map_zero] at hDistStrictBound
      exact hZeroLtOneDistinct_2 hDistStrictBound.symm
    have hPolynomialEqLtOfLeOfNe : 0 < v (Polynomial.aeval u f) :=
      lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff v).mpr hz0Impl))
    refine ⟨_, hz0Impl, ?_⟩
    rw [map_div₀, hDistStrictBound, lt_div_iff₀ hPolynomialEqLtOfLeOfNe]
    exact mul_lt_of_lt_one_right (zero_lt_one.trans hdu) hfu

private theorem multiplicativeOfAdd_8 {P : WithZero (Multiplicative ℤ) → Prop}
    {N : WithZero (Multiplicative ℤ)} (hN : ∀ y, P y → y ≤ N)
    (hstepImpl : ∀ y, P y → 1 < y → ∃ y', P y' ∧ y < y') {y₀ : WithZero (Multiplicative ℤ)}
    (hy₀ : P y₀) (h1 : 1 < y₀) : False := by
  have hValueNonneg_35 : ∀ n : ℕ, ∃ y, P y ∧
      ((Multiplicative.ofAdd ((n : ℤ) + 1) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) ≤
        y := by
    intro n
    induction n with
    | zero =>
      refine ⟨y₀, hy₀, ?_⟩
      have h := multiplicativeLeY (j := 0) (y := y₀) (by rwa [ofAdd_zero, WithZero.coe_one])
      rwa [Nat.cast_zero]
    | succ n ih =>
      obtain ⟨y, hy, hle⟩ := ih
      have hy1 : (1 : WithZero (Multiplicative ℤ)) < y := by
        refine lt_of_lt_of_le ?_ hle
        rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt]
        omega
      obtain ⟨y', hy', hlt⟩ := hstepImpl y hy hy1
      refine ⟨y', hy', ?_⟩
      rw [Nat.cast_succ]
      exact multiplicativeLeY (hle.trans_lt hlt)
  have inlInr : N ≠ 0 := by
    intro h0
    obtain ⟨y, hy, hle⟩ := hValueNonneg_35 0
    have h := hle.trans (hN y hy)
    rw [h0] at h
    exact absurd h (not_le.mpr (WithZero.zero_lt_coe _))
  obtain ⟨γ, rfl⟩ := WithZero.ne_zero_iff_exists.mp inlInr
  obtain ⟨y, hy, hle⟩ := hValueNonneg_35 (Multiplicative.toAdd γ).toNat
  have h : (((Multiplicative.toAdd γ).toNat : ℕ) : ℤ) + 1 ≤ Multiplicative.toAdd γ :=
    WithZero.coe_le_coe.mp (hle.trans (hN y hy))
  have h2 := Int.self_le_toNat (Multiplicative.toAdd γ)
  omega

end Helpers

theorem mulEqOne_66 {K : Type} [Field K] [CharZero K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    (R B : Subalgebra ℚ K) (hAlgebraMapMemO : R ≤ B) (hB : ∀ b ∈ B, v b ≤ 1) (hint : ∀ b ∈ B, IsIntegral R b)
    (hunit : ∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) (d : Derivation ℚ K K)
    (hR : ∀ r ∈ R, v (d r) ≤ 1) (hN : ∃ N, ∀ b ∈ B, v (d b) ≤ N) {q : K} (hq : v q < 1)
    (hDLtQ : v (d q) = 1) :
    (∀ b ∈ B, v (q * d b) < 1) ∧ ∀ x : K, x ≠ 0 → v x < 1 → v (q * (d x / x)) = 1 := by
  have hq0Impl : q ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hDLtQ
    exact zero_ne_one hDLtQ
  have hValuationDistinct_26 : v q ≠ 0 := (Valuation.ne_zero_iff v).mpr hq0Impl
  have hMStrictBound : v q * v (d q / q) = 1 := by rw [map_div₀, hDLtQ, mul_one_div_cancel hValuationDistinct_26]
  have hIdealDistinct_2 : 1 < v (d q / q) := by
    refine not_le.mp fun h => ?_
    have h' : v q * v (d q / q) ≤ v q * 1 := mul_le_mul' le_rfl h
    rw [hMStrictBound, mul_one] at h'
    exact absurd hq (not_lt.mpr h')
  have hbound : ∀ x : K, x ≠ 0 → ∃ a ∈ B, ∃ b ∈ B, v a = 1 ∧ v b = 1 ∧
      v (d x / x) ≤ max (v (d q / q)) (max (v (d a)) (v (d b))) := by
    intro x hx
    obtain ⟨a, ha, b, hb, hva, hvb, e, m, he, -, hidImpl⟩ :=
      mNeMul_2 v B hunit d hq0Impl hq hx
    refine ⟨a, ha, b, hb, hva, hvb, ?_⟩
    have hvm : v (m : K) ≤ 1 := hB _ (by simp)
    calc v (d x / x) = v ((e : K) * (d x / x)) := by
          rw [map_mul, valuationEqOne_65 v B hB he, one_mul]
      _ = v ((d a / a - d b / b) - (m : K) * (d q / q)) := by rw [hidImpl]
      _ ≤ max (v (d a / a - d b / b)) (v ((m : K) * (d q / q))) := Valuation.map_sub v _ _
      _ ≤ max (max (v (d a)) (v (d b))) (v (d q / q)) := by
          refine max_le_max ?_ ?_
          · refine (Valuation.map_sub v _ _).trans_eq ?_
            rw [map_div₀, map_div₀, hva, hvb, div_one, div_one]
          · rw [map_mul]
            exact (mul_le_mul' hvm le_rfl).trans_eq (one_mul _)
      _ = max (v (d q / q)) (max (v (d a)) (v (d b))) := max_comm _ _
  have hunits : ∀ u ∈ B, v u = 1 → v (d u) < v (d q / q) := by
    intro u hu hvu
    refine not_le.mp fun boundedDegree_139 => ?_
    obtain ⟨N, hN⟩ := hN
    refine multiplicativeOfAdd_8
      (P := fun y => ∃ u ∈ B, v u = 1 ∧ v (d q / q) ≤ y ∧ v (d u) = y) (N := N)
      (by rintro y ⟨u, hu, -, -, rfl⟩; exact hN u hu) ?_ ⟨u, hu, hvu, boundedDegree_139, rfl⟩
      (hIdealDistinct_2.trans_le boundedDegree_139)
    rintro y ⟨u, hu, hvu, hMulVecEqZero, rfl⟩ h1
    obtain ⟨z, hz0Impl, hgt⟩ := zDistinct v R B hAlgebraMapMemO hB hint d hR hu hvu h1
    obtain ⟨a, ha, b, hb, hva, hvb, hle⟩ := hbound z hz0Impl
    have hle' : v (d z / z) ≤ max (v (d a)) (v (d b)) := by
      rcases le_max_iff.mp hle with h | h
      · exact absurd h (not_le.mpr (hMulVecEqZero.trans_lt hgt))
      · exact h
    rcases le_max_iff.mp hle' with h | h
    · exact ⟨v (d a), ⟨a, ha, hva, hMulVecEqZero.trans (hgt.trans_le h).le, rfl⟩, hgt.trans_le h⟩
    · exact ⟨v (d b), ⟨b, hb, hvb, hMulVecEqZero.trans (hgt.trans_le h).le, rfl⟩, hgt.trans_le h⟩
  have differentiableOnEqExp : ∀ x : K, x ≠ 0 → v (d x / x) ≤ v (d q / q) := by
    intro x hx
    obtain ⟨a, ha, b, hb, hva, hvb, hle⟩ := hbound x hx
    exact hle.trans (max_le le_rfl (max_le (hunits a ha hva).le (hunits b hb hvb).le))
  refine ⟨fun b hb => ?_, fun x hx hvx => ?_⟩
  · by_cases hb0Impl : b = 0
    · simp [hb0Impl]
    rcases (hB b hb).lt_or_eq with hlt | heq
    · have hValuationDistinct_7 : v b ≠ 0 := (Valuation.ne_zero_iff v).mpr hb0Impl
      calc v (q * d b) = v q * v (d b / b) * v b := by
            rw [map_mul, map_div₀, mul_assoc, div_mul_cancel₀ _ hValuationDistinct_7]
        _ ≤ v q * v (d q / q) * v b := mul_le_mul' (mul_le_mul' le_rfl (differentiableOnEqExp b hb0Impl)) le_rfl
        _ = v b := by rw [hMStrictBound, one_mul]
        _ < 1 := hlt
    · calc v (q * d b) = v q * v (d b) := map_mul v _ _
        _ < v q * v (d q / q) := mul_lt_mul_of_pos_left (hunits b hb heq) (zero_lt_iff.mpr hValuationDistinct_26)
        _ = 1 := hMStrictBound
  · obtain ⟨a, ha, b, hb, hva, hvb, e, m, he, hm, hidImpl⟩ :=
      mNeMul_2 v B hunit d hq0Impl hq hx
    have hvm := valuationEqOne_65 v B hB (hm hvx)
    have hA : v (d a / a - d b / b) < v ((m : K) * (d q / q)) := by
      rw [map_mul, hvm, one_mul]
      refine (Valuation.map_sub v _ _).trans_lt ?_
      rw [map_div₀, map_div₀, hva, hvb, div_one, div_one]
      exact max_lt (hunits a ha hva) (hunits b hb hvb)
    have hdx : v (d x / x) = v (d q / q) := by
      calc v (d x / x) = v ((e : K) * (d x / x)) := by
            rw [map_mul, valuationEqOne_65 v B hB he, one_mul]
        _ = v ((d a / a - d b / b) - (m : K) * (d q / q)) := by rw [hidImpl]
        _ = v ((m : K) * (d q / q)) := Valuation.map_sub_eq_of_lt_right v hA
        _ = v (d q / q) := by rw [map_mul, hvm, one_mul]
    rw [map_mul, hdx, hMStrictBound]

end Corollaries.GeneratedCotangent
