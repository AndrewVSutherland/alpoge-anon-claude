module
public import P.SzpiroConjecture.CanonicalHeightBounds.NegCubicDiscr

public section

namespace Corollaries

open WeierstrassCurve

private lemma notFactorial {A B : ℤ} (hD : negCubicDiscr A B ≠ 0)
    (hR : IsScalingMinimal A B) (hL1Impl : PrimePadicValIntCondition) (hL2 : PrimeCondition_7) {p : ℕ}
    (hp : p ∈ natAbsPrimeFactors_3 A B) (Q : ShortWeierstrassPoint A B) :
    ¬ corollariesInProof_30 p ((58).factorial • Q) := by
  simp only [natAbsPrimeFactors_3, Finset.mem_filter, Nat.mem_primeFactors] at hp
  obtain ⟨⟨hpp, hpd, -⟩, h5, hn⟩ := hp
  have hpD : (p : ℤ) ∣ negCubicDiscr A B := Int.natCast_dvd.mpr hpd
  by_cases hA : (p : ℤ) ∣ A
  · obtain ⟨m, hm⟩ : 12 ∣ (58).factorial := Nat.dvd_factorial (by norm_num) (by norm_num)
    rw [hm, mul_smul]
    exact hL2 A B hD p hpp h5 hpD hA (hR p hpp) (m • Q)
  · obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial
      (show padicValInt p (negCubicDiscr A B) + 2 ≤ 58 by omega)
    rw [hm, mul_smul]
    exact hL1Impl A B hD p hpp h5 hpD hA (m • Q)

private lemma notFactorial_2 {A B : ℤ} (hD : negCubicDiscr A B ≠ 0)
    (hR : IsScalingMinimal A B) (hL1Impl : PrimePadicValIntCondition) (hL2 : PrimeCondition_7) {p : ℕ}
    (hp : p ∈ natAbsPrimeFactors_3 A B) (P : ShortWeierstrassPoint A B) (c i : ℕ) :
    ¬ corollariesInProof_30 p ((2 ^ i) • ((c * (58).factorial) • P)) := by
  have h : (2 ^ i) • ((c * (58).factorial) • P) = (58).factorial • ((2 ^ i * c) • P) := by
    rw [← mul_smul, ← mul_smul]
    congr 1
    ring
  rw [h]
  exact notFactorial hD hR hL1Impl hL2 hp _

private lemma valueNeZero_166 {A B : ℤ} {P : ShortWeierstrassPoint A B}
    (hP : ¬ IsOfFinAddOrder P) {c : ℕ} (hc : 0 < c) : c • P ≠ 0 := fun h ↦
  hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨c, hc, h⟩)

private lemma injectiveXRep {A B : ℤ} {P : ShortWeierstrassPoint A B} (hP : ¬ IsOfFinAddOrder P)
    {ι : Type} (c : ι → ℕ) (hc : ∀ b, 0 < c b) (hinj : Function.Injective c) :
    Function.Injective fun b ↦ (c b • P).xRep := by
  intro b b' h
  have h' : (c b • P).xRep = (c b' • P).xRep := h
  rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep h' with h'' | h''
  · exact hinj (injective_nsmul_iff_not_isOfFinAddOrder.mpr hP h'')
  · exfalso
    have hb := hc b
    refine hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨c b + c b', by omega, ?_⟩)
    rw [add_nsmul, h'', neg_add_cancel]

private lemma oneLePow_48 (C : ℝ) :
    ∃ m : ℕ, 1 ≤ (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 / 20 -
      |C| * ((4 : ℝ) ^ (m + 1) * ((m + 1 : ℕ) : ℝ)) := by
  set N : ℕ := ⌈41 + 160 * |C|⌉₊
  refine ⟨N, ?_⟩
  have hN : 41 + 160 * |C| ≤ (N : ℝ) := Nat.le_ceil _
  have hc : 0 ≤ |C| := abs_nonneg C
  have hpowImpl : N * (N + 1) ≤ 4 ^ N := by
    have h1 : N < 2 ^ N := Nat.lt_two_pow_self
    have h4 : (4 : ℕ) ^ N = 2 ^ N * 2 ^ N := by
      rw [← mul_pow]
      norm_num
    rw [h4]
    exact Nat.mul_le_mul h1.le h1
  have hn : (N : ℝ) * (N + 1) ≤ (4 : ℝ) ^ N := by exact_mod_cast hpowImpl
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hA : 40 + 160 * |C| * (N + 1) ≤ (4 : ℝ) ^ N - 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hN (by linarith : (0 : ℝ) ≤ N + 1)]
  have hB : (1 : ℝ) ≤ 4 ^ N := one_le_pow₀ (by norm_num)
  have hprodImpl := mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 4 ^ N)
  push_cast
  rw [pow_succ]
  nlinarith

private lemma mulLeH {a s k S r h submoduleExt sublatticeSub J : ℝ} (ha : 0 ≤ a) (hK : 0 < (k - 1) * S)
    (hMulNonneg : 0 ≤ k * r) (hJImpl : 0 ≤ J) (hInrIdentity : 1 ≤ a / 20 - |submoduleExt| * (k * r))
    (hJ0Impl : 2 * (a * |sublatticeSub|) ≤ J) (hMulLeSub_2 : a * s ≤ (k - 1) * (S * h) + submoduleExt * k * r * J)
    (hENNRealGt : J / 20 - sublatticeSub ≤ s) : 1 / (2 * ((k - 1) * S)) * J ≤ h := by
  have h1 : a * (J / 20 - sublatticeSub) ≤ a * s := mul_le_mul_of_nonneg_left hENNRealGt ha
  have h2 : submoduleExt * (k * r) * J ≤ |submoduleExt| * (k * r) * J :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self submoduleExt) hMulNonneg) hJImpl
  have h3 : J ≤ (a / 20 - |submoduleExt| * (k * r)) * J := le_mul_of_one_le_left hJImpl hInrIdentity
  have h4 : a * sublatticeSub ≤ a * |sublatticeSub| := mul_le_mul_of_nonneg_left (le_abs_self sublatticeSub) ha
  have h5 : J ≤ 2 * ((k - 1) * S * h) := by nlinarith
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith

theorem submoduleExtSublatticeSub : PrimeConditionCondition_16 := by
  intro hQ hF _ hL1Impl hL2 hS
  obtain ⟨submoduleExt, hCF⟩ := hF
  obtain ⟨sublatticeSub, hCS⟩ := hS
  obtain ⟨m, hm⟩ := oneLePow_48 submoduleExt
  set e := Fintype.equivFin (Fin (m + 1) → Fin 4)
  set c : (Fin (m + 1) → Fin 4) → ℕ := fun b ↦ ((e b : ℕ) + 1) * (58).factorial
  have hcpos : ∀ b, 0 < c b := fun b ↦ Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos _)
  have hcinj : Function.Injective c := by
    intro b b' h
    have h' : ((e b : ℕ) + 1) * (58).factorial = ((e b' : ℕ) + 1) * (58).factorial := h
    have h'' := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) h'
    exact e.injective (Fin.ext (by omega))
  set S : ℝ := ∑ b, ((c b : ℕ) : ℝ) ^ 2 with hSdef
  have hSPos : 0 < S := Finset.sum_pos (fun b _ ↦ by have := hcpos b; positivity)
    Finset.univ_nonempty
  have hk : (4 : ℝ) ≤ 4 ^ (m + 1) := le_self_pow₀ (by norm_num) (by omega)
  have hK : 0 < ((4 : ℝ) ^ (m + 1) - 1) * S := mul_pos (by linarith) hSPos
  set a : ℝ := (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2
  have ha : 0 ≤ a := by
    have : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)
  refine ⟨1 / (2 * (((4 : ℝ) ^ (m + 1) - 1) * S)), 2 * (a * |sublatticeSub|), by positivity, ?_⟩
  intro A B hD hR hJ0Impl P hP
  have hT : ∀ p ∈ natAbsPrimeFactors_3 A B, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ negCubicDiscr A B ∧
      ∀ b (i : ℕ), ¬ corollariesInProof_30 p ((2 ^ i) • (c b • P)) := fun p hp ↦ by
    have hp' := Finset.mem_filter.mp hp
    rw [Nat.mem_primeFactors] at hp'
    exact ⟨hp'.1.1, hp'.2.1, Int.natCast_dvd.mpr hp'.1.2.1,
      fun b i ↦ notFactorial_2 hD hR hL1Impl hL2 hp P _ i⟩
  have hMulLeSub_2 := hCF A B hD (m + 1) (by omega) (fun b ↦ c b • P)
    (fun b ↦ valueNeZero_166 hP (hcpos b))
    (injectiveXRep hP c hcpos hcinj) (natAbsPrimeFactors_3 A B) hT
  have hsum : ∑ b, filterLimUnder (c b • P) = S * filterLimUnder P := by
    rw [hSdef, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← natCast_zsmul, hQ A B hD, Int.cast_natCast]
  rw [hsum, Nat.add_sub_cancel] at hMulLeSub_2
  have hJImpl : 0 ≤ logCurveHeight A B :=
    Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
  exact mulLeH ha hK (by positivity) hJImpl hm hJ0Impl hMulLeSub_2 (hCS A B hD hR)

end Corollaries
