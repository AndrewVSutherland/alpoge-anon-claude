module
public import P.SzpiroConjecture.ExplicitConstants.LogCondition

@[expose] public section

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

private lemma oneLePow_34 (C : ℝ) (N : ℕ) (hN : 41 + 160 * |C| ≤ (N : ℝ)) :
    1 ≤ (4 : ℝ) ^ N * ((4 : ℝ) ^ N - 1) / 2 / 20 -
      |C| * ((4 : ℝ) ^ (N + 1) * ((N + 1 : ℕ) : ℝ)) := by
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

private lemma addBound_576 :
    41 + 160 * |((corollariesInProof_57 : ℕ) : ℝ)| ≤ ((corollariesInProof_283 : ℕ) : ℝ) := by
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  simp only [corollariesInProof_283, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, le_refl]

private lemma expBound_8 {a s k S r h submoduleExt sublatticeSub J : ℝ} (ha : 0 ≤ a) (hK : 0 < (k - 1) * S)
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

private lemma logPos_5 (m : ℕ) : 0 < ((4 : ℝ) ^ (m + 1) - 1) *
    (((∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2 : ℕ)) : ℝ) := by
  have hk : (4 : ℝ) ≤ 4 ^ (m + 1) := le_self_pow₀ (by norm_num) (by omega)
  refine mul_pos (by linarith) (Nat.cast_pos.mpr (Finset.sum_pos (fun i _ ↦ by positivity) ?_))
  exact Finset.nonempty_range_iff.mpr (by positivity)

private lemma primeConditionIsOfFinAddOrder (K m : ℕ) (hQ : CorollariesCondition_29)
    (hF : InjectiveXRepCondition corollariesInProof_57) (hL1Impl : PrimePadicValIntCondition) (hL2 : PrimeCondition_7)
    (hS : PrimeConditionLogCondition (corollariesInProof_63 K))
    (hm : 1 ≤ (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 / 20 -
      |((corollariesInProof_57 : ℕ) : ℝ)| * ((4 : ℝ) ^ (m + 1) * ((m + 1 : ℕ) : ℝ)))
    {A B : ℤ} (hD : negCubicDiscr A B ≠ 0) (hR : IsScalingMinimal A B)
    (hJ0Impl : 2 * ((4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 * |((corollariesInProof_63 K : ℕ) : ℝ)|) ≤
      logCurveHeight A B)
    (P : ShortWeierstrassPoint A B) (hP : ¬ IsOfFinAddOrder P) :
    1 / (2 * (((4 : ℝ) ^ (m + 1) - 1) *
      (((∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2 : ℕ)) : ℝ))) *
        logCurveHeight A B ≤ filterLimUnder P := by
  set e := Fintype.equivFin (Fin (m + 1) → Fin 4)
  set c : (Fin (m + 1) → Fin 4) → ℕ := fun b ↦ ((e b : ℕ) + 1) * Nat.factorial 58
  have hcpos : ∀ b, 0 < c b := fun b ↦ Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos _)
  have hcinj : Function.Injective c := by
    intro b b' h
    have h' : ((e b : ℕ) + 1) * Nat.factorial 58 = ((e b' : ℕ) + 1) * Nat.factorial 58 := h
    have h'' := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) h'
    exact e.injective (Fin.ext (by omega))
  set S : ℝ := ∑ b, ((c b : ℕ) : ℝ) ^ 2 with hSdef
  have hcard : Fintype.card (Fin (m + 1) → Fin 4) = 4 ^ (m + 1) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
  have hw : ∑ b, c b ^ 2 =
      ∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * Nat.factorial 58) ^ 2 := by
    rw [← hcard]
    exact (Equiv.sum_comp e (fun i ↦ (((i : ℕ) + 1) * Nat.factorial 58) ^ 2)).trans
      (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ((i + 1) * Nat.factorial 58) ^ 2) _)
  have hSEqRange : S = (((∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * Nat.factorial 58) ^ 2 : ℕ))
      : ℝ) := by
    rw [hSdef, ← hw, Nat.cast_sum]
    exact Finset.sum_congr rfl fun b _ ↦ (Nat.cast_pow _ _).symm
  rw [← hSEqRange]
  have hK : 0 < ((4 : ℝ) ^ (m + 1) - 1) * S := by
    rw [hSEqRange]
    exact logPos_5 m
  set a : ℝ := (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 with hAEqAdd_2
  have ha : 0 ≤ a := by
    have : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)
  have hT : ∀ p ∈ natAbsPrimeFactors_3 A B, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ negCubicDiscr A B ∧
      ∀ b (i : ℕ), ¬ corollariesInProof_30 p ((2 ^ i) • (c b • P)) := by
    intro p hp
    have hp' := hp
    simp only [natAbsPrimeFactors_3, Finset.mem_filter, Nat.mem_primeFactors] at hp'
    exact ⟨hp'.1.1, hp'.2.1, Int.natCast_dvd.mpr hp'.1.2.1,
      fun b i ↦ notFactorial_2 hD hR hL1Impl hL2 hp P _ i⟩
  have hMulLeSub_2 := hF A B hD (m + 1) (by omega) (fun b ↦ c b • P)
    (fun b ↦ valueNeZero_166 hP (hcpos b))
    (injectiveXRep hP c hcpos hcinj) (natAbsPrimeFactors_3 A B) hT
  have hsum : ∑ b, filterLimUnder (c b • P) = S * filterLimUnder P := by
    rw [hSdef, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← natCast_zsmul, hQ A B hD, Int.cast_natCast]
  rw [hsum, Nat.add_sub_cancel] at hMulLeSub_2
  have hJImpl : 0 ≤ logCurveHeight A B :=
    Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
  exact expBound_8 ha hK (by positivity) hJImpl hm hJ0Impl hMulLeSub_2 (hS A B hD hR)

private lemma oneLePowH1 (K m S a : ℕ) (hQ : CorollariesCondition_29)
    (hF : InjectiveXRepCondition corollariesInProof_57) (hL1Impl : PrimePadicValIntCondition) (hL2 : PrimeCondition_7)
    (hS : PrimeConditionLogCondition (corollariesInProof_63 K))
    (hm : 41 + 160 * |((corollariesInProof_57 : ℕ) : ℝ)| ≤ (m : ℝ))
    (hSEqRange : S = ∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2)
    (ha : a = 4 ^ m * (4 ^ m - 1) / 2) :
    PrimeConditionIsOfFinAddOrder_8 (1 / ((2 * (4 ^ (m + 1) - 1) * S : ℕ) : ℝ))
      ((2 * a * corollariesInProof_63 K : ℕ) : ℝ) := by
  subst hSEqRange ha
  have h1 : 1 ≤ 4 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
  have h1Impl : 1 ≤ 4 ^ m := Nat.one_le_pow _ _ (by norm_num)
  have hden : ((2 * (4 ^ (m + 1) - 1) *
      ∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2 : ℕ) : ℝ) =
      2 * (((4 : ℝ) ^ (m + 1) - 1) *
        (((∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2 : ℕ)) : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1]
    push_cast
    ring
  have pairInProof_27 : ((4 ^ m * (4 ^ m - 1) / 2 : ℕ) : ℝ) = (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 := by
    rw [Nat.cast_div (Nat.even_mul_pred_self _).two_dvd (by norm_num), Nat.cast_mul,
      Nat.cast_sub h1Impl]
    push_cast
    ring
  have hsize : ((2 * (4 ^ m * (4 ^ m - 1) / 2) * corollariesInProof_63 K : ℕ) : ℝ) =
      2 * ((4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 * |((corollariesInProof_63 K : ℕ) : ℝ)|) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_mul, Nat.cast_mul, pairInProof_27]
    push_cast
    ring
  refine ⟨?_, fun A B hD hR hJ0Impl P hP ↦ ?_⟩
  · rw [hden]
    exact one_div_pos.mpr (by linarith [logPos_5 m])
  · rw [hsize] at hJ0Impl
    rw [hden]
    exact primeConditionIsOfFinAddOrder K m hQ hF hL1Impl hL2 hS (oneLePow_34 _ _ hm) hD hR hJ0Impl P hP

theorem rangeFactorialAddBound : RangeFactorialCondition := by
  intro K hQ hF hL1Impl hL2 hS
  exact oneLePowH1 K corollariesInProof_283 ((fun _ : ℕ ↦ rangeFactorial_15) K)
    ((fun _ : ℕ ↦ corollariesInProof_122) K) hQ hF hL1Impl hL2 hS addBound_576 rfl rfl

end Corollaries
